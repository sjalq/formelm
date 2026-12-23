module FormElm.CoreRules exposing
    ( CheckMode(..)
    , Nat(..)
    , Polarity(..)
    , PositivityError(..)
    , Qty(..)
    , ULevel(..)
    , Usage(..)
    , UseStatus(..)
    , allowLargeElimRule
    , argCheckMode
    , canUseVar
    , checkArguments
    , checkRecursiveUse
    , combineBranch
    , combineSeq
    , composePolarity
    , ctxDepth
    , ctxExtend
    , ctxLookup
    , ctxLookupWith
    , dischargeLin
    , dischargeUsage
    , finishLambda
    , flipPolarity
    , isStrictlyPositive
    , mergeAlternatives
    , mergeSequence
    , natAdd
    , natLeq
    , natMax
    , predecessor
    , resolveIndex
    , shiftIdx
    , shiftWith
    , uImax
    , uImaxWith
    , uLeq
    , uLeqWith
    , uSucc
    , uSuccWith
    , usageSet
    )

{-| Pure, self-verifiable core soundness rules of FormElm:

1.  Universe hierarchy arithmetic (`ULevel`, `uImax`, `uSucc`, `uLeq`)
2.  QTT relevance & linearity algebra (`Qty`, `CheckMode`, `UseStatus`,
    `canUseVar`, `combineSeq`, `combineBranch`, `dischargeLin`, `argCheckMode`)
3.  Large-elimination guard (`allowLargeElimRule`)

This module is 100% ordinary Elm. Its formal soundness theorems live in
`compiler/proofs/UniverseProofs.felm`, `compiler/proofs/QttSoundnessProofs.felm`,
and `compiler/proofs/ScopedTermGadtProofs.felm`.

-}

-- ====== 1. UNIVERSE HIERARCHY ======


type Nat
    = Zero
    | Succ Nat


type ULevel n
    = UProp
    | UType n


natMax : Nat -> Nat -> Nat
natMax a b =
    case a of
        Zero ->
            b

        Succ a1 ->
            case b of
                Zero ->
                    Succ a1

                Succ b1 ->
                    Succ (natMax a1 b1)


natLeq : Nat -> Nat -> Bool
natLeq a b =
    case a of
        Zero ->
            True

        Succ a1 ->
            case b of
                Zero ->
                    False

                Succ b1 ->
                    natLeq a1 b1


{-| Lean / FormElm `imax` rule for dependent `Pi` types:
`imax u Prop == Prop` (impredicative Prop), otherwise `Type (max u v)`.
-}
uImax : ULevel Nat -> ULevel Nat -> ULevel Nat
uImax =
    uImaxWith natMax


uImaxWith : (n -> n -> n) -> ULevel n -> ULevel n -> ULevel n
uImaxWith maximum u v =
    case v of
        UProp ->
            UProp

        UType vn ->
            case u of
                UProp ->
                    UType vn

                UType un ->
                    UType (maximum un vn)


uSucc : ULevel Nat -> ULevel Nat
uSucc =
    uSuccWith Zero Succ


uSuccWith : n -> (n -> n) -> ULevel n -> ULevel n
uSuccWith zero successor lvl =
    case lvl of
        UProp ->
            UType zero

        UType n ->
            UType (successor n)


uLeq : ULevel Nat -> ULevel Nat -> Bool
uLeq =
    uLeqWith natLeq


uLeqWith : (n -> n -> Bool) -> ULevel n -> ULevel n -> Bool
uLeqWith leq a b =
    case a of
        UProp ->
            True

        UType an ->
            case b of
                UProp ->
                    False

                UType bn ->
                    leq an bn



-- ====== 2. QTT RELEVANCE & LINEARITY ALGEBRA ======


type Qty
    = Q0
    | Q1
    | QOmega


type CheckMode
    = CompMode
    | ErasedMode


type UseStatus
    = Unused
    | UsedOnce
    | UsedMany


{-| Erased (`Q0`) variables are strictly forbidden in `CompMode`;
`ErasedMode` permits all quantities freely.
-}
canUseVar : CheckMode -> Qty -> Bool
canUseVar mode qty =
    case mode of
        ErasedMode ->
            True

        CompMode ->
            case qty of
                Q0 ->
                    False

                Q1 ->
                    True

                QOmega ->
                    True


{-| Argument checking mode for `App fn arg` where `fn : Pi q _ dom cod`.
-}
argCheckMode : CheckMode -> Qty -> Bool -> CheckMode
argCheckMode parentMode paramQty domIsProp =
    if domIsProp then
        ErasedMode

    else
        case paramQty of
            Q0 ->
                ErasedMode

            _ ->
                parentMode


{-| Multiplicative combination of a single linear variable's usage across `fn` and `arg`.
-}
combineSeq : UseStatus -> UseStatus -> UseStatus
combineSeq u1 u2 =
    case ( u1, u2 ) of
        ( Unused, u ) ->
            u

        ( u, Unused ) ->
            u

        _ ->
            UsedMany


{-| Additive branch combination across non-recursive case branches:
both branches must consume the linear variable identically.
-}
combineBranch : UseStatus -> UseStatus -> Maybe UseStatus
combineBranch u1 u2 =
    case ( u1, u2 ) of
        ( Unused, Unused ) ->
            Just Unused

        ( UsedOnce, UsedOnce ) ->
            Just UsedOnce

        _ ->
            Nothing


{-| At `Lam Q1 x` exit: linear variable MUST have been consumed exactly once.
-}
dischargeLin : UseStatus -> Bool
dischargeLin status =
    case status of
        UsedOnce ->
            True

        _ ->
            False



{-| A returning computation must use exactly the given resources. An
impossible computation may leave further obligations open, but cannot
undo a use. The kernel supplies the representation of finite sets.
-}
type Usage set
    = ExactUsage set
    | WildUsage set


usageSet : Usage set -> set
usageSet usage =
    case usage of
        ExactUsage used ->
            used

        WildUsage used ->
            used


{-| The recursor immediately supplies fields and induction hypotheses.
A returned closure captures its resources now, even if calling it would
require an impossible witness.
-}
finishLambda : Bool -> Usage set -> Usage set
finishLambda applied usage =
    if applied then
        usage

    else
        ExactUsage (usageSet usage)


dischargeUsage : (set -> Bool) -> (set -> set) -> Usage set -> Maybe (Usage set)
dischargeUsage member remove usage =
    case usage of
        ExactUsage used ->
            if member used then
                Just (ExactUsage (remove used))

            else
                Nothing

        WildUsage used ->
            Just (WildUsage (remove used))


mergeSequence : (set -> set -> set) -> Bool -> Usage set -> Usage set -> Maybe (Usage set)
mergeSequence union disjoint left right =
    if disjoint then
        case ( left, right ) of
            ( ExactUsage a, ExactUsage b ) ->
                Just (ExactUsage (union a b))

            _ ->
                Just (WildUsage (union (usageSet left) (usageSet right)))

    else
        Nothing


mergeAlternatives : (set -> set -> Bool) -> (set -> set -> set) -> Usage set -> Usage set -> Maybe (Usage set)
mergeAlternatives subset union left right =
    case ( left, right ) of
        ( ExactUsage a, ExactUsage b ) ->
            if subset a b && subset b a then
                Just left

            else
                Nothing

        ( WildUsage a, ExactUsage b ) ->
            if subset a b then
                Just right

            else
                Nothing

        ( ExactUsage a, WildUsage b ) ->
            if subset b a then
                Just left

            else
                Nothing

        ( WildUsage a, WildUsage b ) ->
            Just (WildUsage (union a b))



-- ====== 3. LARGE-ELIMINATION GUARD ======


{-| Determines whether eliminating an inductive into `motiveIsProp` is permitted:

  - Eliminating any `Type` inductive (`indIsProp == False`) is always allowed.
  - Eliminating a `Prop` inductive into `Prop` (`motiveIsProp == True`) is always allowed.
  - Eliminating a `Prop` inductive into `Type` (`motiveIsProp == False`) is ONLY allowed
    for subsingleton `Prop` inductives (`isSubsingleton == True`, i.e., `Empty` and `Eq`).

-}
allowLargeElimRule : Bool -> Bool -> Bool -> Bool
allowLargeElimRule indIsProp motiveIsProp isSubsingleton =
    if not indIsProp then
        True

    else if motiveIsProp then
        True

    else
        isSubsingleton



-- ====== 4. DE BRUIJN SHIFTING & CONTEXT LOOKUP ======


natAdd : Nat -> Nat -> Nat
natAdd a b =
    case a of
        Zero ->
            b

        Succ a1 ->
            Succ (natAdd a1 b)


{-| Shifts a de Bruijn index `idx` by `delta` if `idx >= cutoff` (i.e. `natLeq cutoff idx`).
-}
shiftIdx : Nat -> Nat -> Nat -> Nat
shiftIdx =
    shiftWith natLeq natAdd


{-| The caller supplies its representation of comparison and addition.
The kernel uses machine integers. The proof companion can use any
representation, including the inductive naturals above.
-}
shiftWith : (n -> n -> Bool) -> (n -> n -> n) -> n -> n -> n -> n
shiftWith leq add cutoff delta index =
    if leq cutoff index then
        add index delta

    else
        index


ctxDepth : List a -> Nat
ctxDepth xs =
    case xs of
        [] ->
            Zero

        _ :: rest ->
            Succ (ctxDepth rest)


ctxExtend : a -> List a -> List a
ctxExtend x xs =
    x :: xs


ctxLookup : Nat -> List a -> Maybe a
ctxLookup =
    ctxLookupWith predecessor


predecessor : Nat -> Maybe Nat
predecessor index =
    case index of
        Zero ->
            Nothing

        Succ prior ->
            Just prior


ctxLookupWith : (n -> Maybe n) -> n -> List a -> Maybe a
ctxLookupWith previous =
    resolveIndex previous (\_ -> Nothing) Just


{-| Resolve an index relative to a list of binders, innermost first.
A lookup yields Nothing outside the list. A substitution instead keeps
the outer variable, with the removed binders subtracted from its index.
-}
resolveIndex : (n -> Maybe n) -> (n -> result) -> (a -> result) -> n -> List a -> result
resolveIndex previous outer found index entries =
    case entries of
        [] ->
            outer index

        x :: rest ->
            case previous index of
                Nothing ->
                    found x

                Just prior ->
                    resolveIndex previous outer found prior rest


-- ====== 5. STRICT POSITIVITY POLARITY ALGEBRA ======


type Polarity
    = StrictPos
    | Pos
    | Neg


flipPolarity : Polarity -> Polarity
flipPolarity p =
    case p of
        StrictPos ->
            Neg

        Pos ->
            Neg

        Neg ->
            Pos


composePolarity : Polarity -> Polarity -> Polarity
composePolarity outer inner =
    case outer of
        StrictPos ->
            inner

        Pos ->
            case inner of
                StrictPos ->
                    Pos

                Pos ->
                    Pos

                Neg ->
                    Neg

        Neg ->
            flipPolarity inner


isStrictlyPositive : Polarity -> Bool
isStrictlyPositive p =
    case p of
        StrictPos ->
            True

        _ ->
            False


type PositivityError
    = NonPositive
    | NonUniform


checkRecursiveUse : Bool -> Bool -> Bool -> Maybe PositivityError
checkRecursiveUse nested arityMatches parametersMatch =
    if nested then
        Just NonPositive

    else if arityMatches && parametersMatch then
        Nothing

    else
        Just NonUniform


{-| A family supplies one flag per parameter. Later arguments are
indices. They can never contain recursive uses, even under a family
whose parameters are strictly positive.
-}
checkArguments :
    (Polarity -> a -> Maybe PositivityError)
    -> Polarity
    -> List Bool
    -> List a
    -> Maybe PositivityError
checkArguments check outer flags arguments =
    case arguments of
        [] ->
            Nothing

        arg :: rest ->
            let
                position =
                    case flags of
                        True :: _ ->
                            StrictPos

                        _ ->
                            Pos

                later =
                    case flags of
                        [] ->
                            []

                        _ :: more ->
                            more
            in
            case check (composePolarity outer position) arg of
                Just problem ->
                    Just problem

                Nothing ->
                    checkArguments check outer later rest

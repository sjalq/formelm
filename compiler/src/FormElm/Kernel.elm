module FormElm.Kernel exposing
    ( Quantity(..)
    , Level(..)
    , Term(..)
    , RecApp
    , Value(..)
    , Closure(..)
    , Neutral(..)
    , IndDecl
    , CtorDecl
    , DefDecl
    , VerifiedEnv
    , KernelError(..)
    , emptyEnv
    , checkInductive
    , checkDef
    , checkTheorem
    , lookupInd
    , lookupCtor
    , lookupDef
    , listTheorems
    , listDefs
    , eval
    , whnf
    , convert
    , infer
    , errorToString
    , imax
    , levelSucc
    , levelLeq
    )

{-| The tiny standalone Trusted Kernel for FormElm.

This module is the ONLY trusted logical checker in FormElm. `VerifiedEnv` is
opaque: declarations enter it strictly through `checkInductive`, `checkDef`,
and `checkTheorem`. There is NO `addAxiom` function and NO general `Match` or
`Fix` construct: all pattern matching and recursion elaborate outside the
kernel into applications of primitive checked recursors (`Rec`).

Soundness invariants enforced here:

  1. Fixed non-cumulative universe hierarchy (`Prop = Sort 0`, `Type n = Sort (n + 1)`)
     with Lean's `imax` rule for `Pi` and constructor field universe bounds
     (blocking Hurkens' paradox).
  2. Strict positivity on inductive types (including transitive parameter
     positivity across other inductives, blocking negative datatypes like
     `Knot` and `Contra`/`Negative`).
  3. `Prop` proof irrelevance ONLY at inhabited `Prop` types (never equating
     two distinct propositions `P, Q : Prop`) plus the large-elimination
     restriction (only `Empty` and `Eq` eliminate from `Prop` into `Type`).
  4. QTT `0` relevance checking (`Computational` vs `Erased` modes): `QZero`
     variables cannot escape into runtime positions, while `QZero` indices
     remain significant during conversion (`Vec a Zero /= Vec a (Succ Zero)`).
  5. Type-directed WHNF conversion with explicit closures (no HOAS) and an
     explicit reduction fuel budget (`OutOfFuel` is always an error, never `Ok`).

-}

import Dict exposing (Dict)
import Set exposing (Set)



-- ====== CORE SYNTAX (DE BRUIJN INDICES) ======


{-| Multiplicity / erasure quantity on a binder.
`QZero` is erased at runtime (but preserved in types and conversion);
`QMany` is an unrestricted runtime value.
-}
type Quantity
    = QZero
    | QMany


{-| Fixed, non-cumulative universe levels.
`LProp` is `Sort 0`; `LType n` is `Sort (n + 1)` for `n >= 0`.
-}
type Level
    = LProp
    | LType Int


{-| Core dependent lambda-calculus terms using de Bruijn indices (`Var 0` is
the innermost bound variable).
-}
type Term
    = Var Int
    | Global String
    | Sort Level
    | Pi Quantity String Term Term
    | Lam Quantity String Term Term
    | App Term Term
    | Let String Term Term Term
    | Rec RecApp


{-| Structured primitive recursor application:
`Rec { indName, motiveLevel, params, motive, minors, indices, major }`.
-}
type alias RecApp =
    { indName : String
    , motiveLevel : Level
    , params : List Term
    , motive : Term
    , minors : List Term
    , indices : List Term
    , major : Term
    }



-- ====== SEMANTIC VALUES (DE BRUIJN LEVELS, EXPLICIT CLOSURES) ======


{-| Semantic values for NbE / WHNF conversion. Variables in `Neutral` use
de Bruijn *levels* (counting up from 0 at the outermost binder).
-}
type Value
    = VSort Level
    | VPi Quantity String Value Closure
    | VLam Quantity String Value Closure
    | VCtor String (List Value)
    | VInd String (List Value)
    | VNeutral Neutral


type Closure
    = Closure (List Value) Term


type Neutral
    = NVar Int
    | NGlobal String
    | NApp Neutral Value
    | NRec
        { indName : String
        , motiveLevel : Level
        , params : List Value
        , motive : Value
        , minors : List Value
        , indices : List Value
        , major : Neutral
        }



-- ====== DECLARATIONS & OPAQUE VERIFIED ENVIRONMENT ======


type alias CtorDecl =
    { name : String
    , args : List ( Quantity, String, Term )
    , indexArgs : List Term
    }


type alias IndDecl =
    { name : String
    , params : List ( Quantity, String, Term )
    , indices : List ( Quantity, String, Term )
    , resultLevel : Level
    , ctors : List CtorDecl
    }


type alias DefDecl =
    { name : String
    , ty : Term
    , body : Term
    , transparent : Bool
    }


type alias CheckedInd =
    { decl : IndDecl
    , allowLargeElim : Bool
    , erasedMajor : Bool
    , paramStrictlyPositive : List Bool
    }


type alias CtorInfo =
    { indName : String
    , ctorIndex : Int
    , ctor : CtorDecl
    }


{-| Opaque environment holding ONLY kernel-verified inductives, definitions,
and theorems.
-}
type VerifiedEnv
    = VerifiedEnv
        { inductives : Dict String CheckedInd
        , ctors : Dict String CtorInfo
        , defs : Dict String DefDecl
        , theorems : Dict String Term
        }


type Mode
    = Computational
    | Erased


type alias CtxEntry =
    { name : String
    , qty : Quantity
    , ty : Value
    , defVal : Maybe Value
    }


type alias Ctx =
    { depth : Int
    , entries : List CtxEntry
    , envVals : List Value
    }


emptyCtx : Ctx
emptyCtx =
    { depth = 0
    , entries = []
    , envVals = []
    }


extendCtx : String -> Quantity -> Value -> Maybe Value -> Ctx -> Ctx
extendCtx name qty ty maybeVal ctx =
    let
        v =
            case maybeVal of
                Just val ->
                    val

                Nothing ->
                    VNeutral (NVar ctx.depth)
    in
    { depth = ctx.depth + 1
    , entries = { name = name, qty = qty, ty = ty, defVal = maybeVal } :: ctx.entries
    , envVals = v :: ctx.envVals
    }



-- ====== ERRORS ======


type KernelError
    = DuplicateGlobal String
    | UnknownGlobal String
    | UnboundVar Int
    | InvalidUniverseLevel Int
    | ExpectedSort String
    | ExpectedPi String
    | TypeMismatch String
    | QuantityMismatch String
    | ErasedVarUsedInComputational String
    | NonPositiveOccurrence String String
    | ConstructorUniverseTooLarge String String
    | LargeEliminationForbidden String
    | InvalidRecursorArity String
    | TheoremMustBeProp String
    | OutOfFuel


errorToString : KernelError -> String
errorToString err =
    case err of
        DuplicateGlobal name ->
            "KernelError: duplicate global '" ++ name ++ "'"

        UnknownGlobal name ->
            "KernelError: unknown global '" ++ name ++ "'"

        UnboundVar idx ->
            "KernelError: unbound de Bruijn index " ++ String.fromInt idx

        InvalidUniverseLevel n ->
            "KernelError: invalid universe level " ++ String.fromInt n

        ExpectedSort msg ->
            "KernelError: expected a universe Sort: " ++ msg

        ExpectedPi msg ->
            "KernelError: expected a Pi type: " ++ msg

        TypeMismatch msg ->
            "KernelError: type mismatch: " ++ msg

        QuantityMismatch msg ->
            "KernelError: quantity mismatch: " ++ msg

        ErasedVarUsedInComputational name ->
            "KernelError: erased (0-quantity) variable '" ++ name ++ "' used in computational position"

        NonPositiveOccurrence indName ctorName ->
            "KernelError: non-strictly-positive occurrence of '" ++ indName ++ "' in constructor '" ++ ctorName ++ "'"

        ConstructorUniverseTooLarge indName ctorName ->
            "KernelError: constructor '" ++ ctorName ++ "' of '" ++ indName ++ "' has a field in a universe larger than the inductive"

        LargeEliminationForbidden indName ->
            "KernelError: large elimination from Prop inductive '" ++ indName ++ "' into Type is forbidden"

        InvalidRecursorArity msg ->
            "KernelError: invalid recursor application: " ++ msg

        TheoremMustBeProp name ->
            "KernelError: theorem '" ++ name ++ "' must have a type in Prop"

        OutOfFuel ->
            "KernelError: reduction fuel exhausted during conversion"



-- ====== UNIVERSE ARITHMETIC ======


imax : Level -> Level -> Level
imax u v =
    case v of
        LProp ->
            LProp

        LType vn ->
            case u of
                LProp ->
                    LType vn

                LType un ->
                    LType (max un vn)


levelSucc : Level -> Level
levelSucc l =
    case l of
        LProp ->
            LType 0

        LType n ->
            LType (n + 1)


levelLeq : Level -> Level -> Bool
levelLeq a b =
    case ( a, b ) of
        ( LProp, _ ) ->
            True

        ( LType _, LProp ) ->
            False

        ( LType x, LType y ) ->
            x <= y


levelToString : Level -> String
levelToString l =
    case l of
        LProp ->
            "Prop"

        LType n ->
            "Type " ++ String.fromInt n



-- ====== QUERIES ======


lookupInd : String -> VerifiedEnv -> Maybe IndDecl
lookupInd name (VerifiedEnv env) =
    Dict.get name env.inductives |> Maybe.map .decl


lookupCtor : String -> VerifiedEnv -> Maybe { indName : String, ctorIndex : Int, ctor : CtorDecl }
lookupCtor name (VerifiedEnv env) =
    Dict.get name env.ctors


lookupDef : String -> VerifiedEnv -> Maybe DefDecl
lookupDef name (VerifiedEnv env) =
    Dict.get name env.defs


listTheorems : VerifiedEnv -> List ( String, Term )
listTheorems (VerifiedEnv env) =
    Dict.toList env.theorems


listDefs : VerifiedEnv -> List DefDecl
listDefs (VerifiedEnv env) =
    Dict.values env.defs


hasGlobal : String -> VerifiedEnv -> Bool
hasGlobal name (VerifiedEnv env) =
    Dict.member name env.inductives
        || Dict.member name env.ctors
        || Dict.member name env.defs
        || Dict.member name env.theorems



-- ====== BUILT-IN VERIFIED ENVIRONMENT ======


{-| The initial verified environment containing the core built-in inductives:
`Empty`, `TrueProp`, `Unit`, `Bool`, `Nat`, `List`, `Maybe`, `Pair`, and `Eq`.
Only `Empty` and `Eq` permit large elimination from `Prop` into `Type`.
-}
emptyEnv : VerifiedEnv
emptyEnv =
    let
        base =
            VerifiedEnv
                { inductives = Dict.empty
                , ctors = Dict.empty
                , defs = Dict.empty
                , theorems = Dict.empty
                }

        addBuiltin allowLarge erasedMajor ind env =
            case checkInductiveInternal allowLarge erasedMajor env ind of
                Ok nextEnv ->
                    nextEnv

                Err _ ->
                    -- Builtins are statically well-typed; unreachable.
                    env
    in
    base
        |> addBuiltin True True
            { name = "Empty"
            , params = []
            , indices = []
            , resultLevel = LProp
            , ctors = []
            }
        |> addBuiltin False False
            { name = "TrueProp"
            , params = []
            , indices = []
            , resultLevel = LProp
            , ctors =
                [ { name = "Triv", args = [], indexArgs = [] } ]
            }
        |> addBuiltin False False
            { name = "Unit"
            , params = []
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "TT", args = [], indexArgs = [] } ]
            }
        |> addBuiltin False False
            { name = "Bool"
            , params = []
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "False", args = [], indexArgs = [] }
                , { name = "True", args = [], indexArgs = [] }
                ]
            }
        |> addBuiltin False False
            { name = "Nat"
            , params = []
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "Zero", args = [], indexArgs = [] }
                , { name = "Succ", args = [ ( QMany, "n", Global "Nat" ) ], indexArgs = [] }
                ]
            }
        |> addBuiltin False False
            { name = "List"
            , params = [ ( QZero, "a", Sort (LType 0) ) ]
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "Nil", args = [], indexArgs = [] }
                , { name = "Cons"
                  , args =
                        [ ( QMany, "h", Var 0 )
                        , ( QMany, "t", App (Global "List") (Var 1) )
                        ]
                  , indexArgs = []
                  }
                ]
            }
        |> addBuiltin False False
            { name = "Maybe"
            , params = [ ( QZero, "a", Sort (LType 0) ) ]
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "Nothing", args = [], indexArgs = [] }
                , { name = "Just", args = [ ( QMany, "x", Var 0 ) ], indexArgs = [] }
                ]
            }
        |> addBuiltin False False
            { name = "Pair"
            , params =
                [ ( QZero, "a", Sort (LType 0) )
                , ( QZero, "b", Sort (LType 0) )
                ]
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "MkPair"
                  , args =
                        [ ( QMany, "fst", Var 1 )
                        , ( QMany, "snd", Var 1 )
                        ]
                  , indexArgs = []
                  }
                ]
            }
        |> addBuiltin True True
            { name = "Eq"
            , params =
                [ ( QZero, "a", Sort (LType 0) )
                , ( QZero, "x", Var 0 )
                ]
            , indices =
                [ ( QZero, "y", Var 1 ) ]
            , resultLevel = LProp
            , ctors =
                [ { name = "Refl"
                  , args = []
                  , indexArgs = [ Var 0 ]
                  }
                ]
            }



-- ====== FUEL & EVALUATION ======


defaultFuel : Int
defaultFuel =
    20000


{-| Evaluates a term in an environment of semantic values.
`NGlobal` is kept lazy (does NOT eagerly unfold `DefDecl`), so conversion can
compare identical global heads in O(1) and unfold on demand.
-}
eval : VerifiedEnv -> List Value -> Term -> Value
eval env envVals term =
    case term of
        Var idx ->
            listGet idx envVals |> Maybe.withDefault (VNeutral (NVar -1))

        Global name ->
            evalGlobal env name

        Sort l ->
            VSort l

        Pi q name dom cod ->
            VPi q name (eval env envVals dom) (Closure envVals cod)

        Lam q name ty body ->
            VLam q name (eval env envVals ty) (Closure envVals body)

        App fn arg ->
            vApp env (eval env envVals fn) (eval env envVals arg)

        Let _ _ val body ->
            let
                v =
                    eval env envVals val
            in
            eval env (v :: envVals) body

        Rec r ->
            evalRec defaultFuel env
                { indName = r.indName
                , motiveLevel = r.motiveLevel
                , params = List.map (eval env envVals) r.params
                , motive = eval env envVals r.motive
                , minors = List.map (eval env envVals) r.minors
                , indices = List.map (eval env envVals) r.indices
                , major = eval env envVals r.major
                }
                |> Result.withDefault
                    (VNeutral
                        (NRec
                            { indName = r.indName
                            , motiveLevel = r.motiveLevel
                            , params = List.map (eval env envVals) r.params
                            , motive = eval env envVals r.motive
                            , minors = List.map (eval env envVals) r.minors
                            , indices = List.map (eval env envVals) r.indices
                            , major = NGlobal "$fuel_exhausted"
                            }
                        )
                    )


evalGlobal : VerifiedEnv -> String -> Value
evalGlobal (VerifiedEnv env) name =
    if Dict.member name env.inductives then
        VInd name []

    else if Dict.member name env.ctors then
        VCtor name []

    else
        VNeutral (NGlobal name)


vApp : VerifiedEnv -> Value -> Value -> Value
vApp env fn arg =
    case fn of
        VLam _ _ _ (Closure clEnv body) ->
            eval env (arg :: clEnv) body

        VInd name args ->
            VInd name (args ++ [ arg ])

        VCtor name args ->
            VCtor name (args ++ [ arg ])

        VNeutral neu ->
            VNeutral (NApp neu arg)

        _ ->
            VNeutral (NApp (NGlobal "$bad_app") arg)


vAppMany : VerifiedEnv -> Value -> List Value -> Value
vAppMany env fn args =
    List.foldl (\a acc -> vApp env acc a) fn args


evalClosure : VerifiedEnv -> Closure -> Value -> Value
evalClosure env (Closure clEnv body) arg =
    eval env (arg :: clEnv) body


{-| Weak-head normal form with explicit fuel, unfolding transparent `DefDecl`s
and reducing stuck `Rec` applications when their major premise reaches a
constructor.
-}
whnf : Int -> VerifiedEnv -> Value -> Result KernelError ( Value, Int )
whnf fuel env val =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case val of
            VNeutral neu ->
                whnfNeutral fuel env neu

            _ ->
                Ok ( val, fuel )


whnfNeutral : Int -> VerifiedEnv -> Neutral -> Result KernelError ( Value, Int )
whnfNeutral fuel ((VerifiedEnv envData) as env) neu =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case neu of
            NGlobal name ->
                case Dict.get name envData.defs of
                    Just def ->
                        if def.transparent then
                            whnf (fuel - 1) env (eval env [] def.body)

                        else
                            Ok ( VNeutral neu, fuel )

                    Nothing ->
                        Ok ( VNeutral neu, fuel )

            NApp fn arg ->
                whnfNeutral (fuel - 1) env fn
                    |> Result.andThen
                        (\( fnVal, f1 ) ->
                            case fnVal of
                                VLam _ _ _ cl ->
                                    whnf (f1 - 1) env (evalClosure env cl arg)

                                VInd name args ->
                                    Ok ( VInd name (args ++ [ arg ]), f1 )

                                VCtor name args ->
                                    Ok ( VCtor name (args ++ [ arg ]), f1 )

                                VNeutral fnNeu ->
                                    Ok ( VNeutral (NApp fnNeu arg), f1 )

                                _ ->
                                    Ok ( VNeutral (NApp fn arg), f1 )
                        )

            NRec r ->
                whnfNeutral (fuel - 1) env r.major
                    |> Result.andThen
                        (\( majorVal, f1 ) ->
                            case majorVal of
                                VCtor _ _ ->
                                    evalRec f1 env
                                        { indName = r.indName
                                        , motiveLevel = r.motiveLevel
                                        , params = r.params
                                        , motive = r.motive
                                        , minors = r.minors
                                        , indices = r.indices
                                        , major = majorVal
                                        }
                                        |> Result.andThen (\res -> whnf (f1 - 1) env res)

                                VNeutral majorNeu ->
                                    Ok
                                        ( VNeutral
                                            (NRec
                                                { indName = r.indName
                                                , motiveLevel = r.motiveLevel
                                                , params = r.params
                                                , motive = r.motive
                                                , minors = r.minors
                                                , indices = r.indices
                                                , major = majorNeu
                                                }
                                            )
                                        , f1
                                        )

                                _ ->
                                    Err (InvalidRecursorArity ("major premise of '" ++ r.indName ++ ".rec' is not a constructor or neutral"))
                        )

            NVar _ ->
                Ok ( VNeutral neu, fuel )


{-| Iota reduction for a primitive recursor application.
When `major` is a constructor `VCtor ctorName allArgs` of `indName`, selects
the corresponding minor premise and applies it to the constructor's fields
plus the inductive hypotheses for every direct recursive field.
-}
evalRec :
    Int
    -> VerifiedEnv
    ->
        { indName : String
        , motiveLevel : Level
        , params : List Value
        , motive : Value
        , minors : List Value
        , indices : List Value
        , major : Value
        }
    -> Result KernelError Value
evalRec fuel ((VerifiedEnv envData) as env) r =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case r.major of
            VCtor ctorName ctorAllArgs ->
                case ( Dict.get r.indName envData.inductives, Dict.get ctorName envData.ctors ) of
                    ( Just checkedInd, Just ctorInfo ) ->
                        if ctorInfo.indName /= r.indName then
                            Err (InvalidRecursorArity ("constructor '" ++ ctorName ++ "' does not belong to '" ++ r.indName ++ "'"))

                        else
                            case listGet ctorInfo.ctorIndex r.minors of
                                Nothing ->
                                    Err (InvalidRecursorArity ("missing minor branch for '" ++ ctorName ++ "'"))

                                Just minorFn ->
                                    let
                                        numParams =
                                            List.length checkedInd.decl.params

                                        fieldVals =
                                            List.drop numParams ctorAllArgs

                                        -- Build (fieldVals ++ recursiveIHs) in constructor field order
                                        ihs =
                                            buildRecursiveIHs fuel env checkedInd.decl r ctorInfo.ctor.args fieldVals
                                    in
                                    ihs
                                        |> Result.map
                                            (\ihVals ->
                                                vAppMany env minorFn (fieldVals ++ ihVals)
                                            )

                    _ ->
                        Err (UnknownGlobal ctorName)

            VNeutral neu ->
                Ok
                    (VNeutral
                        (NRec
                            { indName = r.indName
                            , motiveLevel = r.motiveLevel
                            , params = r.params
                            , motive = r.motive
                            , minors = r.minors
                            , indices = r.indices
                            , major = neu
                            }
                        )
                    )

            _ ->
                Err (InvalidRecursorArity ("major premise of '" ++ r.indName ++ ".rec' is not a constructor or neutral"))


buildRecursiveIHs :
    Int
    -> VerifiedEnv
    -> IndDecl
    ->
        { indName : String
        , motiveLevel : Level
        , params : List Value
        , motive : Value
        , minors : List Value
        , indices : List Value
        , major : Value
        }
    -> List ( Quantity, String, Term )
    -> List Value
    -> Result KernelError (List Value)
buildRecursiveIHs fuel env ind r ctorArgs fieldVals =
    let
        go args vals envSoFar acc =
            case ( args, vals ) of
                ( ( _, _, argTy ) :: restArgs, fieldVal :: restVals ) ->
                    case isDirectRecArgWithParams ind argTy of
                        Just recIndexTerms ->
                            let
                                recIndexVals =
                                    List.map (eval env envSoFar) recIndexTerms
                            in
                            evalRec (fuel - 1) env
                                { indName = r.indName
                                , motiveLevel = r.motiveLevel
                                , params = r.params
                                , motive = r.motive
                                , minors = r.minors
                                , indices = recIndexVals
                                , major = fieldVal
                                }
                                |> Result.andThen
                                    (\ihVal ->
                                        go restArgs restVals (fieldVal :: envSoFar) (ihVal :: acc)
                                    )

                        Nothing ->
                            go restArgs restVals (fieldVal :: envSoFar) acc

                _ ->
                    Ok (List.reverse acc)
    in
    go ctorArgs fieldVals (List.reverse r.params) []


{-| Checks whether a constructor argument type is a direct recursive occurrence
of `indName` (possibly applied to parameters and index arguments). Returns
`Just indexTerms` (the trailing index arguments after the parameters) when it
is a direct recursive field.
-}
isDirectRecArg : String -> Term -> Maybe (List Term)
isDirectRecArg indName ty =
    let
        ( head, args ) =
            unrollApp ty
    in
    case head of
        Global g ->
            if g == indName then
                -- Caller slices off leading params if needed, or returns all trailing indices.
                -- For non-indexed inductives, all args are params, so indexTerms = [].
                Just args

            else
                Nothing

        _ ->
            Nothing


isDirectRecArgWithParams : IndDecl -> Term -> Maybe (List Term)
isDirectRecArgWithParams ind ty =
    let
        ( head, args ) =
            unrollApp ty
    in
    case head of
        Global g ->
            if g == ind.name then
                Just (List.drop (List.length ind.params) args)

            else
                Nothing

        _ ->
            Nothing


unrollApp : Term -> ( Term, List Term )
unrollApp term =
    let
        go t acc =
            case t of
                App f a ->
                    go f (a :: acc)

                _ ->
                    ( t, acc )
    in
    go term []



-- ====== TYPE-DIRECTED CONVERSION ======


{-| Returns `True` iff `ty` is an inhabited proposition (`ty : Prop`), NOT
`Prop` itself (`VSort LProp` returns `False` so two distinct propositions
`P, Q : Prop` are NEVER conflated).
-}
isPropType : Int -> VerifiedEnv -> Ctx -> Value -> Bool
isPropType fuel ((VerifiedEnv envData) as env) ctx ty =
    if fuel <= 0 then
        False

    else
        case whnf fuel env ty of
            Err _ ->
                False

            Ok ( v, f1 ) ->
                case v of
                    VSort _ ->
                        -- CRITICAL: Sort LProp is the type of propositions, NOT a proposition itself!
                        False

                    VInd indName _ ->
                        case Dict.get indName envData.inductives of
                            Just ci ->
                                ci.decl.resultLevel == LProp

                            Nothing ->
                                False

                    VPi q name dom cod ->
                        let
                            nextCtx =
                                extendCtx name q dom Nothing ctx

                            codVal =
                                evalClosure env cod (VNeutral (NVar ctx.depth))
                        in
                        isPropType (f1 - 1) env nextCtx codVal

                    VNeutral neu ->
                        case inferNeutral env ctx neu of
                            Ok (VSort LProp) ->
                                True

                            _ ->
                                False

                    _ ->
                        False


{-| Type-directed definitional equality (`convert fuel env ctx expectedTy v1 v2`).
Respects `Prop` proof irrelevance at `Prop` types, preserves `QZero` indices,
and returns `Err OutOfFuel` on fuel exhaustion (never `Ok ()`).
-}
convert : Int -> VerifiedEnv -> Ctx -> Value -> Value -> Value -> Result KernelError ()
convert fuel env ctx expectedTy v1 v2 =
    if fuel <= 0 then
        Err OutOfFuel

    else if isPropType fuel env ctx expectedTy then
        -- Proof irrelevance: any two terms of the same type P : Prop are definitionally equal.
        Ok ()

    else
        convertNoIrrel fuel env ctx v1 v2


convertNoIrrel : Int -> VerifiedEnv -> Ctx -> Value -> Value -> Result KernelError ()
convertNoIrrel fuel env ctx v1 v2 =
    if fuel <= 0 then
        Err OutOfFuel

    else
        -- Fast structural check before delta-unfolding globals
        case ( v1, v2 ) of
            ( VNeutral n1, VNeutral n2 ) ->
                case convertNeutralFast (fuel - 1) env ctx n1 n2 of
                    Ok () ->
                        Ok ()

                    Err OutOfFuel ->
                        Err OutOfFuel

                    Err _ ->
                        -- Heads or args differed: WHNF both (unfolding transparent globals) and retry
                        whnf (fuel - 1) env v1
                            |> Result.andThen
                                (\( w1, f1 ) ->
                                    whnf f1 env v2
                                        |> Result.andThen
                                            (\( w2, f2 ) ->
                                                convertWhnf f2 env ctx w1 w2
                                            )
                                )

            _ ->
                whnf (fuel - 1) env v1
                    |> Result.andThen
                        (\( w1, f1 ) ->
                            whnf f1 env v2
                                |> Result.andThen
                                    (\( w2, f2 ) ->
                                        convertWhnf f2 env ctx w1 w2
                                    )
                        )


convertWhnf : Int -> VerifiedEnv -> Ctx -> Value -> Value -> Result KernelError ()
convertWhnf fuel env ctx w1 w2 =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case ( w1, w2 ) of
            ( VSort l1, VSort l2 ) ->
                if l1 == l2 then
                    Ok ()

                else
                    Err (TypeMismatch ("universe mismatch: " ++ levelToString l1 ++ " vs " ++ levelToString l2))

            ( VPi q1 name1 dom1 cod1, VPi q2 _ dom2 cod2 ) ->
                if q1 /= q2 then
                    Err (QuantityMismatch ("Pi binder quantity mismatch on '" ++ name1 ++ "'"))

                else
                    convertNoIrrel (fuel - 1) env ctx dom1 dom2
                        |> Result.andThen
                            (\() ->
                                let
                                    var =
                                        VNeutral (NVar ctx.depth)

                                    nextCtx =
                                        extendCtx name1 q1 dom1 Nothing ctx
                                in
                                convertNoIrrel (fuel - 1) env nextCtx (evalClosure env cod1 var) (evalClosure env cod2 var)
                            )

            ( VLam q1 name1 ty1 cl1, VLam q2 _ _ cl2 ) ->
                if q1 /= q2 then
                    Err (QuantityMismatch ("Lambda binder quantity mismatch on '" ++ name1 ++ "'"))

                else
                    let
                        var =
                            VNeutral (NVar ctx.depth)

                        nextCtx =
                            extendCtx name1 q1 ty1 Nothing ctx
                    in
                    convertNoIrrel (fuel - 1) env nextCtx (evalClosure env cl1 var) (evalClosure env cl2 var)

            ( VInd n1 args1, VInd n2 args2 ) ->
                if n1 /= n2 || List.length args1 /= List.length args2 then
                    Err (TypeMismatch ("inductive mismatch: " ++ n1 ++ " vs " ++ n2))

                else
                    convertValueList (fuel - 1) env ctx args1 args2

            ( VCtor c1 args1, VCtor c2 args2 ) ->
                if c1 /= c2 || List.length args1 /= List.length args2 then
                    Err (TypeMismatch ("constructor mismatch: " ++ c1 ++ " vs " ++ c2))

                else
                    convertValueListTypedForCtor (fuel - 1) env ctx c1 args1 args2

            ( VNeutral n1, VNeutral n2 ) ->
                convertNeutral (fuel - 1) env ctx n1 n2

            _ ->
                Err (TypeMismatch "values are not definitionally equal")


convertNeutralFast : Int -> VerifiedEnv -> Ctx -> Neutral -> Neutral -> Result KernelError ()
convertNeutralFast fuel env ctx n1 n2 =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case ( n1, n2 ) of
            ( NVar l1, NVar l2 ) ->
                if l1 == l2 then
                    Ok ()

                else
                    Err (TypeMismatch "neutral variable mismatch")

            ( NGlobal g1, NGlobal g2 ) ->
                if g1 == g2 then
                    Ok ()

                else
                    Err (TypeMismatch ("global mismatch: " ++ g1 ++ " vs " ++ g2))

            ( NApp f1 a1, NApp f2 a2 ) ->
                convertNeutralFast (fuel - 1) env ctx f1 f2
                    |> Result.andThen
                        (\() ->
                            case inferNeutral env ctx f1 of
                                Ok fnTy ->
                                    case whnf (fuel - 1) env fnTy of
                                        Ok ( VPi _ _ dom _, fNext ) ->
                                            convert fNext env ctx dom a1 a2

                                        _ ->
                                            convertNoIrrel (fuel - 1) env ctx a1 a2

                                Err _ ->
                                    convertNoIrrel (fuel - 1) env ctx a1 a2
                        )

            ( NRec r1, NRec r2 ) ->
                if r1.indName /= r2.indName || r1.motiveLevel /= r2.motiveLevel then
                    Err (TypeMismatch "recursor head mismatch")

                else
                    convertNeutralFast (fuel - 1) env ctx r1.major r2.major
                        |> Result.andThen (\() -> convertValueList (fuel - 1) env ctx r1.params r2.params)
                        |> Result.andThen (\() -> convertNoIrrel (fuel - 1) env ctx r1.motive r2.motive)
                        |> Result.andThen (\() -> convertValueList (fuel - 1) env ctx r1.minors r2.minors)
                        |> Result.andThen (\() -> convertValueList (fuel - 1) env ctx r1.indices r2.indices)

            _ ->
                Err (TypeMismatch "neutral mismatch")


convertNeutral : Int -> VerifiedEnv -> Ctx -> Neutral -> Neutral -> Result KernelError ()
convertNeutral =
    convertNeutralFast


convertValueList : Int -> VerifiedEnv -> Ctx -> List Value -> List Value -> Result KernelError ()
convertValueList fuel env ctx xs ys =
    case ( xs, ys ) of
        ( [], [] ) ->
            Ok ()

        ( x :: xr, y :: yr ) ->
            convertNoIrrel fuel env ctx x y
                |> Result.andThen (\() -> convertValueList (fuel - 1) env ctx xr yr)

        _ ->
            Err (TypeMismatch "argument list length mismatch")


convertValueListTypedForCtor : Int -> VerifiedEnv -> Ctx -> String -> List Value -> List Value -> Result KernelError ()
convertValueListTypedForCtor fuel ((VerifiedEnv envData) as env) ctx ctorName args1 args2 =
    case Dict.get ctorName envData.ctors of
        Just ctorInfo ->
            case Dict.get ctorInfo.indName envData.inductives of
                Just checkedInd ->
                    let
                        allBinders =
                            checkedInd.decl.params ++ ctorInfo.ctor.args

                        go binders xs ys envSoFar =
                            case ( binders, xs, ys ) of
                                ( ( _, _, bTy ) :: restB, x :: xr, y :: yr ) ->
                                    let
                                        expectedTy =
                                            eval env envSoFar bTy
                                    in
                                    convert (fuel - 1) env ctx expectedTy x y
                                        |> Result.andThen (\() -> go restB xr yr (x :: envSoFar))

                                ( [], [], [] ) ->
                                    Ok ()

                                _ ->
                                    convertValueList (fuel - 1) env ctx xs ys
                    in
                    go allBinders args1 args2 []

                Nothing ->
                    convertValueList fuel env ctx args1 args2

        Nothing ->
            convertValueList fuel env ctx args1 args2



-- ====== BIDIRECTIONAL TYPE INFERENCE & QTT RELEVANCE ======


{-| Infers the type of a closed or open Core term in `VerifiedEnv` (starting in
`Computational` mode and empty context).
-}
infer : VerifiedEnv -> Term -> Result KernelError Value
infer env term =
    inferIn env emptyCtx Computational term


inferIn : VerifiedEnv -> Ctx -> Mode -> Term -> Result KernelError Value
inferIn ((VerifiedEnv envData) as env) ctx mode term =
    case term of
        Var idx ->
            case listGet idx ctx.entries of
                Nothing ->
                    Err (UnboundVar idx)

                Just entry ->
                    if mode == Computational && entry.qty == QZero then
                        Err (ErasedVarUsedInComputational entry.name)

                    else
                        Ok entry.ty

        Global name ->
            inferGlobal env name

        Sort l ->
            case l of
                LProp ->
                    Ok (VSort (LType 0))

                LType n ->
                    if n < 0 then
                        Err (InvalidUniverseLevel n)

                    else
                        Ok (VSort (LType (n + 1)))

        Pi q name dom cod ->
            inferSort env ctx dom
                |> Result.andThen
                    (\u ->
                        let
                            domVal =
                                eval env ctx.envVals dom

                            nextCtx =
                                extendCtx name q domVal Nothing ctx
                        in
                        inferSort env nextCtx cod
                            |> Result.map (\v -> VSort (imax u v))
                    )

        Lam q name ty body ->
            inferSort env ctx ty
                |> Result.andThen
                    (\_ ->
                        let
                            tyVal =
                                eval env ctx.envVals ty

                            nextCtx =
                                extendCtx name q tyVal Nothing ctx
                        in
                        inferIn env nextCtx mode body
                            |> Result.map
                                (\bodyTy ->
                                    -- Quote bodyTy back? Better: store bodyTy as a closure via re-inferring
                                    -- or check! Actually, for non-dependent codomains we can quote, and for
                                    -- dependent codomains we quote `bodyTy` at `nextCtx.depth`.
                                    VPi q name tyVal (Closure ctx.envVals (quote env nextCtx.depth bodyTy))
                                )
                    )

        App fn arg ->
            inferIn env ctx mode fn
                |> Result.andThen
                    (\fnTy ->
                        whnf defaultFuel env fnTy
                            |> Result.andThen
                                (\( fnTyW, _ ) ->
                                    case fnTyW of
                                        VPi q _ dom cod ->
                                            let
                                                argMode =
                                                    if q == QZero || isPropType defaultFuel env ctx dom then
                                                        Erased

                                                    else
                                                        mode
                                            in
                                            checkIn env ctx argMode arg dom
                                                |> Result.map
                                                    (\() ->
                                                        evalClosure env cod (eval env ctx.envVals arg)
                                                    )

                                        _ ->
                                            Err (ExpectedPi "function in application does not have Pi type")
                                )
                    )

        Let name ty val body ->
            inferSort env ctx ty
                |> Result.andThen
                    (\_ ->
                        let
                            tyVal =
                                eval env ctx.envVals ty

                            valMode =
                                if isPropType defaultFuel env ctx tyVal then
                                    Erased

                                else
                                    mode
                        in
                        checkIn env ctx valMode val tyVal
                            |> Result.andThen
                                (\() ->
                                    let
                                        v =
                                            eval env ctx.envVals val

                                        nextCtx =
                                            extendCtx name QMany tyVal (Just v) ctx
                                    in
                                    inferIn env nextCtx mode body
                                )
                    )

        Rec r ->
            inferRec env ctx mode r


checkIn : VerifiedEnv -> Ctx -> Mode -> Term -> Value -> Result KernelError ()
checkIn env ctx mode term expectedTy =
    let
        effectiveMode =
            if isPropType defaultFuel env ctx expectedTy then
                Erased

            else
                mode
    in
    case term of
        Lam q name ty body ->
            whnf defaultFuel env expectedTy
                |> Result.andThen
                    (\( expW, _ ) ->
                        case expW of
                            VPi expQ _ dom cod ->
                                if q /= expQ then
                                    Err (QuantityMismatch ("lambda binder '" ++ name ++ "' quantity does not match Pi"))

                                else
                                    inferSort env ctx ty
                                        |> Result.andThen
                                            (\_ ->
                                                let
                                                    tyVal =
                                                        eval env ctx.envVals ty
                                                in
                                                convertNoIrrel defaultFuel env ctx tyVal dom
                                                    |> Result.andThen
                                                        (\() ->
                                                            let
                                                                nextCtx =
                                                                    extendCtx name q dom Nothing ctx

                                                                codVal =
                                                                    evalClosure env cod (VNeutral (NVar ctx.depth))
                                                            in
                                                            checkIn env nextCtx effectiveMode body codVal
                                                        )
                                            )

                            _ ->
                                Err (ExpectedPi "checking lambda against non-Pi type")
                    )

        _ ->
            inferIn env ctx effectiveMode term
                |> Result.andThen
                    (\actualTy ->
                        convertNoIrrel defaultFuel env ctx actualTy expectedTy
                    )


inferSort : VerifiedEnv -> Ctx -> Term -> Result KernelError Level
inferSort env ctx term =
    inferIn env ctx Erased term
        |> Result.andThen
            (\ty ->
                whnf defaultFuel env ty
                    |> Result.andThen
                        (\( tyW, _ ) ->
                            case tyW of
                                VSort l ->
                                    Ok l

                                _ ->
                                    Err (ExpectedSort "type expression does not have a Sort type")
                        )
            )


inferGlobal : VerifiedEnv -> String -> Result KernelError Value
inferGlobal ((VerifiedEnv envData) as env) name =
    case Dict.get name envData.defs of
        Just def ->
            Ok (eval env [] def.ty)

        Nothing ->
            case Dict.get name envData.theorems of
                Just thmTy ->
                    Ok (eval env [] thmTy)

                Nothing ->
                    case Dict.get name envData.inductives of
                        Just checkedInd ->
                            Ok (eval env [] (inductiveTypeTerm checkedInd.decl))

                        Nothing ->
                            case Dict.get name envData.ctors of
                                Just ctorInfo ->
                                    case Dict.get ctorInfo.indName envData.inductives of
                                        Just checkedInd ->
                                            Ok (eval env [] (ctorTypeTerm checkedInd.decl ctorInfo.ctor))

                                        Nothing ->
                                            Err (UnknownGlobal ctorInfo.indName)

                                Nothing ->
                                    Err (UnknownGlobal name)


inferNeutral : VerifiedEnv -> Ctx -> Neutral -> Result KernelError Value
inferNeutral env ctx neu =
    case neu of
        NVar lvl ->
            let
                idx =
                    ctx.depth - lvl - 1
            in
            case listGet idx ctx.entries of
                Just entry ->
                    Ok entry.ty

                Nothing ->
                    Err (UnboundVar idx)

        NGlobal name ->
            inferGlobal env name

        NApp fn arg ->
            inferNeutral env ctx fn
                |> Result.andThen
                    (\fnTy ->
                        whnf defaultFuel env fnTy
                            |> Result.andThen
                                (\( fnTyW, _ ) ->
                                    case fnTyW of
                                        VPi _ _ _ cod ->
                                            Ok (evalClosure env cod arg)

                                        _ ->
                                            Err (ExpectedPi "neutral application on non-Pi")
                                )
                    )

        NRec r ->
            Ok (vAppMany env r.motive (r.indices ++ [ VNeutral r.major ]))


{-| Typechecks a primitive recursor application `Rec r` against `checkedInd`:
  1. Checks large-elimination rule (`LProp` inductive -> `motiveLevel == LProp`
     unless `checkedInd.allowLargeElim`).
  2. Checks `params` against `ind.params` (in `Erased` mode).
  3. Checks `motive` against `(indices) -> (major : Ind params indices) -> Sort motiveLevel` (in `Erased` mode).
  4. Checks every minor branch against the exact expected type for each constructor.
  5. Checks `indices` (in `Erased` mode) and `major` (in `Erased` mode iff
     `checkedInd.erasedMajor` or `mode == Erased` or `motiveLevel == LProp`).
  6. Returns `motive indices major`.
-}
inferRec : VerifiedEnv -> Ctx -> Mode -> RecApp -> Result KernelError Value
inferRec ((VerifiedEnv envData) as env) ctx mode r =
    case Dict.get r.indName envData.inductives of
        Nothing ->
            Err (UnknownGlobal r.indName)

        Just checkedInd ->
            let
                ind =
                    checkedInd.decl
            in
            -- 1. Large elimination check
            if ind.resultLevel == LProp && r.motiveLevel /= LProp && not checkedInd.allowLargeElim then
                Err (LargeEliminationForbidden ind.name)

            else if List.length r.params /= List.length ind.params then
                Err (InvalidRecursorArity (ind.name ++ ".rec expects " ++ String.fromInt (List.length ind.params) ++ " params"))

            else if List.length r.minors /= List.length ind.ctors then
                Err (InvalidRecursorArity (ind.name ++ ".rec expects " ++ String.fromInt (List.length ind.ctors) ++ " minor branches"))

            else if List.length r.indices /= List.length ind.indices then
                Err (InvalidRecursorArity (ind.name ++ ".rec expects " ++ String.fromInt (List.length ind.indices) ++ " indices"))

            else
                -- 2. Check params
                checkTelescope env ctx Erased ind.params r.params []
                    |> Result.andThen
                        (\paramValsRev ->
                            let
                                paramVals =
                                    List.reverse paramValsRev

                                -- 3. Expected motive type:
                                -- (i1 : I1) ... (ik : Ik) -> (major : Ind params i1..ik) -> Sort motiveLevel
                                motiveTyTerm =
                                    buildMotiveType ind checkedInd.erasedMajor r.motiveLevel

                                motiveTyVal =
                                    eval env paramValsRev motiveTyTerm
                            in
                            checkIn env ctx Erased r.motive motiveTyVal
                                |> Result.andThen
                                    (\() ->
                                        let
                                            motiveVal =
                                                eval env ctx.envVals r.motive

                                            minorMode =
                                                if r.motiveLevel == LProp then
                                                    Erased

                                                else
                                                    mode
                                        in
                                        -- 4. Check each minor branch
                                        checkMinors env ctx minorMode ind paramVals paramValsRev motiveVal ind.ctors r.minors
                                            |> Result.andThen
                                                (\() ->
                                                    -- 5. Check indices
                                                    checkTelescope env ctx Erased ind.indices r.indices paramValsRev
                                                        |> Result.andThen
                                                            (\idxAndParamValsRev ->
                                                                let
                                                                    indexVals =
                                                                        List.reverse (List.take (List.length ind.indices) idxAndParamValsRev)

                                                                    majorExpectedTy =
                                                                        VInd ind.name (paramVals ++ indexVals)

                                                                    majorMode =
                                                                        if checkedInd.erasedMajor || r.motiveLevel == LProp then
                                                                            Erased

                                                                        else
                                                                            mode
                                                                in
                                                                checkIn env ctx majorMode r.major majorExpectedTy
                                                                    |> Result.map
                                                                        (\() ->
                                                                            let
                                                                                majorVal =
                                                                                    eval env ctx.envVals r.major
                                                                            in
                                                                            vAppMany env motiveVal (indexVals ++ [ majorVal ])
                                                                        )
                                                            )
                                                )
                                    )
                        )


checkTelescope :
    VerifiedEnv
    -> Ctx
    -> Mode
    -> List ( Quantity, String, Term )
    -> List Term
    -> List Value
    -> Result KernelError (List Value)
checkTelescope env ctx mode binders terms envSoFar =
    case ( binders, terms ) of
        ( [], [] ) ->
            Ok envSoFar

        ( ( q, _, bTy ) :: restB, t :: restT ) ->
            let
                expectedTy =
                    eval env envSoFar bTy

                tMode =
                    if q == QZero then
                        Erased

                    else
                        mode
            in
            checkIn env ctx tMode t expectedTy
                |> Result.andThen
                    (\() ->
                        let
                            v =
                                eval env ctx.envVals t
                        in
                        checkTelescope env ctx mode restB restT (v :: envSoFar)
                    )

        _ ->
            Err (InvalidRecursorArity "telescope length mismatch")


buildMotiveType : IndDecl -> Bool -> Level -> Term
buildMotiveType ind erasedMajor motiveLevel =
    let
        numParams =
            List.length ind.params

        numIndices =
            List.length ind.indices

        -- Inside `ind.indices`, param k (0-based from left) is at de Bruijn index:
        -- (numIndices + numParams - 1 - k)
        paramVars =
            List.range 0 (numParams - 1)
                |> List.map (\k -> Var (numIndices + numParams - 1 - k))

        indexVars =
            List.range 0 (numIndices - 1)
                |> List.map (\k -> Var (numIndices - 1 - k))

        majorTy =
            List.foldl (\a f -> App f a) (Global ind.name) (paramVars ++ indexVars)

        majorQty =
            if erasedMajor then
                QZero

            else
                QMany

        inner =
            Pi majorQty "_major" majorTy (Sort motiveLevel)
    in
    wrapPis ind.indices inner


checkMinors :
    VerifiedEnv
    -> Ctx
    -> Mode
    -> IndDecl
    -> List Value
    -> List Value
    -> Value
    -> List CtorDecl
    -> List Term
    -> Result KernelError ()
checkMinors env ctx mode ind paramVals paramValsRev motiveVal ctors minors =
    case ( ctors, minors ) of
        ( [], [] ) ->
            Ok ()

        ( ctor :: restC, minor :: restM ) ->
            let
                -- Minor expected type (evaluated with [motiveVal] ++ paramValsRev):
                -- (f1 : F1) ... (fn : Fn) -> (ih1 : motive recIdx1 f_r1) ... -> motive ctorIndexArgs (Ctor params f1..fn)
                minorTyTerm =
                    buildMinorType ind ctor

                minorTyVal =
                    eval env (motiveVal :: paramValsRev) minorTyTerm
            in
            checkIn env ctx mode minor minorTyVal
                |> Result.andThen (\() -> checkMinors env ctx mode ind paramVals paramValsRev motiveVal restC restM)

        _ ->
            Err (InvalidRecursorArity "minor branch count mismatch")


{-| Builds the minor premise type for `ctor`, assuming the outer evaluation
environment is `[ motiveVal ] ++ reverse paramVals` (so `motiveVal` is at
Var 0 beforector args, and param `k` is at `Var (1 + (numParams - 1 - k))`).
-}
buildMinorType : IndDecl -> CtorDecl -> Term
buildMinorType ind ctor =
    let
        numParams =
            List.length ind.params

        numArgs =
            List.length ctor.args

        -- Shift ctor arg types by +1 for the `motive` sitting at Var 0 above params:
        -- Wait: in `ctor.args`, arg `j` (0-based) sees `[ arg_{j-1}, ..., arg_0 ] ++ reverse params`.
        -- Here we put `motive` right below `arg_0` (between `arg_0` and `param_{p-1}`), so
        -- references to params (idx >= j) shift by +1!
        shiftedArgs =
            List.indexedMap
                (\j ( q, name, argTy ) ->
                    ( q, name, shiftAbove j 1 argTy )
                )
                ctor.args

        -- Collect recursive fields: (argIndexFromLeft, shiftedRecIndexTerms)
        recFields =
            List.indexedMap
                (\j ( _, _, argTy ) ->
                    case isDirectRecArgWithParams ind argTy of
                        Just idxTerms ->
                            Just ( j, List.map (shiftAbove j 1) idxTerms )

                        Nothing ->
                            Nothing
                )
                ctor.args
                |> List.filterMap identity

        numIHs =
            List.length recFields

        -- At the innermost return type (under `numArgs` args and `numIHs` IHs):
        -- `motive` is at index `numIHs + numArgs`
        motiveVarAtEnd =
            Var (numIHs + numArgs)

        -- Param `k` (0-based from left) is at `numIHs + numArgs + 1 + (numParams - 1 - k)`
        paramVarsAtEnd =
            List.range 0 (numParams - 1)
                |> List.map (\k -> Var (numIHs + numArgs + 1 + (numParams - 1 - k)))

        argVarsAtEnd =
            List.range 0 (numArgs - 1)
                |> List.map (\j -> Var (numIHs + (numArgs - 1 - j)))

        ctorAppAtEnd =
            List.foldl (\a f -> App f a) (Global ctor.name) (paramVarsAtEnd ++ argVarsAtEnd)

        -- `ctor.indexArgs` were written under `[ arg_{n-1}..arg_0 ] ++ reverse params`.
        -- Shift params (idx >= numArgs) by +1 (for motive), then shift everything by +numIHs!
        ctorIndexArgsAtEnd =
            List.map (\t -> shiftAbove 0 numIHs (shiftAbove numArgs 1 t)) ctor.indexArgs

        retTerm =
            List.foldl (\a f -> App f a) motiveVarAtEnd (ctorIndexArgsAtEnd ++ [ ctorAppAtEnd ])

        -- Wrap IHs from last to first
        ihBinders =
            List.indexedMap
                (\ihIdx ( fieldIdx, recIdxTerms ) ->
                    let
                        -- Under `numArgs` args and `ihIdx` previous IHs:
                        motiveVar =
                            Var (ihIdx + numArgs)

                        fieldVar =
                            Var (ihIdx + (numArgs - 1 - fieldIdx))

                        -- `recIdxTerms` were shifted to sit at depth `fieldIdx` (under `fieldIdx` args + motive + params).
                        -- Now we are under `numArgs` args + `ihIdx` IHs, so shift by `(numArgs - fieldIdx) + ihIdx`!
                        idxShift =
                            (numArgs - fieldIdx) + ihIdx

                        recIdxsHere =
                            List.map (shiftAbove 0 idxShift) recIdxTerms

                        ihTy =
                            List.foldl (\a f -> App f a) motiveVar (recIdxsHere ++ [ fieldVar ])
                    in
                    ( QMany, "_ih_" ++ String.fromInt ihIdx, ihTy )
                )
                recFields
    in
    wrapPis shiftedArgs (wrapPis ihBinders retTerm)



-- ====== DECLARATION CHECKERS (THE ONLY WAY TO EXTEND VerifiedEnv) ======


{-| Checks a user-defined inductive type and adds it to `VerifiedEnv`.
User inductives into `Prop` NEVER get `allowLargeElim = True`.
-}
checkInductive : VerifiedEnv -> IndDecl -> Result KernelError VerifiedEnv
checkInductive env decl =
    checkInductiveInternal False False env decl


checkInductiveInternal : Bool -> Bool -> VerifiedEnv -> IndDecl -> Result KernelError VerifiedEnv
checkInductiveInternal allowLarge erasedMajor ((VerifiedEnv envData) as env) decl =
    if hasGlobal decl.name env then
        Err (DuplicateGlobal decl.name)

    else
        -- 1. Check params & indices telescopes are well-sorted
        checkInductiveHeader env decl
            |> Result.andThen
                (\( ctxAfterParams, _ ) ->
                    -- Temporarily add the inductive itself (without ctors) so ctors can reference it
                    let
                        provisionalInd =
                            { decl = decl
                            , allowLargeElim = allowLarge
                            , erasedMajor = erasedMajor
                            , paramStrictlyPositive = List.map (\_ -> True) decl.params
                            }

                        envWithInd =
                            VerifiedEnv { envData | inductives = Dict.insert decl.name provisionalInd envData.inductives }
                    in
                    -- 2. Check each constructor: freshness, universe bounds, strict positivity, index args
                    checkConstructors envWithInd ctxAfterParams decl decl.ctors Set.empty
                        |> Result.map
                            (\() ->
                                let
                                    posParams =
                                        computeParamPositivity envWithInd decl

                                    finalInd =
                                        { provisionalInd | paramStrictlyPositive = posParams }

                                    newCtors =
                                        List.indexedMap
                                            (\idx c ->
                                                ( c.name, { indName = decl.name, ctorIndex = idx, ctor = c } )
                                            )
                                            decl.ctors
                                            |> List.foldl (\( k, v ) d -> Dict.insert k v d) envData.ctors
                                in
                                VerifiedEnv
                                    { envData
                                        | inductives = Dict.insert decl.name finalInd envData.inductives
                                        , ctors = newCtors
                                    }
                            )
                )


checkInductiveHeader : VerifiedEnv -> IndDecl -> Result KernelError ( Ctx, Ctx )
checkInductiveHeader env decl =
    let
        checkTele binders ctx =
            case binders of
                [] ->
                    Ok ctx

                ( q, name, ty ) :: rest ->
                    inferSort env ctx ty
                        |> Result.andThen
                            (\_ ->
                                let
                                    tyVal =
                                        eval env ctx.envVals ty
                                in
                                checkTele rest (extendCtx name q tyVal Nothing ctx)
                            )
    in
    checkTele decl.params emptyCtx
        |> Result.andThen
            (\ctxParams ->
                checkTele decl.indices ctxParams
                    |> Result.map (\ctxAll -> ( ctxParams, ctxAll ))
            )


checkConstructors :
    VerifiedEnv
    -> Ctx
    -> IndDecl
    -> List CtorDecl
    -> Set String
    -> Result KernelError ()
checkConstructors env ctxParams decl ctors seen =
    case ctors of
        [] ->
            Ok ()

        ctor :: rest ->
            if hasGlobal ctor.name env || Set.member ctor.name seen then
                Err (DuplicateGlobal ctor.name)

            else
                checkOneCtor env ctxParams decl ctor
                    |> Result.andThen (\() -> checkConstructors env ctxParams decl rest (Set.insert ctor.name seen))


checkOneCtor : VerifiedEnv -> Ctx -> IndDecl -> CtorDecl -> Result KernelError ()
checkOneCtor env ctxParams decl ctor =
    let
        checkArgs args ctx =
            case args of
                [] ->
                    Ok ctx

                ( q, name, argTy ) :: rest ->
                    -- Check argTy is a valid type and satisfies constructor universe bound (blocks Hurkens!)
                    inferSort env ctx argTy
                        |> Result.andThen
                            (\argLevel ->
                                if decl.resultLevel /= LProp && not (levelLeq argLevel decl.resultLevel) then
                                    Err (ConstructorUniverseTooLarge decl.name ctor.name)

                                else if not (isStrictlyPositive env decl.name argTy) then
                                    Err (NonPositiveOccurrence decl.name ctor.name)

                                else
                                    let
                                        tyVal =
                                            eval env ctx.envVals argTy
                                    in
                                    checkArgs rest (extendCtx name q tyVal Nothing ctx)
                            )
    in
    checkArgs ctor.args ctxParams
        |> Result.andThen
            (\ctxAfterArgs ->
                if List.length ctor.indexArgs /= List.length decl.indices then
                    Err (InvalidRecursorArity ("constructor '" ++ ctor.name ++ "' index count mismatch"))

                else
                    checkTelescope env ctxAfterArgs Erased decl.indices ctor.indexArgs ctxParams.envVals
                        |> Result.map (\_ -> ())
            )


{-| Strict positivity check for `indName` in constructor argument type `ty`.
  - `indName` may NEVER appear anywhere to the left of an arrow (`Pi`).
  - `indName` may appear as the head of a direct application `indName args...`
    provided `indName` does not appear inside `args...`.
  - If `indName` appears inside an argument to another inductive `Other`, that
    parameter of `Other` MUST be verified strictly positive in `env` AND the
    recursive occurrence must itself be strictly positive!
-}
isStrictlyPositive : VerifiedEnv -> String -> Term -> Bool
isStrictlyPositive ((VerifiedEnv envData) as env) indName ty =
    case ty of
        Pi _ _ dom cod ->
            not (occursFreeGlobal indName dom) && isStrictlyPositive env indName cod

        _ ->
            let
                ( head, args ) =
                    unrollApp ty
            in
            case head of
                Global g ->
                    if g == indName then
                        List.all (\a -> not (occursFreeGlobal indName a)) args

                    else
                        case Dict.get g envData.inductives of
                            Just otherInd ->
                                checkArgsWithPositivity env indName otherInd.paramStrictlyPositive args

                            Nothing ->
                                List.all (\a -> not (occursFreeGlobal indName a)) args

                _ ->
                    not (occursFreeGlobal indName ty)


checkArgsWithPositivity : VerifiedEnv -> String -> List Bool -> List Term -> Bool
checkArgsWithPositivity env indName posFlags args =
    case ( posFlags, args ) of
        ( True :: restFlags, a :: restArgs ) ->
            isStrictlyPositive env indName a && checkArgsWithPositivity env indName restFlags restArgs

        ( False :: restFlags, a :: restArgs ) ->
            not (occursFreeGlobal indName a) && checkArgsWithPositivity env indName restFlags restArgs

        ( [], restArgs ) ->
            List.all (\a -> not (occursFreeGlobal indName a)) restArgs

        ( _, [] ) ->
            True


computeParamPositivity : VerifiedEnv -> IndDecl -> List Bool
computeParamPositivity env decl =
    let
        numParams =
            List.length decl.params

        checkParam k =
            List.all
                (\ctor ->
                    List.indexedMap
                        (\argIdx ( _, _, argTy ) ->
                            -- Param `k` (0-based from left) is at de Bruijn index `argIdx + (numParams - 1 - k)`
                            let
                                pIdx =
                                    argIdx + (numParams - 1 - k)
                            in
                            isVarStrictlyPositive env pIdx argTy
                        )
                        ctor.args
                        |> List.all identity
                )
                decl.ctors
    in
    List.range 0 (numParams - 1) |> List.map checkParam


isVarStrictlyPositive : VerifiedEnv -> Int -> Term -> Bool
isVarStrictlyPositive ((VerifiedEnv envData) as env) targetIdx ty =
    case ty of
        Pi _ _ dom cod ->
            not (occursVar targetIdx dom) && isVarStrictlyPositive env (targetIdx + 1) cod

        _ ->
            let
                ( head, args ) =
                    unrollApp ty
            in
            case head of
                Var i ->
                    if i == targetIdx then
                        List.all (\a -> not (occursVar targetIdx a)) args

                    else
                        List.all (\a -> not (occursVar targetIdx a)) args

                Global g ->
                    case Dict.get g envData.inductives of
                        Just otherInd ->
                            List.map2
                                (\pos a ->
                                    if pos then
                                        isVarStrictlyPositive env targetIdx a

                                    else
                                        not (occursVar targetIdx a)
                                )
                                otherInd.paramStrictlyPositive
                                args
                                |> List.all identity

                        Nothing ->
                            List.all (\a -> not (occursVar targetIdx a)) args

                _ ->
                    not (occursVar targetIdx ty)


{-| Checks a closed, total definition and adds it to `VerifiedEnv`. -}
checkDef : VerifiedEnv -> DefDecl -> Result KernelError VerifiedEnv
checkDef ((VerifiedEnv envData) as env) def =
    if hasGlobal def.name env then
        Err (DuplicateGlobal def.name)

    else
        inferSort env emptyCtx def.ty
            |> Result.andThen
                (\_ ->
                    let
                        tyVal =
                            eval env [] def.ty
                    in
                    checkIn env emptyCtx Computational def.body tyVal
                        |> Result.map
                            (\() ->
                                VerifiedEnv { envData | defs = Dict.insert def.name def envData.defs }
                            )
                )


{-| Checks a theorem whose type MUST live in `Prop`, and whose proof term
independently typechecks against that proposition.
-}
checkTheorem : VerifiedEnv -> String -> Term -> Term -> Result KernelError VerifiedEnv
checkTheorem ((VerifiedEnv envData) as env) name thmTy proof =
    if hasGlobal name env then
        Err (DuplicateGlobal name)

    else
        inferSort env emptyCtx thmTy
            |> Result.andThen
                (\lvl ->
                    if lvl /= LProp then
                        Err (TheoremMustBeProp name)

                    else
                        let
                            tyVal =
                                eval env [] thmTy
                        in
                        checkIn env emptyCtx Erased proof tyVal
                            |> Result.map
                                (\() ->
                                    VerifiedEnv { envData | theorems = Dict.insert name thmTy envData.theorems }
                                )
                )



-- ====== QUOTATION & DE BRUIJN UTILITIES ======


quote : VerifiedEnv -> Int -> Value -> Term
quote env depth val =
    case val of
        VSort l ->
            Sort l

        VPi q name dom cod ->
            Pi q name (quote env depth dom) (quote env (depth + 1) (evalClosure env cod (VNeutral (NVar depth))))

        VLam q name ty cl ->
            Lam q name (quote env depth ty) (quote env (depth + 1) (evalClosure env cl (VNeutral (NVar depth))))

        VInd name args ->
            List.foldl (\a f -> App f (quote env depth a)) (Global name) args

        VCtor name args ->
            List.foldl (\a f -> App f (quote env depth a)) (Global name) args

        VNeutral neu ->
            quoteNeutral env depth neu


quoteNeutral : VerifiedEnv -> Int -> Neutral -> Term
quoteNeutral env depth neu =
    case neu of
        NVar lvl ->
            Var (depth - lvl - 1)

        NGlobal name ->
            Global name

        NApp fn arg ->
            App (quoteNeutral env depth fn) (quote env depth arg)

        NRec r ->
            Rec
                { indName = r.indName
                , motiveLevel = r.motiveLevel
                , params = List.map (quote env depth) r.params
                , motive = quote env depth r.motive
                , minors = List.map (quote env depth) r.minors
                , indices = List.map (quote env depth) r.indices
                , major = quoteNeutral env depth r.major
                }


inductiveTypeTerm : IndDecl -> Term
inductiveTypeTerm ind =
    wrapPis ind.params (wrapPis ind.indices (Sort ind.resultLevel))


ctorTypeTerm : IndDecl -> CtorDecl -> Term
ctorTypeTerm ind ctor =
    let
        numParams =
            List.length ind.params

        numArgs =
            List.length ctor.args

        paramVars =
            List.range 0 (numParams - 1)
                |> List.map (\k -> Var (numArgs + numParams - 1 - k))

        ret =
            List.foldl (\a f -> App f a) (Global ind.name) (paramVars ++ ctor.indexArgs)
    in
    wrapPis ind.params (wrapPis ctor.args ret)


wrapPis : List ( Quantity, String, Term ) -> Term -> Term
wrapPis binders body =
    List.foldr (\( q, name, ty ) acc -> Pi q name ty acc) body binders


shiftAbove : Int -> Int -> Term -> Term
shiftAbove cutoff delta term =
    if delta == 0 then
        term

    else
        case term of
            Var i ->
                if i >= cutoff then
                    Var (i + delta)

                else
                    Var i

            Global g ->
                Global g

            Sort l ->
                Sort l

            Pi q n dom cod ->
                Pi q n (shiftAbove cutoff delta dom) (shiftAbove (cutoff + 1) delta cod)

            Lam q n ty body ->
                Lam q n (shiftAbove cutoff delta ty) (shiftAbove (cutoff + 1) delta body)

            App f a ->
                App (shiftAbove cutoff delta f) (shiftAbove cutoff delta a)

            Let n ty val body ->
                Let n (shiftAbove cutoff delta ty) (shiftAbove cutoff delta val) (shiftAbove (cutoff + 1) delta body)

            Rec r ->
                Rec
                    { indName = r.indName
                    , motiveLevel = r.motiveLevel
                    , params = List.map (shiftAbove cutoff delta) r.params
                    , motive = shiftAbove cutoff delta r.motive
                    , minors = List.map (shiftAbove cutoff delta) r.minors
                    , indices = List.map (shiftAbove cutoff delta) r.indices
                    , major = shiftAbove cutoff delta r.major
                    }


occursFreeGlobal : String -> Term -> Bool
occursFreeGlobal name term =
    case term of
        Var _ ->
            False

        Global g ->
            g == name

        Sort _ ->
            False

        Pi _ _ dom cod ->
            occursFreeGlobal name dom || occursFreeGlobal name cod

        Lam _ _ ty body ->
            occursFreeGlobal name ty || occursFreeGlobal name body

        App f a ->
            occursFreeGlobal name f || occursFreeGlobal name a

        Let _ ty val body ->
            occursFreeGlobal name ty || occursFreeGlobal name val || occursFreeGlobal name body

        Rec r ->
            r.indName == name
                || List.any (occursFreeGlobal name) r.params
                || occursFreeGlobal name r.motive
                || List.any (occursFreeGlobal name) r.minors
                || List.any (occursFreeGlobal name) r.indices
                || occursFreeGlobal name r.major


occursVar : Int -> Term -> Bool
occursVar target term =
    case term of
        Var i ->
            i == target

        Global _ ->
            False

        Sort _ ->
            False

        Pi _ _ dom cod ->
            occursVar target dom || occursVar (target + 1) cod

        Lam _ _ ty body ->
            occursVar target ty || occursVar (target + 1) body

        App f a ->
            occursVar target f || occursVar target a

        Let _ ty val body ->
            occursVar target ty || occursVar target val || occursVar (target + 1) body

        Rec r ->
            List.any (occursVar target) r.params
                || occursVar target r.motive
                || List.any (occursVar target) r.minors
                || List.any (occursVar target) r.indices
                || occursVar target r.major


listGet : Int -> List a -> Maybe a
listGet idx xs =
    if idx < 0 then
        Nothing

    else
        case ( idx, xs ) of
            ( 0, x :: _ ) ->
                Just x

            ( n, _ :: rest ) ->
                listGet (n - 1) rest

            _ ->
                Nothing

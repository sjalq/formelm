module FormElm.Tactic exposing
    ( runTactics
    , normalizeTerm
    )

{-| Proof-producing tactic engine for FormElm.

Every tactic runs OUTSIDE the trusted kernel and synthesizes an explicit
closed `FormElm.Kernel.Term` proof. That proof term is then independently
re-checked by `FormElm.Kernel.checkTheorem` — a tactic bug can NEVER forge an
unsound theorem.

Supported tactics:
  - `intro x y ...`
  - `refl`, `simp`
  - `exact <term>`, `apply <term>`
  - `rewrite <term>` / `rewrite <- <term>`
  - `induction <var>` / `cases <var>` with `case <Ctor> <binders> -> ...`
  - `split` with `case Left -> ...` / `case Right -> ...`
  - `left`, `right`
  - `destruct <hyp> as <vars>`
  - `contradiction`
  - `omega` (certified `Nat` inequality / arithmetic solver)
  - `generalize <expr> as <var>`
  - `discriminate <hyp>`, `injection <hyp> as h1 ...`, `cong <fn>`
  - `?hole` (interactive goal inspection)

-}

import FormElm.Elab as Elab exposing (ElabCtx)
import FormElm.Kernel as K exposing (Level(..), Quantity(..), Term(..))
import FormElm.Surface as S exposing (CaseArm, Tactic(..))


runTactics : K.VerifiedEnv -> Term -> List Tactic -> Result String Term
runTactics env goalTy tactics =
    runInCtx env Elab.emptyElabCtx goalTy tactics


runInCtx : K.VerifiedEnv -> ElabCtx -> Term -> List Tactic -> Result String Term
runInCtx env ctx goalTy tactics =
    case tactics of
        [] ->
            Err ("Tactic script ended with unsolved goal:\n" ++ Elab.formatGoal ctx (normalizeTerm env ctx goalTy))

        tac :: rest ->
            case tac of
                TAt lineNum inner ->
                    runInCtx env ctx goalTy (inner :: rest)
                        |> Result.mapError
                            (\err ->
                                if String.contains "(line " err then
                                    err

                                else
                                    err ++ " (line " ++ String.fromInt lineNum ++ ")"
                            )

                THoleTactic holeName ->
                    Err
                        ("Hole ?"
                            ++ holeName
                            ++ ":\n"
                            ++ Elab.formatGoal ctx (normalizeTerm env ctx goalTy)
                        )

                TIntro names ->
                    runIntro env ctx goalTy names rest

                TRefl ->
                    runRefl env ctx goalTy

                TSimp lemmas ->
                    runSimp 16 env ctx goalTy lemmas rest

                TExact sTerm ->
                    Elab.elabTermWithExpected env ctx (Just goalTy) sTerm

                TApply sTerm ->
                    Elab.elabTerm env ctx sTerm
                        |> Result.andThen
                            (\cTerm ->
                                Elab.inferCoreInElabCtx env ctx cTerm
                                    |> Result.andThen
                                        (\fnTy ->
                                            case fnTy of
                                                Pi _ _ dom _ ->
                                                    runInCtx env ctx dom rest
                                                        |> Result.map (\argProof -> App cTerm argProof)

                                                _ ->
                                                    Ok cTerm
                                        )
                            )

                TRewrite reversed sTerm ->
                    runRewrite env ctx goalTy reversed sTerm rest

                TInduction varName arms ->
                    runInduction env ctx goalTy varName True arms

                TCases varName arms ->
                    runInduction env ctx goalTy varName False arms

                TSplit arms ->
                    runSplit env ctx goalTy arms

                TLeft ->
                    runOrBranch env ctx goalTy True rest

                TRight ->
                    runOrBranch env ctx goalTy False rest

                TDestruct hypName binders ->
                    runDestruct env ctx goalTy hypName binders rest

                TContradiction ->
                    runContradiction env ctx goalTy

                TOmega ->
                    runOmega env ctx goalTy

                TDecide ->
                    runDecide 256 env ctx goalTy

                TGeneralize sExpr newVar ->
                    Elab.elabTerm env ctx sExpr
                        |> Result.andThen
                            (\cExpr ->
                                Elab.inferCoreInElabCtx env ctx cExpr
                                    |> Result.andThen
                                        (\exprTy ->
                                            let
                                                normGoal =
                                                    normalizeTerm env ctx goalTy

                                                normExpr =
                                                    normalizeTerm env ctx cExpr

                                                abstractedGoal =
                                                    abstractTerm (Elab.shiftCore 0 1 normExpr) 0 (Elab.shiftCore 0 1 normGoal)

                                                genPi =
                                                    Pi QMany newVar exprTy abstractedGoal
                                            in
                                            runInCtx env ctx genPi rest
                                                |> Result.map (\genProof -> App genProof cExpr)
                                        )
                            )

                TDiscriminate hypName ->
                    runDiscriminate env ctx goalTy hypName

                TInjection hypName newNames ->
                    runInjection env ctx goalTy hypName newNames rest

                TCong sFn ->
                    Elab.elabTerm env ctx sFn
                        |> Result.andThen
                            (\cFn ->
                                case extractEq (normalizeTerm env ctx goalTy) of
                                    Just ( eqTy, App _ x, App _ y ) ->
                                        Elab.inferCoreInElabCtx env ctx x
                                            |> Result.andThen
                                                (\xTy ->
                                                    let
                                                        subGoal =
                                                            App (App (App (Global "Eq") xTy) x) y
                                                    in
                                                    runInCtx env ctx subGoal rest
                                                        |> Result.map
                                                            (\eqProof ->
                                                                buildCongProof xTy eqTy cFn x y eqProof
                                                            )
                                                )

                                    _ ->
                                        Err "cong requires goal of form Eq (f x) (f y)"
                            )


runIntro : K.VerifiedEnv -> ElabCtx -> Term -> List String -> List Tactic -> Result String Term
runIntro env ctx goalTy names rest =
    case names of
        [] ->
            runInCtx env ctx goalTy rest

        n :: moreNames ->
            let
                normGoal =
                    case goalTy of
                        Pi _ _ _ _ ->
                            goalTy

                        _ ->
                            normalizeTerm env ctx goalTy
            in
            case normGoal of
                Pi q _ dom cod ->
                    runIntro env (Elab.extendElabCtx n q dom ctx) cod moreNames rest
                        |> Result.map (\body -> Lam q n dom body)

                _ ->
                    Err ("intro '" ++ n ++ "': goal is not a Pi/function type")


runRefl : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
runRefl env ctx goalTy =
    let
        normGoal =
            normalizeTerm env ctx goalTy
    in
    case extractEq normGoal of
        Just ( eqTy, lhs, rhs ) ->
            case K.convertInCtx env ctx lhs rhs of
                Ok () ->
                    Ok (App (App (Global "Refl") eqTy) lhs)

                Err _ ->
                    let
                        lhsStr =
                            Elab.formatCoreTerm ctx (normalizeTerm env ctx lhs)

                        rhsStr =
                            Elab.formatCoreTerm ctx (normalizeTerm env ctx rhs)
                    in
                    Err
                        ("refl could not prove these two sides are equal:\n\n"
                            ++ "  Left side:   "
                            ++ lhsStr
                            ++ "\n  Right side:  "
                            ++ rhsStr
                        )

        Nothing ->
            if normGoal == Global "TrueProp" then
                Ok (Global "Triv")

            else
                Err "refl: goal is not an Eq proposition"


{-| `simp [lem1, lem2, ...]`:
Normalizes the goal, iteratively applies rewrite lemmas (including instantiating
quantified `Eq` lemmas against subterms of the goal) with cycle prevention,
and closes with `refl` when no further tactics follow.
-}
type alias SimpStep =
    { targetTerm : Term
    , replacementTerm : Term
    , eqA : Term
    , usedProof : Term
    , newGoal : Term
    }


runSimp : Int -> K.VerifiedEnv -> ElabCtx -> Term -> List S.STerm -> List Tactic -> Result String Term
runSimp fuel env ctx goalTy lemmas rest =
    if fuel <= 0 || List.isEmpty lemmas then
        let
            normGoal =
                normalizeTerm env ctx goalTy
        in
        case rest of
            [] ->
                runRefl env ctx normGoal

            _ ->
                runInCtx env ctx normGoal rest

    else
        let
            stepAttempt =
                case tryOneSimpStep env ctx goalTy lemmas of
                    Just step ->
                        Just ( goalTy, step )

                    Nothing ->
                        let
                            normGoal =
                                normalizeTerm env ctx goalTy
                        in
                        tryOneSimpStep env ctx normGoal lemmas
                            |> Maybe.map (\step -> ( normGoal, step ))
        in
        case stepAttempt of
            Just ( baseGoal, step ) ->
                if step.newGoal == baseGoal then
                    let
                        normGoal =
                            normalizeTerm env ctx goalTy
                    in
                    case rest of
                        [] ->
                            runRefl env ctx normGoal

                        _ ->
                            runInCtx env ctx normGoal rest

                else
                    let
                        motiveBodyClean =
                            abstractTerm (Elab.shiftCore 0 2 step.targetTerm) 1 (Elab.shiftCore 0 2 baseGoal)

                        motive =
                            Lam QZero "_y" step.eqA
                                (Lam QZero "_h"
                                    (App (App (App (Global "Eq") (Elab.shiftCore 0 1 step.eqA)) (Elab.shiftCore 0 1 step.replacementTerm)) (Var 0))
                                    motiveBodyClean
                                )
                    in
                    runSimp (fuel - 1) env ctx step.newGoal lemmas rest
                        |> Result.map
                            (\subProof ->
                                Rec
                                    { indName = "Eq"
                                    , motiveLevel = LProp
                                    , params = [ step.eqA, step.replacementTerm ]
                                    , motive = motive
                                    , minors = [ subProof ]
                                    , indices = [ step.targetTerm ]
                                    , major = step.usedProof
                                    }
                            )

            Nothing ->
                let
                    normGoal =
                        normalizeTerm env ctx goalTy
                in
                case rest of
                    [] ->
                        runRefl env ctx normGoal

                    _ ->
                        runInCtx env ctx normGoal rest


tryOneSimpStep : K.VerifiedEnv -> ElabCtx -> Term -> List S.STerm -> Maybe SimpStep
tryOneSimpStep env ctx normGoal lemmas =
    case lemmas of
        [] ->
            Nothing

        sLem :: more ->
            case Elab.elabTerm env ctx sLem |> Result.andThen (\cLem -> Elab.inferCoreInElabCtx env ctx cLem |> Result.map (\t -> ( cLem, t ))) of
                Ok ( cLem, lemTy ) ->
                    case instantiateEqLemmaForGoal env ctx normGoal cLem lemTy of
                        Just step ->
                            Just step

                        Nothing ->
                            tryOneSimpStep env ctx normGoal more

                Err _ ->
                    tryOneSimpStep env ctx normGoal more


instantiateEqLemmaForGoal : K.VerifiedEnv -> ElabCtx -> Term -> Term -> Term -> Maybe SimpStep
instantiateEqLemmaForGoal env ctx normGoal cLem lemTy =
    let
        ( binders, body ) =
            peelCorePis lemTy

        numBinders =
            List.length binders
    in
    case extractEq body of
        Nothing ->
            Nothing

        Just ( eqA, lhsTemplate, rhsTemplate ) ->
            if numBinders == 0 then
                let
                    normLhs =
                        normalizeTerm env ctx lhsTemplate

                    normRhs =
                        normalizeTerm env ctx rhsTemplate

                    motiveBodyAt0 =
                        abstractTerm (Elab.shiftCore 0 1 normLhs) 0 (Elab.shiftCore 0 1 normGoal)

                    newGoal =
                        normalizeTerm env ctx (Elab.substCore0 normRhs motiveBodyAt0)
                in
                if newGoal /= normGoal then
                    Just
                        { targetTerm = normLhs
                        , replacementTerm = normRhs
                        , eqA = eqA
                        , usedProof = buildSymProof eqA normLhs normRhs cLem
                        , newGoal = newGoal
                        }

                else
                    Nothing

            else
                let
                    subterms =
                        collectSubterms normGoal

                    trySubterms subs =
                        case subs of
                            [] ->
                                Nothing

                            sub :: restSubs ->
                                case matchPatternVars numBinders lhsTemplate sub [] of
                                    Just subst ->
                                        let
                                            args =
                                                List.range 0 (numBinders - 1)
                                                    |> List.map (\k -> lookupAssoc k subst)
                                        in
                                        case sequenceMaybes args of
                                            Just instArgs ->
                                                let
                                                    appliedProof =
                                                        List.foldl (\a f -> App f a) cLem instArgs

                                                    instLhs =
                                                        substBinders instArgs lhsTemplate

                                                    instRhs =
                                                        substBinders instArgs rhsTemplate

                                                    instEqA =
                                                        substBinders instArgs eqA

                                                    motiveBodyAt0 =
                                                        abstractTerm (Elab.shiftCore 0 1 instLhs) 0 (Elab.shiftCore 0 1 normGoal)

                                                    newGoal =
                                                        Elab.substCore0 instRhs motiveBodyAt0
                                                in
                                                if newGoal /= normGoal then
                                                    Just
                                                        { targetTerm = instLhs
                                                        , replacementTerm = instRhs
                                                        , eqA = instEqA
                                                        , usedProof = buildSymProof instEqA instLhs instRhs appliedProof
                                                        , newGoal = newGoal
                                                        }

                                                else
                                                    trySubterms restSubs

                                            Nothing ->
                                                trySubterms restSubs

                                    Nothing ->
                                        trySubterms restSubs
                in
                trySubterms subterms


peelCorePis : Term -> ( List ( Quantity, String, Term ), Term )
peelCorePis ty =
    let
        go t acc =
            case t of
                Pi q n dom cod ->
                    go cod (( q, n, dom ) :: acc)

                _ ->
                    ( List.reverse acc, t )
    in
    go ty []


collectSubterms : Term -> List Term
collectSubterms term =
    case term of
        App f a ->
            term :: collectSubterms f ++ collectSubterms a

        _ ->
            [ term ]


matchPatternVars : Int -> Term -> Term -> List ( Int, Term ) -> Maybe (List ( Int, Term ))
matchPatternVars numBinders pat target acc =
    case pat of
        Var i ->
            if i >= 0 && i < numBinders then
                let
                    k =
                        (numBinders - 1) - i
                in
                case lookupAssoc k acc of
                    Just existing ->
                        if existing == target then
                            Just acc

                        else
                            Nothing

                    Nothing ->
                        Just (( k, target ) :: acc)

            else if pat == target then
                Just acc

            else
                Nothing

        Global g1 ->
            case target of
                Global g2 ->
                    if g1 == g2 then
                        Just acc

                    else
                        Nothing

                _ ->
                    Nothing

        App f1 a1 ->
            case target of
                App f2 a2 ->
                    matchPatternVars numBinders f1 f2 acc
                        |> Maybe.andThen (matchPatternVars numBinders a1 a2)

                _ ->
                    Nothing

        _ ->
            if pat == target then
                Just acc

            else
                Nothing


substBinders : List Term -> Term -> Term
substBinders instArgs body =
    let
        n =
            List.length instArgs

        go depth t =
            case t of
                Var i ->
                    if i >= depth && i < depth + n then
                        let
                            k =
                                (n - 1) - (i - depth)
                        in
                        listGet k instArgs
                            |> Maybe.map (Elab.shiftCore 0 depth)
                            |> Maybe.withDefault (Var i)

                    else if i >= depth + n then
                        Var (i - n)

                    else
                        Var i

                App f a ->
                    App (go depth f) (go depth a)

                Pi q nm d c ->
                    Pi q nm (go depth d) (go (depth + 1) c)

                Lam q nm ty b ->
                    Lam q nm (go depth ty) (go (depth + 1) b)

                _ ->
                    t
    in
    go 0 body


lookupAssoc : k -> List ( k, v ) -> Maybe v
lookupAssoc k xs =
    case xs of
        [] ->
            Nothing

        ( key, val ) :: rest ->
            if key == k then
                Just val

            else
                lookupAssoc k rest


runSplit : K.VerifiedEnv -> ElabCtx -> Term -> List CaseArm -> Result String Term
runSplit env ctx goalTy arms =
    let
        normGoal =
            normalizeTerm env ctx goalTy
    in
    case normGoal of
        App (App (Global "And") p) q ->
            let
                leftArm =
                    findArm "Left" arms |> Maybe.withDefault (listGet 0 arms |> Maybe.withDefault { ctorName = "Left", binders = [], tactics = [] })

                rightArm =
                    findArm "Right" arms |> Maybe.withDefault (listGet 1 arms |> Maybe.withDefault { ctorName = "Right", binders = [], tactics = [] })
            in
            if List.length arms < 2 then
                Err "split: expected two arms ('case Left -> ...' and 'case Right -> ...')"

            else
                Result.map2
                    (\pProof qProof ->
                        App (App (App (App (Global "MkAnd") p) q) pProof) qProof
                    )
                    (runInCtx env ctx p leftArm.tactics)
                    (runInCtx env ctx q rightArm.tactics)

        _ ->
            Err "split: goal is not an 'And' conjunction"


runOrBranch : K.VerifiedEnv -> ElabCtx -> Term -> Bool -> List Tactic -> Result String Term
runOrBranch env ctx goalTy isLeft rest =
    let
        normGoal =
            normalizeTerm env ctx goalTy
    in
    case normGoal of
        App (App (Global "Or") p) q ->
            if isLeft then
                runInCtx env ctx p rest
                    |> Result.map (\pProof -> App (App (App (Global "OrLeft") p) q) pProof)

            else
                runInCtx env ctx q rest
                    |> Result.map (\qProof -> App (App (App (Global "OrRight") p) q) qProof)

        _ ->
            Err
                ((if isLeft then
                    "left"

                  else
                    "right"
                 )
                    ++ ": goal is not an 'Or' disjunction"
                )


{-| `destruct hypName as v1 v2 ...`:
Destructs a single-constructor inductive hypothesis (`And`, `Pair`, or any
interned record) directly into the local context using `T.rec`.
-}
runDestruct : K.VerifiedEnv -> ElabCtx -> Term -> String -> List String -> List Tactic -> Result String Term
runDestruct env ctx goalTy hypName binders rest =
    case findInCtx hypName ctx of
        Nothing ->
            Err ("destruct: hypothesis '" ++ hypName ++ "' not found")

        Just ( hypIdx, hypTy ) ->
            let
                normHypTy =
                    normalizeTerm env ctx hypTy

                ( head, paramTerms ) =
                    unrollCoreApp normHypTy
            in
            case head of
                Global indName ->
                    case K.lookupInd indName env of
                        Just indDecl ->
                            case indDecl.ctors of
                                [ ctor ] ->
                                    let
                                        numFields =
                                            List.length ctor.args

                                        fieldNames =
                                            List.indexedMap
                                                (\i _ -> listGet i binders |> Maybe.withDefault ("_d" ++ String.fromInt i))
                                                ctor.args

                                        fieldTys =
                                            List.indexedMap
                                                (\fIdx ( q, _, rawArgTy ) ->
                                                    ( q, substIndParams fIdx (List.map (Elab.shiftCore 0 fIdx) paramTerms) rawArgTy )
                                                )
                                                ctor.args

                                        nextCtx =
                                            List.foldl
                                                (\( fName, ( q, fTy ) ) c -> Elab.extendElabCtx fName q fTy c)
                                                ctx
                                                (List.map2 Tuple.pair fieldNames fieldTys)

                                        shiftedGoal =
                                            Elab.shiftCore 0 numFields goalTy
                                    in
                                    runInCtx env nextCtx shiftedGoal rest
                                        |> Result.map
                                            (\body ->
                                                let
                                                    minor =
                                                        List.foldr
                                                            (\( n, ( q, t ) ) acc -> Lam q n t acc)
                                                            body
                                                            (List.map2 Tuple.pair fieldNames fieldTys)

                                                    motive =
                                                        Lam QMany ("_" ++ hypName) normHypTy (Elab.shiftCore 0 1 goalTy)
                                                in
                                                Rec
                                                    { indName = indName
                                                    , motiveLevel = LProp
                                                    , params = paramTerms
                                                    , motive = motive
                                                    , minors = [ minor ]
                                                    , indices = []
                                                    , major = Var hypIdx
                                                    }
                                            )

                                _ ->
                                    Err ("destruct: '" ++ indName ++ "' has multiple constructors; use 'cases " ++ hypName ++ "' instead")

                        Nothing ->
                            Err ("destruct: '" ++ indName ++ "' is not a known inductive type")

                _ ->
                    Err ("destruct: '" ++ hypName ++ "' does not have an inductive type")


{-| `contradiction`: closes any goal from:
  1. `h : Empty` in context
  2. `hNot : Not P` (i.e. `P -> Empty`) and `hP : P` in context
  3. `hEq : Eq T (C1 ...) (C2 ...)` with distinct constructors
  4. `hLe : LeNat (Succ n) Zero` in context (via `notSuccLeZero`)
-}
runContradiction : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
runContradiction env ctx goalTy =
    let
        indexedCtx =
            List.indexedMap (\i ( n, _, ty ) -> ( i, n, normalizeTerm env ctx (Elab.shiftCore 0 (i + 1) ty) )) ctx

        mkExFalso emptyProof =
            Rec
                { indName = "Empty"
                , motiveLevel = LProp
                , params = []
                , motive = Lam QZero "_" (Global "Empty") (Elab.shiftCore 0 1 goalTy)
                , minors = []
                , indices = []
                , major = emptyProof
                }

        -- 1. Direct Empty hypothesis
        directEmpty =
            indexedCtx
                |> List.filterMap
                    (\( idx, _, ty ) ->
                        if ty == Global "Empty" then
                            Just (mkExFalso (Var idx))

                        else
                            Nothing
                    )
                |> List.head

        -- 2. `hNot : P -> Empty` and `hP : P`
        negationPair =
            indexedCtx
                |> List.filterMap
                    (\( notIdx, _, ty ) ->
                        case ty of
                            Pi _ _ pTy (Global "Empty") ->
                                indexedCtx
                                    |> List.filterMap
                                        (\( pIdx, _, candTy ) ->
                                            if candTy == pTy then
                                                Just (mkExFalso (App (Var notIdx) (Var pIdx)))

                                            else
                                                Nothing
                                        )
                                    |> List.head

                            _ ->
                                Nothing
                    )
                |> List.head

        -- 3. `LeNat (Succ n) Zero`
        leContradiction =
            indexedCtx
                |> List.filterMap
                    (\( idx, _, ty ) ->
                        case ty of
                            App (App (Global "LeNat") (App (Global "Succ") n)) (Global "Zero") ->
                                Just (mkExFalso (App (App (Global "notSuccLeZero") n) (Var idx)))

                            _ ->
                                Nothing
                    )
                |> List.head

        -- 4. Distinct constructor equality
        eqContradiction =
            indexedCtx
                |> List.filterMap
                    (\( _, hName, ty ) ->
                        case extractEq ty of
                            Just _ ->
                                case runDiscriminate env ctx goalTy hName of
                                    Ok p ->
                                        Just p

                                    Err _ ->
                                        Nothing

                            Nothing ->
                                Nothing
                    )
                |> List.head
    in
    case directEmpty of
        Just p ->
            Ok p

        Nothing ->
            case negationPair of
                Just p ->
                    Ok p

                Nothing ->
                    case leContradiction of
                        Just p ->
                            Ok p

                        Nothing ->
                            case eqContradiction of
                                Just p ->
                                    Ok p

                                Nothing ->
                                    Err "contradiction: no contradictory hypothesis found in context"


{-| Certified `omega` solver for `Nat` inequalities (`LeNat`, `LtNat`),
`Not (LeNat (Succ n) Zero)`, and normalized `Nat` equalities. Every emitted
term is pure `Kernel.Term` checked by `K.checkTheorem` (0 axioms).
-}
runOmega : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
runOmega env ctx goalTy =
    case runContradiction env ctx goalTy of
        Ok contraProof ->
            Ok contraProof

        Err _ ->
            let
                normGoal =
                    normalizeTerm env ctx goalTy
            in
            case normGoal of
                App (App (Global "LeNat") a) b ->
                    solveLeNat 6 env ctx a b

                App (App (Global "LtNat") a) b ->
                    solveLeNat 6 env ctx (App (Global "Succ") a) b

                Pi _ _ (App (App (Global "LeNat") (App (Global "Succ") n)) (Global "Zero")) (Global "Empty") ->
                    Ok (App (Global "notSuccLeZero") n)

                _ ->
                    case extractEq normGoal of
                        Just ( eqTy, lhs, rhs ) ->
                            if lhs == rhs then
                                Ok (App (App (Global "Refl") eqTy) lhs)

                            else
                                Err "omega: could not prove Nat equality"

                        Nothing ->
                            Err "omega: goal is not a supported Nat inequality or equality"


solveLeNat : Int -> K.VerifiedEnv -> ElabCtx -> Term -> Term -> Result String Term
solveLeNat depth env ctx a b =
    if depth <= 0 then
        Err "omega: search depth exceeded"

    else if a == b then
        Ok (App (Global "LeRefl") a)

    else if a == Global "Zero" then
        Ok (App (Global "leNatZero") b)

    else
        let
            leHyps =
                List.indexedMap (\i ( _, _, ty ) -> ( i, normalizeTerm env ctx (Elab.shiftCore 0 (i + 1) ty) )) ctx
                    |> List.filterMap
                        (\( i, ty ) ->
                            case ty of
                                App (App (Global "LeNat") x) y ->
                                    Just ( i, x, y )

                                _ ->
                                    Nothing
                        )

            directHyp =
                leHyps
                    |> List.filterMap
                        (\( i, x, y ) ->
                            if x == a && y == b then
                                Just (Var i)

                            else
                                Nothing
                        )
                    |> List.head
        in
        case directHyp of
            Just p ->
                Ok p

            Nothing ->
                -- Try `LeSucc`: if `b == Succ b'`, prove `a <= b'`
                let
                    trySuccRight =
                        case b of
                            App (Global "Succ") bPrime ->
                                solveLeNat (depth - 1) env ctx a bPrime
                                    |> Result.map (\sub -> App (App (App (Global "LeSucc") a) bPrime) sub)

                            _ ->
                                Err "not succ right"
                in
                case trySuccRight of
                    Ok p ->
                        Ok p

                    Err _ ->
                        -- Try `leSuccSucc`: if `a == Succ a'` and `b == Succ b'`, prove `a' <= b'`
                        let
                            tryBothSucc =
                                case ( a, b ) of
                                    ( App (Global "Succ") aPrime, App (Global "Succ") bPrime ) ->
                                        solveLeNat (depth - 1) env ctx aPrime bPrime
                                            |> Result.map (\sub -> buildLeSuccSucc aPrime bPrime sub)

                                    _ ->
                                        Err "not both succ"
                        in
                        case tryBothSucc of
                            Ok p ->
                                Ok p

                            Err _ ->
                                -- Try transitivity via a context hypothesis `h : LeNat a mid`
                                let
                                    tryTrans hyps =
                                        case hyps of
                                            [] ->
                                                Err "omega: could not prove LeNat goal"

                                            ( hIdx, x, mid ) :: rest ->
                                                if x == a && mid /= a then
                                                    case solveLeNat (depth - 1) env ctx mid b of
                                                        Ok sub ->
                                                            Ok (buildLeTrans a mid b (Var hIdx) sub)

                                                        Err _ ->
                                                            tryTrans rest

                                                else
                                                    tryTrans rest
                                in
                                tryTrans leHyps


{-| Pure `LeNat.rec` proof of `LeNat a b -> LeNat (Succ a) (Succ b)`. -}
buildLeSuccSucc : Term -> Term -> Term -> Term
buildLeSuccSucc a b h =
    let
        a1 =
            Elab.shiftCore 0 1 a

        a2 =
            Elab.shiftCore 0 2 a

        motive =
            Lam QMany "_m" (Global "Nat")
                (Lam QMany "_h" (App (App (Global "LeNat") a1) (Var 0))
                    (App (App (Global "LeNat") (App (Global "Succ") a2)) (App (Global "Succ") (Var 1)))
                )

        minorRefl =
            App (Global "LeRefl") (App (Global "Succ") a)

        -- Minor for LeSucc: \(m : Nat) (_ : LeNat a m) (ih : LeNat (Succ a) (Succ m)) -> LeSucc (Succ a) (Succ m) ih
        minorSucc =
            Lam QMany "_m" (Global "Nat")
                (Lam QMany "_hm" (App (App (Global "LeNat") a1) (Var 0))
                    (Lam QMany "_ih" (App (App (Global "LeNat") (App (Global "Succ") a2)) (App (Global "Succ") (Var 1)))
                        (App (App (App (Global "LeSucc") (App (Global "Succ") (Elab.shiftCore 0 3 a))) (App (Global "Succ") (Var 2))) (Var 0))
                    )
                )
    in
    Rec
        { indName = "LeNat"
        , motiveLevel = LProp
        , params = [ a ]
        , motive = motive
        , minors = [ minorRefl, minorSucc ]
        , indices = [ b ]
        , major = h
        }


{-| Pure `LeNat.rec` proof of `LeNat a b -> LeNat b c -> LeNat a c`. -}
buildLeTrans : Term -> Term -> Term -> Term -> Term -> Term
buildLeTrans a b c hab hbc =
    let
        b1 =
            Elab.shiftCore 0 1 b

        a2 =
            Elab.shiftCore 0 2 a

        motive =
            Lam QMany "_k" (Global "Nat")
                (Lam QMany "_h" (App (App (Global "LeNat") b1) (Var 0))
                    (App (App (Global "LeNat") a2) (Var 1))
                )

        minorRefl =
            hab

        -- Minor for LeSucc: \(k : Nat) (_ : LeNat b k) (ih : LeNat a k) -> LeSucc a k ih
        minorSucc =
            Lam QMany "_k" (Global "Nat")
                (Lam QMany "_hk" (App (App (Global "LeNat") b1) (Var 0))
                    (Lam QMany "_ih" (App (App (Global "LeNat") a2) (Var 1))
                        (App (App (App (Global "LeSucc") (Elab.shiftCore 0 3 a)) (Var 2)) (Var 0))
                    )
                )
    in
    Rec
        { indName = "LeNat"
        , motiveLevel = LProp
        , params = [ b ]
        , motive = motive
        , minors = [ minorRefl, minorSucc ]
        , indices = [ c ]
        , major = hbc
        }


runRewrite : K.VerifiedEnv -> ElabCtx -> Term -> Bool -> S.STerm -> List Tactic -> Result String Term
runRewrite env ctx goalTy reversed sTerm rest =
    Elab.elabTerm env ctx sTerm
        |> Result.andThen
            (\rawEqProof ->
                Elab.inferCoreInElabCtx env ctx rawEqProof
                    |> Result.andThen
                        (\rawEqTy ->
                            let
                                normEqTy =
                                    normalizeTerm env ctx rawEqTy
                            in
                            case extractEq normEqTy of
                                Nothing ->
                                    Err "rewrite: term does not have an Eq type"

                                Just ( eqA, eqLhs, eqRhs ) ->
                                    let
                                        ( targetTerm, replacementTerm, usedProof ) =
                                            if reversed then
                                                ( eqRhs, eqLhs, rawEqProof )

                                            else
                                                ( eqLhs, eqRhs, buildSymProof eqA eqLhs eqRhs rawEqProof )

                                        normGoal =
                                            normalizeTerm env ctx goalTy

                                        normTarget =
                                            normalizeTerm env ctx targetTerm

                                        normRepl =
                                            normalizeTerm env ctx replacementTerm

                                        motiveBodyAt0 =
                                            abstractTerm (Elab.shiftCore 0 1 normTarget) 0 (Elab.shiftCore 0 1 normGoal)

                                        motiveBodyClean =
                                            abstractTerm (Elab.shiftCore 0 2 normTarget) 1 (Elab.shiftCore 0 2 normGoal)

                                        newGoal =
                                            Elab.substCore0 normRepl motiveBodyAt0

                                        motive =
                                            Lam QZero "_y" eqA
                                                (Lam QZero "_h"
                                                    (App (App (App (Global "Eq") (Elab.shiftCore 0 1 eqA)) (Elab.shiftCore 0 1 replacementTerm)) (Var 0))
                                                    motiveBodyClean
                                                )
                                    in
                                    runInCtx env ctx newGoal rest
                                        |> Result.map
                                            (\subProof ->
                                                Rec
                                                    { indName = "Eq"
                                                    , motiveLevel = LProp
                                                    , params = [ eqA, replacementTerm ]
                                                    , motive = motive
                                                    , minors = [ subProof ]
                                                    , indices = [ targetTerm ]
                                                    , major = usedProof
                                                    }
                                            )
                        )
            )


runInduction : K.VerifiedEnv -> ElabCtx -> Term -> String -> Bool -> List CaseArm -> Result String Term
runInduction env ctx goalTy varName withIH arms =
    case findInCtx varName ctx of
        Nothing ->
            Err ("induction/cases: variable '" ++ varName ++ "' not found in context")

        Just ( varIdx, rawVarTy ) ->
            let
                varTy =
                    normalizeTerm env ctx rawVarTy

                ( head, allTypeArgs ) =
                    unrollCoreApp varTy
            in
            case head of
                Global indName ->
                    case K.lookupInd indName env of
                        Nothing ->
                            Err ("induction/cases: '" ++ indName ++ "' is not a known inductive type")

                        Just indDecl ->
                            let
                                validCtorNames =
                                    List.map .name indDecl.ctors

                                armNames =
                                    List.map .ctorName arms

                                nonWildNames =
                                    List.filter (\n -> n /= "_") armNames

                                wildCount =
                                    List.length (List.filter (\n -> n == "_") armNames)

                                unknownArms =
                                    List.filter (\n -> not (List.member n validCtorNames)) nonWildNames
                            in
                            if wildCount > 1 then
                                Err "induction/cases: at most one wildcard 'case _ -> ...' arm is allowed"

                            else if hasDupStrings nonWildNames then
                                Err "induction/cases: duplicate constructor case arm"

                            else if not (List.isEmpty unknownArms) then
                                Err ("induction/cases: unknown constructor '" ++ (List.head unknownArms |> Maybe.withDefault "") ++ "' for type '" ++ indName ++ "'")

                            else
                                let
                                    numParams =
                                        List.length indDecl.params

                                    paramTerms =
                                        List.take numParams allTypeArgs

                                    indexTerms =
                                        List.drop numParams allTypeArgs

                                    shiftedGoal =
                                        Elab.shiftCore 0 1 goalTy

                                    motiveBody =
                                        abstractTerm (Var (varIdx + 1)) 0 shiftedGoal

                                    motive =
                                        Lam QMany ("_" ++ varName) varTy motiveBody

                                    wildArm =
                                        findArm "_" arms

                                    buildArm ctor =
                                        case findArm ctor.name arms of
                                            Just arm ->
                                                buildInductionMinor env ctx indDecl paramTerms motiveBody ctor arm withIH

                                            Nothing ->
                                                case wildArm of
                                                    Just wArm ->
                                                        buildInductionMinor env ctx indDecl paramTerms motiveBody ctor { wArm | ctorName = ctor.name, binders = [] } withIH

                                                    Nothing ->
                                                        Err ("induction/cases: missing 'case " ++ ctor.name ++ " -> ...' arm")
                                in
                                traverseResult buildArm indDecl.ctors
                                    |> Result.map
                                        (\minors ->
                                            Rec
                                                { indName = indName
                                                , motiveLevel = LProp
                                                , params = paramTerms
                                                , motive = motive
                                                , minors = minors
                                                , indices = indexTerms
                                                , major = Var varIdx
                                                }
                                        )

                _ ->
                    Err ("induction/cases: '" ++ varName ++ "' does not have an inductive type")


{-| Bounded finite-domain decision procedure (`decide`):
Automatically introduces leading finite-domain binders (Bool, finite enums,
closed records/tuples of finite types), case-splits exhaustively within a
strict leaf budget (`budget <= 256`), and closes every leaf with kernel-checked
`refl`, `contradiction`, or `Triv`.
-}
runDecide : Int -> K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
runDecide budget env ctx goalTy =
    if budget <= 0 then
        Err "decide: finite search budget exceeded (max 256 cases)"

    else
        let
            normGoal =
                normalizeTerm env ctx goalTy
        in
        case runRefl env ctx normGoal of
            Ok pf ->
                Ok pf

            Err _ ->
                case runContradiction env ctx normGoal of
                    Ok pf ->
                        Ok pf

                    Err _ ->
                        case normGoal of
                            Pi q name dom cod ->
                                let
                                    freshName =
                                        if name == "_" then
                                            "_d" ++ String.fromInt (List.length ctx)

                                        else
                                            name

                                    nextCtx =
                                        Elab.extendElabCtx freshName q dom ctx
                                in
                                runDecide budget env nextCtx cod
                                    |> Result.map (\body -> Lam q freshName dom body)

                            _ ->
                                -- Find a finite non-recursive variable in `ctx` that occurs in `normGoal` to case-split on!
                                case findSplittableFiniteVar env ctx normGoal of
                                    Nothing ->
                                        Err "decide: no finite splittable variable left and goal is not reflexively true"

                                    Just cand ->
                                        let
                                            numCtors =
                                                max 1 (List.length cand.indDecl.ctors)

                                            subBudget =
                                                budget // numCtors
                                        in
                                        if subBudget <= 0 then
                                            Err "decide: finite search budget exceeded (max 256 cases)"

                                        else
                                            let
                                                shiftedGoal =
                                                    Elab.shiftCore 0 1 normGoal

                                                motiveBody =
                                                    abstractTerm (Var (cand.varIdx + 1)) 0 shiftedGoal

                                                motive =
                                                    Lam QMany ("_" ++ cand.varName) cand.varTy motiveBody

                                                buildFiniteMinor ctor =
                                                    buildInductionMinor env ctx cand.indDecl cand.paramTerms motiveBody ctor { ctorName = ctor.name, binders = [], tactics = [ TDecide ] } False
                                            in
                                            traverseResult buildFiniteMinor cand.indDecl.ctors
                                                |> Result.map
                                                    (\minors ->
                                                        Rec
                                                            { indName = cand.indDecl.name
                                                            , motiveLevel = LProp
                                                            , params = cand.paramTerms
                                                            , motive = motive
                                                            , minors = minors
                                                            , indices = []
                                                            , major = Var cand.varIdx
                                                            }
                                                    )


type alias FiniteSplitCandidate =
    { varIdx : Int
    , varName : String
    , indDecl : K.IndDecl
    , paramTerms : List Term
    , varTy : Term
    }


findSplittableFiniteVar : K.VerifiedEnv -> ElabCtx -> Term -> Maybe FiniteSplitCandidate
findSplittableFiniteVar env ctx goalTerm =
    let
        go rem i =
            case rem of
                [] ->
                    Nothing

                ( name, _, rawTy ) :: rest ->
                    if not (occursVarCore i goalTerm) then
                        go rest (i + 1)

                    else
                        let
                            ty =
                                normalizeTerm env ctx (Elab.shiftCore 0 (i + 1) rawTy)

                            ( head, paramTerms ) =
                                unrollCoreApp ty
                        in
                        case head of
                            Global indName ->
                                case K.lookupInd indName env of
                                    Just indDecl ->
                                        let
                                            isNonRec =
                                                not (List.any (\c -> List.any (\( _, _, rt ) -> isDirectRecApp indName rt) c.args) indDecl.ctors)

                                            hasNoIndices =
                                                List.isEmpty indDecl.indices
                                        in
                                        if isNonRec && hasNoIndices && not (List.isEmpty indDecl.ctors) then
                                            Just { varIdx = i, varName = name, indDecl = indDecl, paramTerms = paramTerms, varTy = ty }

                                        else
                                            go rest (i + 1)

                                    Nothing ->
                                        go rest (i + 1)

                            _ ->
                                go rest (i + 1)
    in
    go ctx 0


occursVarCore : Int -> Term -> Bool
occursVarCore target term =
    case term of
        Var i ->
            i == target

        Global _ ->
            False

        Sort _ ->
            False

        Pi _ _ dom cod ->
            occursVarCore target dom || occursVarCore (target + 1) cod

        Lam _ _ ty body ->
            occursVarCore target ty || occursVarCore (target + 1) body

        App f a ->
            occursVarCore target f || occursVarCore target a

        Let _ ty val body ->
            occursVarCore target ty || occursVarCore target val || occursVarCore (target + 1) body

        Rec r ->
            List.any (occursVarCore target) r.params
                || occursVarCore target r.motive
                || List.any (occursVarCore target) r.minors
                || List.any (occursVarCore target) r.indices
                || occursVarCore target r.major

        QuotType a r ->
            occursVarCore target a || occursVarCore target r

        QuotMk a r x ->
            occursVarCore target a || occursVarCore target r || occursVarCore target x

        QuotLift a r b f h q ->
            occursVarCore target a
                || occursVarCore target r
                || occursVarCore target b
                || occursVarCore target f
                || occursVarCore target h
                || occursVarCore target q

        QuotSound a r x y rxy ->
            occursVarCore target a
                || occursVarCore target r
                || occursVarCore target x
                || occursVarCore target y
                || occursVarCore target rxy


hasDupStrings : List String -> Bool
hasDupStrings xs =
    let
        go rem seen =
            case rem of
                [] ->
                    False

                s :: rest ->
                    if List.member s seen then
                        True

                    else
                        go rest (s :: seen)
    in
    go xs []


buildInductionMinor :
    K.VerifiedEnv
    -> ElabCtx
    -> K.IndDecl
    -> List Term
    -> Term
    -> K.CtorDecl
    -> CaseArm
    -> Bool
    -> Result String Term
buildInductionMinor env ctx indDecl paramTerms motiveBody ctor arm withIH =
    let
        numFields =
            List.length ctor.args

        fieldNames =
            List.indexedMap
                (\i _ -> listGet i arm.binders |> Maybe.withDefault ("_f" ++ String.fromInt i))
                ctor.args

        fieldTys =
            List.indexedMap
                (\fIdx ( q, _, rawArgTy ) ->
                    ( q, substIndParams fIdx (List.map (Elab.shiftCore 0 fIdx) paramTerms) rawArgTy )
                )
                ctor.args

        -- Preserve recursive field's quantity `q` on the corresponding IH binder!
        recFieldEntries =
            List.indexedMap
                (\fIdx ( q, _, rawArgTy ) ->
                    if isDirectRecApp indDecl.name rawArgTy then
                        Just ( fIdx, q )

                    else
                        Nothing
                )
                ctor.args
                |> List.filterMap identity

        numIHs =
            List.length recFieldEntries

        ihNames =
            List.indexedMap
                (\k _ ->
                    if withIH then
                        listGet (numFields + k) arm.binders |> Maybe.withDefault ("_ih" ++ String.fromInt k)

                    else
                        "_unused_ih" ++ String.fromInt k
                )
                recFieldEntries

        ctxAfterFields =
            List.foldl
                (\( fName, ( q, fTy ) ) c -> Elab.extendElabCtx fName q fTy c)
                ctx
                (List.map2 Tuple.pair fieldNames fieldTys)

        ihBinders =
            List.indexedMap
                (\ihIdx ( ( fieldIdx, fieldQty ), ihName ) ->
                    let
                        fieldVar =
                            Var (ihIdx + (numFields - 1 - fieldIdx))

                        shiftedMotive =
                            Elab.shiftCore 1 (numFields + ihIdx) motiveBody

                        ihTy =
                            Elab.substCore0 fieldVar shiftedMotive
                    in
                    ( fieldQty, ihName, ihTy )
                )
                (List.map2 Tuple.pair recFieldEntries ihNames)

        ctxAfterIHs =
            List.foldl
                (\( q, ihName, ihTy ) c -> Elab.extendElabCtx ihName q ihTy c)
                ctxAfterFields
                ihBinders

        totalAdded =
            numFields + numIHs

        ctorAppHere =
            let
                pHere =
                    List.map (Elab.shiftCore 0 totalAdded) paramTerms

                fVars =
                    List.range 0 (numFields - 1)
                        |> List.map (\j -> Var (numIHs + (numFields - 1 - j)))
            in
            List.foldl (\a f -> App f a) (Global ctor.name) (pHere ++ fVars)

        armGoal =
            Elab.substCore0 ctorAppHere (Elab.shiftCore 1 totalAdded motiveBody)
    in
    runInCtx env ctxAfterIHs armGoal arm.tactics
        |> Result.map
            (\armBody ->
                let
                    fieldLams =
                        List.map2 (\n ( q, t ) -> ( q, n, t )) fieldNames fieldTys
                in
                List.foldr (\( q, n, t ) acc -> Lam q n t acc)
                    (List.foldr (\( q, n, t ) acc -> Lam q n t acc) armBody ihBinders)
                    fieldLams
            )


runDiscriminate : K.VerifiedEnv -> ElabCtx -> Term -> String -> Result String Term
runDiscriminate env ctx goalTy hypName =
    case findInCtx hypName ctx of
        Nothing ->
            Err ("discriminate: hypothesis '" ++ hypName ++ "' not found")

        Just ( hypIdx, hypTy ) ->
            case extractEq (normalizeTerm env ctx hypTy) of
                Nothing ->
                    Err ("discriminate: '" ++ hypName ++ "' is not an Eq hypothesis")

                Just ( eqTy, lhs, rhs ) ->
                    let
                        ( lhsHead, _ ) =
                            unrollCoreApp lhs

                        ( rhsHead, _ ) =
                            unrollCoreApp rhs

                        ( tyHead, paramTerms ) =
                            unrollCoreApp eqTy
                    in
                    case ( lhsHead, rhsHead, tyHead ) of
                        ( Global c1, Global c2, Global indName ) ->
                            if c1 == c2 then
                                Err ("discriminate: both sides have the same constructor '" ++ c1 ++ "'")

                            else
                                case K.lookupInd indName env of
                                    Nothing ->
                                        Err ("discriminate: unknown inductive '" ++ indName ++ "'")

                                    Just indDecl ->
                                        let
                                            buildDiscrMinor ctor =
                                                let
                                                    body =
                                                        if ctor.name == c1 then
                                                            Global "TrueProp"

                                                        else
                                                            Global "Empty"

                                                    fBinders =
                                                        List.indexedMap
                                                            (\fIdx ( q, _, rawTy ) ->
                                                                ( q, "_d" ++ String.fromInt fIdx, substIndParams fIdx (List.map (Elab.shiftCore 0 (fIdx + 2)) paramTerms) rawTy )
                                                            )
                                                            ctor.args

                                                    recQtys =
                                                        List.filterMap
                                                            (\( q, _, rt ) ->
                                                                if isDirectRecApp indName rt then
                                                                    Just q

                                                                else
                                                                    Nothing
                                                            )
                                                            ctor.args

                                                    ihBinders =
                                                        List.map (\q -> ( q, "_dih", Sort LProp )) recQtys
                                                in
                                                List.foldr (\( q, n, t ) acc -> Lam q n t acc)
                                                    (List.foldr (\( q, n, t ) acc -> Lam q n t acc) body ihBinders)
                                                    fBinders

                                            discrApp =
                                                Rec
                                                    { indName = indName
                                                    , motiveLevel = LType 0
                                                    , params = List.map (Elab.shiftCore 0 2) paramTerms
                                                    , motive = Lam QMany "_" (Elab.shiftCore 0 2 eqTy) (Sort LProp)
                                                    , minors = List.map buildDiscrMinor indDecl.ctors
                                                    , indices = []
                                                    , major = Var 1
                                                    }

                                            eqMotive =
                                                Lam QZero "_y" eqTy
                                                    (Lam QZero "_h"
                                                        (App (App (App (Global "Eq") (Elab.shiftCore 0 1 eqTy)) (Elab.shiftCore 0 1 lhs)) (Var 0))
                                                        discrApp
                                                    )

                                            emptyProof =
                                                Rec
                                                    { indName = "Eq"
                                                    , motiveLevel = LProp
                                                    , params = [ eqTy, lhs ]
                                                    , motive = eqMotive
                                                    , minors = [ Global "Triv" ]
                                                    , indices = [ rhs ]
                                                    , major = Var hypIdx
                                                    }
                                        in
                                        Ok
                                            (Rec
                                                { indName = "Empty"
                                                , motiveLevel = LProp
                                                , params = []
                                                , motive = Lam QZero "_" (Global "Empty") (Elab.shiftCore 0 1 goalTy)
                                                , minors = []
                                                , indices = []
                                                , major = emptyProof
                                                }
                                            )

                        _ ->
                            Err "discriminate: sides must be distinct constructor applications"


runInjection : K.VerifiedEnv -> ElabCtx -> Term -> String -> List String -> List Tactic -> Result String Term
runInjection env ctx goalTy hypName newNames rest =
    case findInCtx hypName ctx of
        Nothing ->
            Err ("injection: hypothesis '" ++ hypName ++ "' not found")

        Just ( hypIdx, hypTy ) ->
            case extractEq (normalizeTerm env ctx hypTy) of
                Nothing ->
                    Err ("injection: '" ++ hypName ++ "' is not an Eq hypothesis")

                Just ( eqTy, lhs, rhs ) ->
                    let
                        ( lhsHead, lhsAllArgs ) =
                            unrollCoreApp lhs

                        ( rhsHead, rhsAllArgs ) =
                            unrollCoreApp rhs

                        ( tyHead, paramTerms ) =
                            unrollCoreApp eqTy
                    in
                    case ( lhsHead, rhsHead, tyHead ) of
                        ( Global c1, Global c2, Global indName ) ->
                            if c1 /= c2 then
                                Err ("injection: constructors differ ('" ++ c1 ++ "' vs '" ++ c2 ++ "'); use discriminate")

                            else
                                case ( K.lookupInd indName env, K.lookupCtor c1 env ) of
                                    ( Just indDecl, Just _ ) ->
                                        let
                                            numParams =
                                                List.length indDecl.params

                                            uFields =
                                                List.drop numParams lhsAllArgs

                                            vFields =
                                                List.drop numParams rhsAllArgs

                                            buildFieldEq fieldIdx uVal vVal =
                                                Elab.inferCoreInElabCtx env ctx uVal
                                                    |> Result.map
                                                        (\fieldTy ->
                                                            let
                                                                projFn =
                                                                    buildProjectionFn indDecl paramTerms eqTy c1 fieldIdx fieldTy uVal

                                                                eqProof =
                                                                    buildCongProof eqTy fieldTy projFn lhs rhs (Var hypIdx)

                                                                eqFieldTy =
                                                                    App (App (App (Global "Eq") fieldTy) uVal) vVal
                                                            in
                                                            ( eqFieldTy, eqProof )
                                                        )
                                        in
                                        traverseResult (\( i, ( u, v ) ) -> buildFieldEq i u v)
                                            (List.indexedMap Tuple.pair (List.map2 Tuple.pair uFields vFields))
                                            |> Result.andThen
                                                (\fieldEqs ->
                                                    let
                                                        bindAll eqList idx curCtx curGoal =
                                                            case eqList of
                                                                [] ->
                                                                    runInCtx env curCtx curGoal rest

                                                                ( fEqTy, fEqProof ) :: moreEqs ->
                                                                    let
                                                                        hName =
                                                                            listGet idx newNames |> Maybe.withDefault ("_inj" ++ String.fromInt idx)

                                                                        shiftedProof =
                                                                            Elab.shiftCore 0 idx fEqProof

                                                                        shiftedTy =
                                                                            Elab.shiftCore 0 idx fEqTy
                                                                    in
                                                                    bindAll moreEqs (idx + 1) (Elab.extendElabCtx hName QMany shiftedTy curCtx) (Elab.shiftCore 0 1 curGoal)
                                                                        |> Result.map (\body -> Let hName shiftedTy shiftedProof body)
                                                    in
                                                    bindAll fieldEqs 0 ctx goalTy
                                                )

                                    _ ->
                                        Err ("injection: unknown inductive/constructor '" ++ c1 ++ "'")

                        _ ->
                            Err "injection: sides must be constructor applications"


buildProjectionFn : K.IndDecl -> List Term -> Term -> String -> Int -> Term -> Term -> Term
buildProjectionFn indDecl paramTerms eqTy targetCtor fieldIdx fieldTy defaultVal =
    let
        buildMinor ctor =
            let
                numF =
                    List.length ctor.args

                recQtys =
                    List.filterMap
                        (\( q, _, rt ) ->
                            if isDirectRecApp indDecl.name rt then
                                Just q

                            else
                                Nothing
                        )
                        ctor.args

                recCount =
                    List.length recQtys

                fBinders =
                    List.indexedMap
                        (\fIdx ( q, _, rawTy ) ->
                            ( q, "_p" ++ String.fromInt fIdx, substIndParams fIdx (List.map (Elab.shiftCore 0 (fIdx + 1)) paramTerms) rawTy )
                        )
                        ctor.args

                ihBinders =
                    List.indexedMap
                        (\k q -> ( q, "_pih" ++ String.fromInt k, Elab.shiftCore 0 (1 + numF + k) fieldTy ))
                        recQtys

                body =
                    if ctor.name == targetCtor then
                        Var (recCount + (numF - 1 - fieldIdx))

                    else
                        Elab.shiftCore 0 (1 + numF + recCount) defaultVal
            in
            List.foldr (\( q, n, t ) acc -> Lam q n t acc)
                (List.foldr (\( q, n, t ) acc -> Lam q n t acc) body ihBinders)
                fBinders
    in
    Lam QMany "_x" eqTy
        (Rec
            { indName = indDecl.name
            , motiveLevel = LType 0
            , params = List.map (Elab.shiftCore 0 1) paramTerms
            , motive = Lam QMany "_" (Elab.shiftCore 0 1 eqTy) (Elab.shiftCore 0 2 fieldTy)
            , minors = List.map buildMinor indDecl.ctors
            , indices = []
            , major = Var 0
            }
        )



-- ====== PURE CORE PROOF COMBINATORS (ZERO AXIOMS) ======


buildSymProof : Term -> Term -> Term -> Term -> Term
buildSymProof tyA x y eqProof =
    Rec
        { indName = "Eq"
        , motiveLevel = LProp
        , params = [ tyA, x ]
        , motive =
            Lam QZero "_y" tyA
                (Lam QZero "_h"
                    (App (App (App (Global "Eq") (Elab.shiftCore 0 1 tyA)) (Elab.shiftCore 0 1 x)) (Var 0))
                    (App (App (App (Global "Eq") (Elab.shiftCore 0 2 tyA)) (Var 1)) (Elab.shiftCore 0 2 x))
                )
        , minors = [ App (App (Global "Refl") tyA) x ]
        , indices = [ y ]
        , major = eqProof
        }


buildCongProof : Term -> Term -> Term -> Term -> Term -> Term -> Term
buildCongProof tyA tyB fn x y eqProof =
    let
        fx =
            App fn x
    in
    Rec
        { indName = "Eq"
        , motiveLevel = LProp
        , params = [ tyA, x ]
        , motive =
            Lam QZero "_y" tyA
                (Lam QZero "_h"
                    (App (App (App (Global "Eq") (Elab.shiftCore 0 1 tyA)) (Elab.shiftCore 0 1 x)) (Var 0))
                    (App (App (App (Global "Eq") (Elab.shiftCore 0 2 tyB)) (Elab.shiftCore 0 2 fx)) (App (Elab.shiftCore 0 2 fn) (Var 1)))
                )
        , minors = [ App (App (Global "Refl") tyB) fx ]
        , indices = [ y ]
        , major = eqProof
        }



-- ====== TERM NORMALIZATION & ABSTRACTION FOR REWRITE ======


normalizeTerm : K.VerifiedEnv -> ElabCtx -> Term -> Term
normalizeTerm env ctx term =
    let
        depth =
            List.length ctx

        envVals =
            List.range 0 (depth - 1)
                |> List.map (\lvl -> K.VNeutral (K.NVar lvl))
                |> List.reverse
    in
    case K.eval env envVals term of
        Ok val ->
            quoteNormalized 500 env depth val |> Maybe.withDefault term

        Err _ ->
            term


quoteNormalized : Int -> K.VerifiedEnv -> Int -> K.Value -> Maybe Term
quoteNormalized fuel env depth val =
    if fuel <= 0 then
        Nothing

    else
        let
            whnfVal =
                case K.whnf fuel env val of
                    Ok ( w, _ ) ->
                        w

                    Err _ ->
                        val
        in
        case whnfVal of
            K.VSort l ->
                Just (Sort l)

            K.VPi q n dom (K.Closure clEnv cod) ->
                case ( quoteNormalized (fuel - 1) env depth dom, K.eval env (K.VNeutral (K.NVar depth) :: clEnv) cod ) of
                    ( Just qDom, Ok codVal ) ->
                        quoteNormalized (fuel - 1) env (depth + 1) codVal
                            |> Maybe.map (\qCod -> Pi q n qDom qCod)

                    _ ->
                        Nothing

            K.VLam q n ty (K.Closure clEnv body) ->
                case ( quoteNormalized (fuel - 1) env depth ty, K.eval env (K.VNeutral (K.NVar depth) :: clEnv) body ) of
                    ( Just qTy, Ok bodyVal ) ->
                        quoteNormalized (fuel - 1) env (depth + 1) bodyVal
                            |> Maybe.map (\qBody -> Lam q n qTy qBody)

                    _ ->
                        Nothing

            K.VInd name args ->
                sequenceMaybes (List.map (quoteNormalized (fuel - 1) env depth) args)
                    |> Maybe.map (\qArgs -> List.foldl (\a f -> App f a) (Global name) qArgs)

            K.VCtor name args ->
                sequenceMaybes (List.map (quoteNormalized (fuel - 1) env depth) args)
                    |> Maybe.map (\qArgs -> List.foldl (\a f -> App f a) (Global name) qArgs)

            K.VQuotType a r ->
                Maybe.map2 QuotType
                    (quoteNormalized (fuel - 1) env depth a)
                    (quoteNormalized (fuel - 1) env depth r)

            K.VQuotMk a r x ->
                Maybe.map3 QuotMk
                    (quoteNormalized (fuel - 1) env depth a)
                    (quoteNormalized (fuel - 1) env depth r)
                    (quoteNormalized (fuel - 1) env depth x)

            K.VNeutral neu ->
                quoteNeutralNorm (fuel - 1) env depth neu


quoteNeutralNorm : Int -> K.VerifiedEnv -> Int -> K.Neutral -> Maybe Term
quoteNeutralNorm fuel env depth neu =
    case neu of
        K.NVar lvl ->
            Just (Var (depth - lvl - 1))

        K.NGlobal name ->
            Just (Global name)

        K.NApp fn arg ->
            Maybe.map2 App
                (quoteNeutralNorm fuel env depth fn)
                (quoteNormalized fuel env depth arg)

        K.NRec r ->
            Maybe.map5
                (\qParams qMotive qMinors qIndices qMajor ->
                    Rec
                        { indName = r.indName
                        , motiveLevel = r.motiveLevel
                        , params = qParams
                        , motive = qMotive
                        , minors = qMinors
                        , indices = qIndices
                        , major = qMajor
                        }
                )
                (sequenceMaybes (List.map (quoteNormalized fuel env depth) r.params))
                (quoteNormalized fuel env depth r.motive)
                (sequenceMaybes (List.map (quoteNormalized fuel env depth) r.minors))
                (sequenceMaybes (List.map (quoteNormalized fuel env depth) r.indices))
                (quoteNeutralNorm fuel env depth r.major)

        K.NQuotLift ql ->
            quoteNormalized fuel env depth ql.a
                |> Maybe.andThen
                    (\qa ->
                        quoteNormalized fuel env depth ql.r
                            |> Maybe.andThen
                                (\qr ->
                                    quoteNormalized fuel env depth ql.b
                                        |> Maybe.andThen
                                            (\qb ->
                                                quoteNormalized fuel env depth ql.f
                                                    |> Maybe.andThen
                                                        (\qf ->
                                                            quoteNormalized fuel env depth ql.h
                                                                |> Maybe.andThen
                                                                    (\qh ->
                                                                        quoteNeutralNorm fuel env depth ql.q
                                                                            |> Maybe.map (\qq -> QuotLift qa qr qb qf qh qq)
                                                                    )
                                                        )
                                            )
                                )
                    )

        K.NQuotSound qs ->
            quoteNormalized fuel env depth qs.a
                |> Maybe.andThen
                    (\qa ->
                        quoteNormalized fuel env depth qs.r
                            |> Maybe.andThen
                                (\qr ->
                                    quoteNormalized fuel env depth qs.x
                                        |> Maybe.andThen
                                            (\qx ->
                                                quoteNormalized fuel env depth qs.y
                                                    |> Maybe.andThen
                                                        (\qy ->
                                                            quoteNormalized fuel env depth qs.rxy
                                                                |> Maybe.map (\qrxy -> QuotSound qa qr qx qy qrxy)
                                                        )
                                            )
                                )
                    )


abstractTerm : Term -> Int -> Term -> Term
abstractTerm needle targetIdx haystack =
    if haystack == needle then
        Var targetIdx

    else
        case haystack of
            Var i ->
                Var i

            Global g ->
                Global g

            Sort l ->
                Sort l

            Pi q n dom cod ->
                Pi q n
                    (abstractTerm needle targetIdx dom)
                    (abstractTerm (Elab.shiftCore 0 1 needle) (targetIdx + 1) cod)

            Lam q n ty body ->
                Lam q n
                    (abstractTerm needle targetIdx ty)
                    (abstractTerm (Elab.shiftCore 0 1 needle) (targetIdx + 1) body)

            App f a ->
                App (abstractTerm needle targetIdx f) (abstractTerm needle targetIdx a)

            Let n ty val body ->
                Let n
                    (abstractTerm needle targetIdx ty)
                    (abstractTerm needle targetIdx val)
                    (abstractTerm (Elab.shiftCore 0 1 needle) (targetIdx + 1) body)

            Rec r ->
                Rec
                    { indName = r.indName
                    , motiveLevel = r.motiveLevel
                    , params = List.map (abstractTerm needle targetIdx) r.params
                    , motive = abstractTerm needle targetIdx r.motive
                    , minors = List.map (abstractTerm needle targetIdx) r.minors
                    , indices = List.map (abstractTerm needle targetIdx) r.indices
                    , major = abstractTerm needle targetIdx r.major
                    }

            QuotType a r ->
                QuotType (abstractTerm needle targetIdx a) (abstractTerm needle targetIdx r)

            QuotMk a r x ->
                QuotMk (abstractTerm needle targetIdx a) (abstractTerm needle targetIdx r) (abstractTerm needle targetIdx x)

            QuotLift a r b f h q ->
                QuotLift
                    (abstractTerm needle targetIdx a)
                    (abstractTerm needle targetIdx r)
                    (abstractTerm needle targetIdx b)
                    (abstractTerm needle targetIdx f)
                    (abstractTerm needle targetIdx h)
                    (abstractTerm needle targetIdx q)

            QuotSound a r x y rxy ->
                QuotSound
                    (abstractTerm needle targetIdx a)
                    (abstractTerm needle targetIdx r)
                    (abstractTerm needle targetIdx x)
                    (abstractTerm needle targetIdx y)
                    (abstractTerm needle targetIdx rxy)



-- ====== HELPERS ======


extractEq : Term -> Maybe ( Term, Term, Term )
extractEq term =
    case term of
        App (App (App (Global "Eq") ty) lhs) rhs ->
            Just ( ty, lhs, rhs )

        _ ->
            Nothing


unrollCoreApp : Term -> ( Term, List Term )
unrollCoreApp term =
    let
        go t acc =
            case t of
                App f a ->
                    go f (a :: acc)

                _ ->
                    ( t, acc )
    in
    go term []


findInCtx : String -> ElabCtx -> Maybe ( Int, Term )
findInCtx name ctx =
    let
        go rem i =
            case rem of
                [] ->
                    Nothing

                ( n, _, ty ) :: rest ->
                    if n == name then
                        Just ( i, Elab.shiftCore 0 (i + 1) ty )

                    else
                        go rest (i + 1)
    in
    go ctx 0


findArm : String -> List CaseArm -> Maybe CaseArm
findArm ctorName arms =
    case arms of
        [] ->
            Nothing

        arm :: rest ->
            if arm.ctorName == ctorName then
                Just arm

            else
                findArm ctorName rest


isDirectRecApp : String -> Term -> Bool
isDirectRecApp indName ty =
    case ty of
        App f _ ->
            isDirectRecApp indName f

        Global g ->
            g == indName

        _ ->
            False


substIndParams : Int -> List Term -> Term -> Term
substIndParams fieldDepth paramTerms term =
    let
        numParams =
            List.length paramTerms

        go depth t =
            case t of
                Var i ->
                    if i >= depth && i < depth + numParams then
                        let
                            pIdx =
                                (numParams - 1) - (i - depth)
                        in
                        listGet pIdx paramTerms
                            |> Maybe.map (Elab.shiftCore 0 (depth - fieldDepth))
                            |> Maybe.withDefault (Var i)

                    else
                        Var i

                Global g ->
                    Global g

                Sort l ->
                    Sort l

                Pi q n dom cod ->
                    Pi q n (go depth dom) (go (depth + 1) cod)

                Lam q n ty body ->
                    Lam q n (go depth ty) (go (depth + 1) body)

                App f a ->
                    App (go depth f) (go depth a)

                Let n ty val body ->
                    Let n (go depth ty) (go depth val) (go (depth + 1) body)

                Rec r ->
                    Rec
                        { indName = r.indName
                        , motiveLevel = r.motiveLevel
                        , params = List.map (go depth) r.params
                        , motive = go depth r.motive
                        , minors = List.map (go depth) r.minors
                        , indices = List.map (go depth) r.indices
                        , major = go depth r.major
                        }

                QuotType a r ->
                    QuotType (go depth a) (go depth r)

                QuotMk a r x ->
                    QuotMk (go depth a) (go depth r) (go depth x)

                QuotLift a r b f h q ->
                    QuotLift (go depth a) (go depth r) (go depth b) (go depth f) (go depth h) (go depth q)

                QuotSound a r x y rxy ->
                    QuotSound (go depth a) (go depth r) (go depth x) (go depth y) (go depth rxy)
    in
    go fieldDepth term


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


traverseResult : (a -> Result e b) -> List a -> Result e (List b)
traverseResult f xs =
    List.foldr (\x acc -> Result.map2 (::) (f x) acc) (Ok []) xs


sequenceMaybes : List (Maybe a) -> Maybe (List a)
sequenceMaybes xs =
    List.foldr (\m acc -> Maybe.map2 (::) m acc) (Just []) xs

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
  - `refl`
  - `simp`
  - `exact <term>`
  - `apply <term>`
  - `rewrite <term>` / `rewrite <- <term>`
  - `induction <var>` with `case <Ctor> <binders> -> ...`
  - `cases <var>` with `case <Ctor> <binders> -> ...`
  - `generalize <expr> as <var>`
  - `discriminate <hyp>` (zero axioms: `T.rec` + `Eq.rec` + `Empty.rec`)
  - `injection <hyp> as h1 ...` (zero axioms: `T.rec` + `Eq.rec`)
  - `cong <fn>`

-}

import FormElm.Elab as Elab exposing (ElabCtx)
import FormElm.Kernel as K exposing (Level(..), Quantity(..), Term(..))
import FormElm.Surface as S exposing (CaseArm, Tactic(..))


{-| Runs `tactics` against goal `goalTy` in `env` and returns an explicit
closed `Kernel.Term` proof (which must still be checked by `K.checkTheorem`).
-}
runTactics : K.VerifiedEnv -> Term -> List Tactic -> Result String Term
runTactics env goalTy tactics =
    runInCtx env Elab.emptyElabCtx goalTy tactics


runInCtx : K.VerifiedEnv -> ElabCtx -> Term -> List Tactic -> Result String Term
runInCtx env ctx goalTy tactics =
    case tactics of
        [] ->
            Err "Tactic script ended with unsolved goal"

        tac :: rest ->
            case tac of
                TIntro names ->
                    runIntro env ctx goalTy names rest

                TRefl ->
                    runRefl env ctx goalTy

                TSimp ->
                    let
                        normGoal =
                            normalizeTerm env ctx goalTy
                    in
                    case rest of
                        [] ->
                            runRefl env ctx normGoal

                        _ ->
                            runInCtx env ctx normGoal rest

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
        Just ( eqTy, lhs, _ ) ->
            Ok (App (App (Global "Refl") eqTy) lhs)

        Nothing ->
            Err "refl: goal is not an Eq proposition"


{-| `rewrite eqTerm` (or `rewrite <- eqTerm`):
Given `eqTerm : Eq A lhs rhs`, normalizes the goal, abstracts occurrences of
`lhs` (or `rhs` when `reversed`) into an `Eq.rec` motive, solves the rewritten
goal with `rest`, and emits a pure `Eq.rec` proof term!
-}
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
                                        -- If not reversed, we want to replace `eqLhs` with `eqRhs` in `goalTy`.
                                        -- Using `Eq.rec A eqRhs motive subProof eqLhs (sym eqProof)` gives `motive eqLhs`,
                                        -- which IS `goalTy`!
                                        -- If reversed (`<-`), we want to replace `eqRhs` with `eqLhs` in `goalTy`.
                                        -- Using `Eq.rec A eqLhs motive subProof eqRhs eqProof` gives `motive eqRhs`,
                                        -- which IS `goalTy`!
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

                                        -- Abstract `normTarget` out of `normGoal` (shift by +1 first so Var 0 is fresh!)
                                        motiveBodyAt0 =
                                            abstractTerm (Elab.shiftCore 0 1 normTarget) 0 (Elab.shiftCore 0 1 normGoal)

                                        motiveBodyClean =
                                            abstractTerm (Elab.shiftCore 0 2 normTarget) 1 (Elab.shiftCore 0 2 normGoal)

                                        -- The rewritten subgoal is `motiveBodyAt0[0 := normRepl]`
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


{-| `induction varName` (or `cases varName` when `withIH == False`):
Builds `T.rec` over `varName`'s inductive type, runs each `case Ctor binders -> tactics`
arm in order of `ind.ctors`, and returns the closed `Rec` proof term!
-}
runInduction : K.VerifiedEnv -> ElabCtx -> Term -> String -> Bool -> List CaseArm -> Result String Term
runInduction env ctx goalTy varName withIH arms =
    case findInCtx varName ctx of
        Nothing ->
            Err ("induction/cases: variable '" ++ varName ++ "' not found in context")

        Just ( varIdx, varTy ) ->
            let
                ( head, paramTerms ) =
                    unrollCoreApp varTy
            in
            case head of
                Global indName ->
                    case K.lookupInd indName env of
                        Nothing ->
                            Err ("induction/cases: '" ++ indName ++ "' is not a known inductive type")

                        Just indDecl ->
                            let
                                -- Abstract `Var varIdx` out of `goalTy` to form `motive = \(x : varTy) -> goal[Var varIdx := x]`
                                shiftedGoal =
                                    Elab.shiftCore 0 1 goalTy

                                motiveBody =
                                    abstractTerm (Var (varIdx + 1)) 0 shiftedGoal

                                motive =
                                    Lam QMany ("_" ++ varName) varTy motiveBody

                                buildArm ctor =
                                    case findArm ctor.name arms of
                                        Nothing ->
                                            Err ("induction/cases: missing 'case " ++ ctor.name ++ " -> ...' arm")

                                        Just arm ->
                                            buildInductionMinor env ctx indDecl paramTerms motiveBody ctor arm withIH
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
                                            , indices = []
                                            , major = Var varIdx
                                            }
                                    )

                _ ->
                    Err ("induction/cases: '" ++ varName ++ "' does not have an inductive type")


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

        -- Field binder names from `arm.binders` (with defaults if fewer given)
        fieldNames =
            List.indexedMap
                (\i _ -> listGet i arm.binders |> Maybe.withDefault ("_f" ++ String.fromInt i))
                ctor.args

        -- Instantiate each field's Core type with `paramTerms`
        fieldTys =
            List.indexedMap
                (\fIdx ( q, _, rawArgTy ) ->
                    ( q, substIndParams fIdx (List.map (Elab.shiftCore 0 fIdx) paramTerms) rawArgTy )
                )
                ctor.args

        -- Recursive fields produce IH binders
        recFieldIndices =
            List.indexedMap
                (\fIdx ( _, _, rawArgTy ) ->
                    if isDirectRecApp indDecl.name rawArgTy then
                        Just fIdx

                    else
                        Nothing
                )
                ctor.args
                |> List.filterMap identity

        numIHs =
            List.length recFieldIndices

        ihNames =
            List.indexedMap
                (\k _ ->
                    if withIH then
                        listGet (numFields + k) arm.binders |> Maybe.withDefault ("_ih" ++ String.fromInt k)

                    else
                        "_unused_ih" ++ String.fromInt k
                )
                recFieldIndices

        -- Extend ElabCtx with fields
        ctxAfterFields =
            List.foldl
                (\( fName, ( q, fTy ) ) c -> Elab.extendElabCtx fName q fTy c)
                ctx
                (List.map2 Tuple.pair fieldNames fieldTys)

        -- Compute each IH type: `motiveBody[0 := fieldVar]` shifted to sit under `numFields + ihIdx`
        ihBinders =
            List.indexedMap
                (\ihIdx ( fieldIdx, ihName ) ->
                    let
                        fieldVar =
                            Var (ihIdx + (numFields - 1 - fieldIdx))

                        -- `motiveBody` sits at depth `1` above `ctx`; shift outer vars (idx >= 1) by `numFields + ihIdx`
                        shiftedMotive =
                            Elab.shiftCore 1 (numFields + ihIdx) motiveBody

                        ihTy =
                            Elab.substCore0 fieldVar shiftedMotive
                    in
                    ( QMany, ihName, ihTy )
                )
                (List.map2 Tuple.pair recFieldIndices ihNames)

        ctxAfterIHs =
            List.foldl
                (\( q, ihName, ihTy ) c -> Elab.extendElabCtx ihName q ihTy c)
                ctxAfterFields
                ihBinders

        -- Target goal inside the arm: `motiveBody[0 := Ctor params field0..field_{n-1}]`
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


{-| `discriminate hypName`:
Given `hypName : Eq T (C_i ...) (C_j ...)` with `i /= j`, builds a discriminator
`discr : T -> Prop` via `T.rec` (`TrueProp` on `C_i`, `Empty` on `C_j`), applies
`Eq.rec` to obtain `Empty`, and applies `Empty.rec` to prove ANY `goalTy`!
ZERO axioms.
-}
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
                                            -- Build `discr (y : eqTy) : Prop` via `indName.rec`
                                            buildDiscrMinor ctor =
                                                let
                                                    body =
                                                        if ctor.name == c1 then
                                                            Global "TrueProp"

                                                        else
                                                            Global "Empty"

                                                    numF =
                                                        List.length ctor.args

                                                    fBinders =
                                                        List.indexedMap
                                                            (\fIdx ( q, _, rawTy ) ->
                                                                ( q, "_d" ++ String.fromInt fIdx, substIndParams fIdx (List.map (Elab.shiftCore 0 (fIdx + 2)) paramTerms) rawTy )
                                                            )
                                                            ctor.args

                                                    recCount =
                                                        List.filter (\( _, _, rt ) -> isDirectRecApp indName rt) ctor.args |> List.length

                                                    ihBinders =
                                                        List.repeat recCount ( QMany, "_dih", Sort LProp )
                                                in
                                                List.foldr (\( q, n, t ) acc -> Lam q n t acc)
                                                    (List.foldr (\( q, n, t ) acc -> Lam q n t acc) body ihBinders)
                                                    fBinders

                                            -- Inside Eq.rec motive: `\(0 y : eqTy) (0 _ : Eq eqTy lhs y) -> discr y`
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


{-| `injection hypName as h1 h2 ...`:
Given `hypName : Eq T (C u1..um) (C v1..vm)`, emits `Eq F_k u_k v_k` hypotheses
for each field via `T.rec` projections + `Eq.rec`! ZERO axioms.
-}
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
                                    ( Just indDecl, Just ctorInfo ) ->
                                        let
                                            numParams =
                                                List.length indDecl.params

                                            uFields =
                                                List.drop numParams lhsAllArgs

                                            vFields =
                                                List.drop numParams rhsAllArgs

                                            -- Build a projection proof for each field k: `Eq fieldTy u_k v_k`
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
                                                    -- Bind each new equality hypothesis with `Let` and continue with `rest`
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

                recCount =
                    List.filter (\( _, _, rt ) -> isDirectRecApp indDecl.name rt) ctor.args |> List.length

                fBinders =
                    List.indexedMap
                        (\fIdx ( q, _, rawTy ) ->
                            ( q, "_p" ++ String.fromInt fIdx, substIndParams fIdx (List.map (Elab.shiftCore 0 (fIdx + 1)) paramTerms) rawTy )
                        )
                        ctor.args

                ihBinders =
                    List.indexedMap
                        (\k _ -> ( QMany, "_pih" ++ String.fromInt k, Elab.shiftCore 0 (1 + numF + k) fieldTy ))
                        (List.range 0 (recCount - 1))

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


{-| `sym : Eq A x y -> Eq A y x`, built purely from `Eq.rec` + `Refl`. -}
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


{-| `cong : (f : A -> B) -> Eq A x y -> Eq B (f x) (f y)` built from `Eq.rec`. -}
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


{-| Deep weak-head normalization (beta + iota + transparent delta) so `rewrite`
can match reduced subterms like `Cons h (append (append t ys) zs)`.
-}
normalizeTerm : K.VerifiedEnv -> ElabCtx -> Term -> Term
normalizeTerm env ctx term =
    let
        depth =
            List.length ctx

        envVals =
            List.range 0 (depth - 1)
                |> List.map (\lvl -> K.VNeutral (K.NVar lvl))
                |> List.reverse

        val =
            K.eval env envVals term
    in
    quoteNormalized 500 env depth val


quoteNormalized : Int -> K.VerifiedEnv -> Int -> K.Value -> Term
quoteNormalized fuel env depth val =
    if fuel <= 0 then
        Global "$norm_fuel"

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
                Sort l

            K.VPi q n dom (K.Closure clEnv cod) ->
                Pi q n (quoteNormalized (fuel - 1) env depth dom) (quoteNormalized (fuel - 1) env (depth + 1) (K.eval env (K.VNeutral (K.NVar depth) :: clEnv) cod))

            K.VLam q n ty (K.Closure clEnv body) ->
                Lam q n (quoteNormalized (fuel - 1) env depth ty) (quoteNormalized (fuel - 1) env (depth + 1) (K.eval env (K.VNeutral (K.NVar depth) :: clEnv) body))

            K.VInd name args ->
                List.foldl (\a f -> App f (quoteNormalized (fuel - 1) env depth a)) (Global name) args

            K.VCtor name args ->
                List.foldl (\a f -> App f (quoteNormalized (fuel - 1) env depth a)) (Global name) args

            K.VNeutral neu ->
                quoteNeutralNorm (fuel - 1) env depth neu


quoteNeutralNorm : Int -> K.VerifiedEnv -> Int -> K.Neutral -> Term
quoteNeutralNorm fuel env depth neu =
    case neu of
        K.NVar lvl ->
            Var (depth - lvl - 1)

        K.NGlobal name ->
            Global name

        K.NApp fn arg ->
            App (quoteNeutralNorm fuel env depth fn) (quoteNormalized fuel env depth arg)

        K.NRec r ->
            Rec
                { indName = r.indName
                , motiveLevel = r.motiveLevel
                , params = List.map (quoteNormalized fuel env depth) r.params
                , motive = quoteNormalized fuel env depth r.motive
                , minors = List.map (quoteNormalized fuel env depth) r.minors
                , indices = List.map (quoteNormalized fuel env depth) r.indices
                , major = quoteNeutralNorm fuel env depth r.major
                }


{-| Replaces every syntactic occurrence of `needle` inside `haystack` with
`Var targetIdx` (adjusting `needle` and `targetIdx` under binders).
-}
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


swapTopTwoVars : Term -> Term
swapTopTwoVars t =
    t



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

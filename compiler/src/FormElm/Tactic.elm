module FormElm.Tactic exposing
    ( inferArguments
    , runTactics
    , runInCtx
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
  - `destruct <term> as <vars>`
  - `contradiction`
  - `omega` (certified natural and signed arithmetic)
  - `auto` (bounded proof search)
  - `generalize <expr> as <var>`
  - `discriminate <hyp>`, `injection <hyp> as h1 ...`, `cong <fn>`
  - `?hole` (interactive goal inspection)

-}

import FormElm.Auto as Auto
import FormElm.Elab as Elab exposing (ElabCtx)
import FormElm.Eliminate as Eliminate exposing (abstractTerm)
import FormElm.Facts as Facts
import FormElm.Hole as Hole
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term as Term exposing (Level(..), Quantity(..), Term(..), listGet)
import FormElm.Search as Search
import FormElm.Sort as Sorts
import FormElm.Linear as Linear
import FormElm.Names as Names
import FormElm.Surface as S exposing (CaseArm, Tactic(..))
import Set exposing (Set)


runTactics : K.VerifiedEnv -> Term -> List Tactic -> Result String Term
runTactics env goalTy tactics =
    runInCtx env Elab.emptyElabCtx goalTy tactics


closesGoal : Tactic -> Bool
closesGoal tactic =
    case tactic of
        TRefl ->
            True

        TExact _ ->
            True

        TInduction _ _ ->
            True

        TCases _ _ _ ->
            True

        TSplit _ ->
            True

        TDiscriminate _ ->
            True

        TContradiction ->
            True

        TOmega ->
            True

        TAuto ->
            True

        TDecide ->
            True

        _ ->
            False


runInCtx : K.VerifiedEnv -> ElabCtx -> Term -> List Tactic -> Result String Term
runInCtx env ctx goalTy tactics =
    case tactics of
        [] ->
            Err ("Tactic script ended with unsolved goal:\n" ++ Elab.formatGoal ctx goalTy)

        tac :: rest ->
            case tac of
                TAt lineNum inner ->
                    let
                        position =
                            case rest of
                                (TAt next _) :: _ ->
                                    next

                                _ ->
                                    lineNum
                    in
                    if closesGoal inner && not (List.isEmpty rest) then
                        Err ("The previous tactic closes this goal. This step is unreachable (line " ++ String.fromInt position ++ ").")

                    else
                        runInCtx env ctx goalTy (inner :: rest)
                            |> Result.mapError
                                (\err ->
                                    if Hole.lineSuffix err /= Nothing then
                                        err

                                    else
                                        err ++ " (line " ++ String.fromInt lineNum ++ ")"
                                )

                THoleTactic holeName ->
                    Err
                        ("Hole ?"
                            ++ holeName
                            ++ ":\n"
                            ++ Elab.formatGoal ctx goalTy
                        )

                TLet name signature proof ->
                    runLocal env ctx goalTy name signature proof rest

                TIntro names ->
                    runIntro env ctx goalTy names rest

                TRefl ->
                    runRefl env ctx goalTy

                TSimp lemmas ->
                    runSimp (normalizeTerm env ctx) env ctx goalTy lemmas rest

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
                                                    if List.isEmpty rest then
                                                        Ok cTerm

                                                    else
                                                        Err "This proof takes no arguments. The next tactic is unreachable."
                                        )
                            )

                TRewrite reversed sTerm ->
                    runRewrite env ctx goalTy reversed sTerm rest

                TInduction varName arms ->
                    runInduction env ctx goalTy varName True arms

                TCases expression equation arms ->
                    inspectCases env ctx goalTy expression equation arms

                TSplit arms ->
                    runSplit env ctx goalTy arms

                TLeft ->
                    runOrBranch env ctx goalTy True rest

                TRight ->
                    runOrBranch env ctx goalTy False rest

                TDestruct term binders ->
                    runDestruct env ctx goalTy term binders rest

                TContradiction ->
                    runContradiction env ctx goalTy

                TOmega ->
                    runOmega env ctx goalTy

                TAuto ->
                    runAuto env ctx goalTy

                TDecide ->
                    runDecide ctx.decisionBudget env ctx goalTy

                TGeneralize sExpr newVar ->
                    Elab.elabTerm env ctx sExpr
                        |> Result.andThen
                            (\cExpr ->
                                Result.map3
                                    (\exprTy normExpr normGoal ->
                                        Pi QMany newVar exprTy
                                            (abstractOver normExpr normGoal)
                                    )
                                    (Elab.inferCoreInElabCtx env ctx cExpr)
                                    (normalizeTerm env ctx cExpr)
                                    (normalizeTerm env ctx goalTy)
                                    |> Result.andThen (\genPi -> runInCtx env ctx genPi rest)
                                    |> Result.map (\genProof -> App genProof cExpr)
                            )

                TDiscriminate hypName ->
                    runDiscriminate env ctx goalTy hypName

                TInjection hypName newNames ->
                    runInjection env ctx goalTy hypName newNames rest

                TCong sFn ->
                    let
                        -- Use the named application before it unfolds into a
                        -- case expression. Normalize only to expose a different
                        -- function, for example the result of a reduction.
                        prepare raw goal =
                            case extractEq goal of
                                Just ( eqTy, App fn x, App other y ) ->
                                    Elab.inferCoreInElabCtx env ctx fn
                                        |> Result.andThen (\fnTy -> Elab.elabTermWithExpected env ctx (Just fnTy) sFn)
                                        |> Result.andThen
                                            (\cFn ->
                                                if raw && (cFn /= fn || fn /= other) then
                                                    Err "The function differs."

                                                else
                                                    Ok ( eqTy, cFn, ( x, y ) )
                                            )

                                _ ->
                                    Err "cong requires goal of form Eq (f x) (f y)"

                        prepared =
                            case prepare True goalTy of
                                Ok result ->
                                    Ok result

                                Err _ ->
                                    normalizeTerm env ctx goalTy |> Result.andThen (prepare False)
                    in
                    prepared
                        |> Result.andThen
                            (\( eqTy, cFn, ( x, y ) ) ->
                                Elab.inferCoreInElabCtx env ctx x
                                    |> Result.andThen
                                        (\xTy ->
                                            let
                                                subGoal =
                                                    App (App (App (Global (Elab.instanceName env ctx "Eq" [ xTy ])) xTy) x) y
                                            in
                                            runInCtx env ctx subGoal rest
                                                |> Result.map (buildCongProof env ctx xTy eqTy cFn x y)
                                        )
                            )


runLocal : K.VerifiedEnv -> ElabCtx -> Term -> String -> Maybe S.STerm -> S.ProofBody -> List Tactic -> Result String Term
runLocal env ctx goal name signature body rest =
    let
        inferValue term =
            Elab.elabTerm env ctx term
                |> Result.andThen
                    (\value ->
                        Elab.inferCoreInElabCtx env ctx value
                            |> Result.map (\ty -> ( ty, value ))
                    )

        prove ty =
            case body of
                S.TermProof term ->
                    Elab.elabTermWithExpected env ctx (Just ty) term

                S.TacticProof script ->
                    runInCtx env ctx ty script

        fact =
            case ( signature, body ) of
                ( Just syntax, _ ) ->
                    Elab.elabType env ctx syntax
                        |> Result.andThen (\ty -> prove ty |> Result.map (Tuple.pair ty))

                ( Nothing, S.TermProof term ) ->
                    inferValue term

                ( Nothing, S.TacticProof _ ) ->
                    Err "Give the local proof a signature so 'by' has a goal."

        checked ( ty, value ) =
            K.checkFactInCtx env ctx.locals name ty value
                |> Result.mapError localError
                |> Result.map (\() -> ( ty, value ))

        localError reason =
            case reason of
                TheoremMustBeProp _ ->
                    K.errorToString reason
                        ++ ". Inside 'by', 'let' binds proofs only. Inline a computed value or define a predicate in a top-level helper."

                _ ->
                    K.errorToString reason
    in
    case findInCtx name ctx of
        Just _ ->
            Err ("There is already a local name '" ++ name ++ "'. Choose another name for this proof.")

        Nothing ->
            fact
                |> Result.andThen checked
                |> Result.mapError (\why -> "Local proof '" ++ name ++ "': " ++ why)
                |> Result.andThen
                    (\( ty, value ) ->
                        runInCtx env (Elab.extendElabCtx name QMany ty ctx) (Elab.shiftCore 0 1 goal) rest
                            |> Result.map (Let name ty value)
                    )


runIntro : K.VerifiedEnv -> ElabCtx -> Term -> List String -> List Tactic -> Result String Term
runIntro env ctx goalTy names rest =
    case names of
        [] ->
            runInCtx env ctx goalTy rest

        n :: moreNames ->
            let
                introduce goal =
                    case goal of
                        Pi q _ dom cod ->
                            runIntro env (Elab.extendElabCtx n q dom ctx) cod moreNames rest
                                |> Result.map (\body -> Lam q n dom body)

                        _ ->
                            Err ("intro '" ++ n ++ "': goal is not a Pi/function type")
            in
            case goalTy of
                Pi _ _ _ _ ->
                    introduce goalTy

                _ ->
                    expose env ctx goalTy |> Result.andThen introduce


runRefl : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
runRefl env ctx goalTy =
    -- Comparing an explicit equality needs only conversion. Fully
    -- unfolding both sides first can expand an entire recursive program.
    case extractEq goalTy of
        Just _ ->
            proveReflexive env ctx goalTy

        Nothing ->
            expose env ctx goalTy
                |> Result.andThen (proveReflexive env ctx)


proveReflexive : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
proveReflexive env ctx normGoal =
    case extractEq normGoal of
        Just ( eqTy, lhs, rhs ) ->
            let
                witness =
                    Elab.instanceName env ctx "Refl" [ eqTy ]

                conversion =
                    if witness == Sorts.key "Refl" [ LProp ] then
                        -- Proof arguments of a proposition are irrelevant.
                        -- Checking Refl still verifies both endpoints.
                        Ok ()

                    else
                        K.compareInCtx ctx.proofFuel env ctx.locals lhs rhs
            in
            case conversion of
                Ok () ->
                    Ok (App (App (Global witness) eqTy) lhs)

                Err OutOfFuel ->
                    Err (reductionError ctx OutOfFuel)

                Err _ ->
                    let
                        lhsStr =
                            Elab.formatCoreTerm ctx lhs

                        rhsStr =
                            Elab.formatCoreTerm ctx rhs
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


{-| A list entry is either a checked rewrite lemma or a definition
to unfold. With no named definitions, retain the full reduction of simp.
Elaborate each entry once. Never skip an invalid name or proof hole.
-}
type alias SimpRules =
    { open : Set String, equalities : List ( Term, Term ) }


type alias SimpStep =
    { targetTerm : Term
    , replacementTerm : Term
    , eqA : Term
    , usedProof : Term
    , newGoal : Term
    }


{-| A closing simp can use a checked fact without naming it. Keep the
declared orientation of lemmas, require a decrease both before and
after instantiation, and orient local variable aliases by binder order.
This leaves permutations and expansion to explicit hints.
-}
automaticRule : K.VerifiedEnv -> ElabCtx -> Facts.Fact -> Maybe Facts.Fact
automaticRule env ctx (( proof, ty ) as fact) =
    let
        ( binders, result ) =
            Eliminate.telescope ty
    in
    case extractEq result of
        Just ( _, left, right ) ->
            if smaller right left then
                Just fact

            else
                case ( left, right ) of
                    ( Var i, Var j ) ->
                        if List.isEmpty binders && i /= j then
                            if i > j then
                                Just fact

                            else
                                case result of
                                    App (App ((App _ carrier) as family) _) _ ->
                                        Just ( buildSymProof env ctx carrier left right proof, App (App family right) left )

                                    _ ->
                                        Nothing

                        else
                            Nothing

                    _ ->
                        Nothing

        Nothing ->
            Nothing


smaller : Term -> Term -> Bool
smaller right left =
    List.length (collectSubterms AllScopes right) < List.length (collectSubterms AllScopes left)


decreases : SimpStep -> Bool
decreases step =
    case ( step.targetTerm, step.replacementTerm ) of
        ( Var i, Var j ) ->
            i > j

        _ ->
            smaller step.replacementTerm step.targetTerm


runSimp : (Term -> Result String Term) -> K.VerifiedEnv -> ElabCtx -> Term -> List S.STerm -> List Tactic -> Result String Term
runSimp normalize env ctx goalTy entries rest =
    let
        add term ty rules =
            case extractEq (Tuple.second (Eliminate.telescope ty)) of
                Just _ ->
                    Ok { rules | equalities = ( term, ty ) :: rules.equalities }

                Nothing ->
                    let
                        invalid =
                            Err ("I expected a definition or an equality for simp. Check " ++ Elab.formatCoreTerm ctx term ++ ".")
                    in
                    case term of
                        Global name ->
                            case K.lookupDef name env of
                                Just def ->
                                    if def.transparent then
                                        Ok { rules | open = Set.insert name rules.open }

                                    else
                                        invalid

                                Nothing ->
                                    invalid

                        _ ->
                            invalid

        prepare expr result =
            Elab.elabTerm env ctx expr
                |> Result.andThen
                    (\term ->
                        Result.map2 (add term) (Elab.inferCoreInElabCtx env ctx term) result
                            |> Result.andThen identity
                    )

        simplify rules =
            let
                reduce goal =
                    if Set.isEmpty rules.open then
                        normalize goal

                    else
                        K.simplifyInCtx ctx.proofFuel rules.open env ctx.locals goal
                            |> Result.mapError (reductionError ctx)

                direct goal ( proof, ty ) =
                    instantiateEqLemmaForGoal env ctx goal proof ty
                        |> Maybe.map (Tuple.pair goal)

                field goal (( _, ty ) as entry) =
                    case extractEq ty of
                        Nothing ->
                            Nothing

                        Just ( _, lhs, rhs ) ->
                            if Eliminate.sameTerm lhs rhs then
                                Nothing

                            else
                                alignField env ctx goal lhs rhs
                                    |> Maybe.andThen (\base -> direct base entry)

                first match goal remaining =
                    case remaining of
                        [] ->
                            Nothing

                        entry :: others ->
                            case match goal entry of
                                Just pair ->
                                    Just pair

                                Nothing ->
                                    first match goal others

                finish goal =
                    if List.isEmpty rest then
                        runRefl env ctx goal

                    else
                        runInCtx env ctx goal rest

                normalized fuel seen goal =
                    reduce goal
                        |> Result.andThen
                            (\normal ->
                                case first direct normal rules.equalities of
                                    Just ( base, step ) ->
                                        apply False fuel seen base step

                                    Nothing ->
                                        if Set.isEmpty rules.open then
                                            finish normal

                                        else
                                            complete False fuel seen normal (\() -> finish normal)
                            )

                -- Give named rules and selective unfolding priority. A
                -- following tactic must still see exactly their result.
                complete matchedFields fuel seen goal fallback =
                    if not (List.isEmpty rest) then
                        fallback ()

                    else
                        case runRefl env ctx goal of
                            Ok proof ->
                                Ok proof

                            Err _ ->
                                let
                                    candidates =
                                        Facts.locals ctx
                                            ++ Facts.rewrites (Facts.earlier env ctx) (collectSubterms CurrentScope goal)
                                            |> List.filterMap (automaticRule env ctx)

                                    improving match base entry =
                                        match base entry
                                            |> Maybe.andThen
                                                (\(( _, step ) as pair) ->
                                                    if decreases step && not (List.any (Eliminate.sameTerm step.newGoal) seen) then
                                                        Just pair

                                                    else
                                                        Nothing
                                                )
                                in
                                case first (improving direct) goal candidates of
                                    Just ( base, step ) ->
                                        apply matchedFields fuel seen base step

                                    Nothing ->
                                        case first (improving field) goal candidates of
                                            Just ( base, step ) ->
                                                apply True fuel seen base step

                                            Nothing ->
                                                fallback ()

                loop matchedFields fuel seen goal =
                    case first direct goal rules.equalities of
                        Just ( base, step ) ->
                            apply matchedFields fuel seen base step

                        Nothing ->
                            case first field goal rules.equalities of
                                Just ( base, step ) ->
                                    apply True fuel seen base step

                                Nothing ->
                                    if not (List.isEmpty rest) then
                                        normalized fuel seen goal

                                    else if not (Set.isEmpty rules.open) then
                                        case runRefl env ctx goal of
                                            Ok proof ->
                                                Ok proof

                                            Err _ ->
                                                normalized fuel seen goal

                                    else if matchedFields then
                                        complete True fuel seen goal (\() -> finish goal)

                                    else
                                        complete False fuel seen goal (\() -> normalized fuel seen goal)

                apply matchedFields fuel seen goal step =
                    let
                        cost =
                            1 + List.length (collectSubterms CurrentScope step.newGoal)
                    in
                    if cost > fuel then
                        Err (reductionError ctx OutOfFuel)

                    else if List.any (Eliminate.sameTerm step.newGoal) seen then
                        Err "The simp lemmas rewrite in a cycle. Pick one direction, or use rewrite for a single step."

                    else
                        loop matchedFields (fuel - cost) (goal :: seen) step.newGoal
                            |> Result.map (transport env ctx goal step)
            in
            loop False ctx.proofFuel [] goalTy
    in
    List.foldr prepare (Ok (SimpRules Set.empty [])) entries
        |> Result.andThen simplify


transport : K.VerifiedEnv -> ElabCtx -> Term -> SimpStep -> Term -> Term
transport env ctx goal step proof =
    let
        eq =
            Elab.instanceName env ctx "Eq" [ step.eqA ]

        target =
            abstractTerm (Elab.shiftCore 0 2 step.targetTerm) 1 (Elab.shiftCore 0 2 goal)

        fact =
            App (App (App (Global eq) (Elab.shiftCore 0 1 step.eqA)) (Elab.shiftCore 0 1 step.replacementTerm)) (Var 0)
    in
    Rec
        { indName = eq
        , motiveLevel = LProp
        , params = [ step.eqA, step.replacementTerm ]
        , motive = Lam QZero "_y" step.eqA (Lam QZero "_h" fact target)
        , minors = [ proof ]
        , indices = [ step.targetTerm ]
        , major = step.usedProof
        }


abstractOver : Term -> Term -> Term
abstractOver expression goal =
    abstractTerm (Elab.shiftCore 0 1 expression) 0 (Elab.shiftCore 0 1 goal)


replaceIn : Term -> Term -> Term -> Maybe Term
replaceIn goal from to =
    let
        template =
            abstractOver from goal
    in
    if K.occursVar 0 template then
        Just (Elab.substCore0 to template)

    else
        Nothing


instantiateEqLemmaForGoal : K.VerifiedEnv -> ElabCtx -> Term -> Term -> Term -> Maybe SimpStep
instantiateEqLemmaForGoal env ctx goal proof ty =
    let
        ( binders, body ) =
            Eliminate.telescope ty

        count =
            List.length binders

        instantiate carrier left right args =
            let
                lhs =
                    Term.substitute 0 args left

                rhs =
                    Term.substitute 0 args right

                eqA =
                    Term.substitute 0 args carrier

                applied =
                    List.foldl (\a f -> App f a) proof args
            in
            if Eliminate.sameTerm lhs rhs then
                Nothing

            else
                replaceIn goal lhs rhs
                    |> Maybe.map (SimpStep lhs rhs eqA (buildSymProof env ctx eqA lhs rhs applied))

        find carrier left right remaining =
            case remaining of
                [] ->
                    Nothing

                sub :: rest ->
                    let
                        step =
                            inferArguments count left sub
                                |> Maybe.andThen (instantiate carrier left right)
                    in
                    case step of
                        Just _ ->
                            step

                        Nothing ->
                            find carrier left right rest
    in
    case extractEq body of
        Nothing ->
            Nothing

        Just ( carrier, left, right ) ->
            if count == 0 then
                instantiate carrier left right []

            else
                find carrier left right (collectSubterms CurrentScope goal)


type Scope
    = CurrentScope
    | AllScopes


{-| Matching a lemma uses the current de Bruijn scope. Finding global
definitions for selective unfolding is independent of local binders.
-}
collectSubterms : Scope -> Term -> List Term
collectSubterms scope term =
    let
        descend fields =
            term :: List.concatMap (collectSubterms scope) fields

        binder fields =
            case scope of
                AllScopes ->
                    descend fields

                CurrentScope ->
                    [ term ]
    in
    case term of
        Var _ ->
            [ term ]

        Global _ ->
            [ term ]

        Sort _ ->
            [ term ]

        App f a ->
            descend [ f, a ]

        Rec r ->
            descend (r.major :: r.motive :: r.params ++ r.indices ++ r.minors)

        Pi _ _ a b ->
            binder [ a, b ]

        Lam _ _ a b ->
            binder [ a, b ]

        Let _ ty value body ->
            binder [ ty, value, body ]

        QuotType a r ->
            descend [ a, r ]

        QuotMk a r value ->
            descend [ a, r, value ]

        QuotLift a r b f h value ->
            descend [ a, r, b, f, h, value ]

        QuotSound a r x y proof ->
            descend [ a, r, x, y, proof ]


inferArguments : Int -> Term -> Term -> Maybe (List Term)
inferArguments =
    Auto.inferArguments


runSplit : K.VerifiedEnv -> ElabCtx -> Term -> List CaseArm -> Result String Term
runSplit env ctx goalTy arms =
    expose env ctx goalTy |> Result.andThen (splitGoal env ctx arms)


splitGoal : K.VerifiedEnv -> ElabCtx -> List CaseArm -> Term -> Result String Term
splitGoal env ctx arms normGoal =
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
    expose env ctx goalTy |> Result.andThen (orGoal env ctx isLeft rest)


orGoal : K.VerifiedEnv -> ElabCtx -> Bool -> List Tactic -> Term -> Result String Term
orGoal env ctx isLeft rest normGoal =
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


{-| Eliminate a local or a computed proof directly. The motive abstracts
the actual scrutinee, including any occurrence in the goal.
-}
runDestruct : K.VerifiedEnv -> ElabCtx -> Term -> S.STerm -> List String -> List Tactic -> Result String Term
runDestruct env ctx goalTy syntax binders rest =
    Elab.elabTerm env ctx syntax
        |> Result.andThen
            (\major ->
                Elab.inferCoreInElabCtx env ctx major
                    |> Result.andThen (expose env ctx)
                    |> Result.andThen (destructUsing env ctx goalTy major binders rest)
            )


destructUsing : K.VerifiedEnv -> ElabCtx -> Term -> Term -> List String -> List Tactic -> Term -> Result String Term
destructUsing env ctx goalTy major binders rest normHypTy =
    let
        ( head, _ ) =
            unrollCoreApp normHypTy

        hypName =
            Elab.formatCoreTerm ctx major
    in
    case head of
        Global indName ->
            case K.lookupInd indName env of
                Just indDecl ->
                    case indDecl.ctors of
                        [ ctor ] ->
                            -- Specialize the goal just as a single named case does.
                            -- This also handles dependent fields and erased indices.
                            casesUsing env ctx goalTy hypName False
                                [ { ctorName = Sorts.base ctor.name, binders = binders, tactics = rest } ]
                                major
                                normHypTy

                        _ ->
                            Err ("destruct: '" ++ indName ++ "' has multiple constructors. Name the result and use 'cases'.")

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
    normalizedLocals env ctx |> Result.andThen (contradictionWith env ctx goalTy)


contradictionWith : K.VerifiedEnv -> ElabCtx -> Term -> List ( Int, String, Term ) -> Result String Term
contradictionWith env ctx goalTy indexedCtx =
    let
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
                    (\( idx, hName, ty ) ->
                        case extractEq ty of
                            Just _ ->
                                case discriminateUsing env ctx goalTy hName idx ty of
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
    case Search.run ctx.searchSteps (Linear.solve env ctx goalTy) of
        Ok proof ->
            Ok proof

        Err Search.Exhausted ->
            Err (searchLimit ctx)

        Err _ ->
            natural env ctx goalTy


natural : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
natural env ctx goalTy =
    let
        attempt locals =
            case contradictionWith env ctx goalTy locals of
                Ok proof ->
                    Ok proof

                Err _ ->
                    searchNormal env ctx goalTy
                        |> Result.andThen (omegaGoal env ctx (List.filterMap inequality locals))

        inequality ( i, _, ty ) =
            case ty of
                App (App (Global "LeNat") x) y ->
                    Just ( i, x, y )

                _ ->
                    Nothing
    in
    localTypes (searchNormal env ctx) ctx |> Result.andThen attempt


searchLimit : ElabCtx -> String
searchLimit ctx =
    "Proof search exhausted its budget of " ++ String.fromInt ctx.searchSteps ++ " steps. Supply a proof step or increase --search-steps."


runAuto : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
runAuto env ctx goal =
    solveWith ctx.searchSteps env ctx goal |> Result.map Tuple.second


solveWith : Int -> K.VerifiedEnv -> ElabCtx -> Term -> Result String ( Int, Term )
solveWith budget env ctx goal =
    let
        attempt tactic inner target =
            case tactic env inner target of
                Ok proof ->
                    Search.succeed proof

                Err message ->
                    if message == reductionError inner OutOfFuel then
                        Search.reductionLimit

                    else
                        Search.miss

        tools =
            { introduce = introductions
            , minor = \inner split ctor -> prepareMinor inner split ctor Nothing True |> Result.toMaybe
            , close = attempt close
            , natural = attempt natural
            , contradict = attempt searchContradiction
            }

        problem reason =
            let
                opened =
                    introductions ctx goal
            in
            Err (reason ++ "\n\n" ++ Elab.formatGoal opened.context opened.goal)
    in
    case Search.runWith budget (Auto.prove tools env ctx goal) of
        ( remaining, Ok proof ) ->
            Ok ( remaining, proof )

        ( _, Err Search.Unsolved ) ->
            problem "auto could not prove this goal."

        ( _, Err Search.Exhausted ) ->
            problem (searchLimit ctx)

        ( _, Err Search.Reduction ) ->
            problem (reductionError ctx OutOfFuel)


omegaGoal : K.VerifiedEnv -> ElabCtx -> List ( Int, Term, Term ) -> Term -> Result String Term
omegaGoal env ctx leHyps normGoal =
    case normGoal of
        App (App (Global "LeNat") a) b ->
            solveLeNat 6 leHyps a b

        App (App (Global "LtNat") a) b ->
            solveLeNat 6 leHyps (App (Global "Succ") a) b

        Pi _ _ (App (App (Global "LeNat") (App (Global "Succ") n)) (Global "Zero")) (Global "Empty") ->
            Ok (App (Global "notSuccLeZero") n)

        _ ->
            case extractEq normGoal of
                Just ( eqTy, lhs, rhs ) ->
                    if lhs == rhs then
                        Ok (App (App (Global (Elab.instanceName env ctx "Refl" [ eqTy ])) eqTy) lhs)

                    else
                        runRefl env ctx normGoal
                            |> Result.mapError (always "omega: could not prove this equality")

                Nothing ->
                    Err "omega: goal is not a supported Nat inequality or equality"


solveLeNat : Int -> List ( Int, Term, Term ) -> Term -> Term -> Result String Term
solveLeNat depth leHyps a b =
    if depth <= 0 then
        Err "omega: search depth exceeded"

    else if a == b then
        Ok (App (Global "LeRefl") a)

    else if a == Global "Zero" then
        Ok (App (Global "leNatZero") b)

    else
        let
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
                                solveLeNat (depth - 1) leHyps a bPrime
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
                                        solveLeNat (depth - 1) leHyps aPrime bPrime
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
                                                    case solveLeNat (depth - 1) leHyps mid b of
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


{-| A traversal of a constructor often produces a constructor of
traversals. Follow only the path to the field named by a lemma's
result. Compare its counterpart by conversion and retain the short
lemma spelling, without normalizing any other branch. This only
changes the presentation of the goal. The kernel checks conversion
again when checking the resulting transport.
-}
alignField : K.VerifiedEnv -> ElabCtx -> Term -> Term -> Term -> Maybe Term
alignField env ctx goal source result =
    let
        path term =
            Eliminate.sameTerm term result || List.any path (Tuple.second (K.unrollApp term))

        constructor term =
            case K.unrollApp term of
                ( Global key, args ) ->
                    if K.lookupCtor key env /= Nothing then
                        Just ( Global key, args )

                    else
                        Nothing

                _ ->
                    Nothing

        opened term =
            case constructor term of
                Just pair ->
                    Just pair

                Nothing ->
                    expose env ctx term |> Result.toMaybe |> Maybe.andThen constructor

        align actual expected =
            if Eliminate.sameTerm expected result then
                case K.compareInCtx ctx.proofFuel env ctx.locals actual source of
                    Ok () ->
                        Just source

                    Err _ ->
                        Nothing

            else if path expected then
                let
                    rebuild ( ctor, fields ) ( head, args ) =
                        if head == ctor && List.length args == List.length fields then
                            let
                                children =
                                    List.map2 align args fields
                            in
                            if List.any ((/=) Nothing) children then
                                Just (List.foldl (\arg fn -> App fn arg) head (List.map2 Maybe.withDefault args children))

                            else
                                Nothing

                        else
                            Nothing
                in
                opened expected
                    |> Maybe.andThen (\shape -> opened actual |> Maybe.andThen (rebuild shape))

            else
                Nothing
    in
    case goal of
        App (App ((App (Global eq) _) as family) left) right ->
            if Sorts.base eq == "Eq" then
                case align left right of
                    Just next ->
                        Just (App (App family next) right)

                    Nothing ->
                        align right left |> Maybe.map (App (App family left))

            else
                Nothing

        _ ->
            Nothing


runRewrite : K.VerifiedEnv -> ElabCtx -> Term -> Bool -> S.STerm -> List Tactic -> Result String Term
runRewrite env ctx goal reversed syntax rest =
    let
        rewrite proof base ( carrier, lhs, rhs ) =
            let
                ( target, replacement, witness ) =
                    if reversed then
                        ( rhs, lhs, proof )

                    else
                        ( lhs, rhs, buildSymProof env ctx carrier lhs rhs proof )

                step =
                    SimpStep target replacement carrier witness
            in
            case replaceIn base target replacement of
                Just next ->
                    Just
                        (runInCtx env ctx next rest
                            |> Result.map (transport env ctx base (step next))
                        )

                Nothing ->
                    Nothing

        normalized proof ty =
            Result.map2 Tuple.pair (normalizeTerm env ctx goal) (normalizeTerm env ctx ty)
                |> Result.andThen
                    (\( base, normalTy ) ->
                        case extractEq normalTy of
                            Just eq ->
                                rewrite proof base eq
                                    |> Maybe.withDefault (Err "rewrite: the selected side of the equality does not occur in the goal")

                            Nothing ->
                                Err "rewrite: term does not have an Eq type"
                    )

        -- Try opening the named functions on the surface of the goal
        -- before normalizing their implementations. Keep the side to
        -- rewrite intact. For example, unfolding instance exposes
        -- reserved without evaluating the entire string parser.
        definitions term =
            let
                lookup sub =
                    case sub of
                        Global n ->
                            K.lookupDef n env |> Maybe.map .name

                        _ ->
                            Nothing
            in
            collectSubterms AllScopes term |> List.filterMap lookup |> Set.fromList

        exposeOnce proof ty (( _, lhs, rhs ) as eq) =
            let
                keep =
                    if reversed then
                        rhs

                    else
                        lhs

                names =
                    Set.diff (definitions goal) (definitions keep)
            in
            if Set.isEmpty names then
                normalized proof ty

            else
                K.simplifyInCtx ctx.proofFuel names env ctx.locals goal
                    |> Result.mapError (reductionError ctx)
                    |> Result.andThen
                        (\opened ->
                            case rewrite proof opened eq of
                                Just result ->
                                    result

                                Nothing ->
                                    normalized proof ty
                        )

        use proof ty =
            case extractEq ty of
                Just eq ->
                    case rewrite proof goal eq of
                        Just result ->
                            result

                        Nothing ->
                            let
                                ( _, lhs, rhs ) =
                                    eq

                                aligned =
                                    if reversed then
                                        alignField env ctx goal rhs lhs

                                    else
                                        alignField env ctx goal lhs rhs
                            in
                            case aligned |> Maybe.andThen (\base -> rewrite proof base eq) of
                                Just result ->
                                    result

                                Nothing ->
                                    exposeOnce proof ty eq

                Nothing ->
                    normalized proof ty
    in
    Elab.elabTerm env ctx syntax
        |> Result.andThen
            (\proof ->
                Elab.inferCoreInElabCtx env ctx proof
                    |> Result.andThen (use proof)
            )


{-| For a named equation, split a fresh value x with the extra premise
expression == x. Applying the result to the expression and reflexivity
recovers the original goal, even when the expression only occurs inside
the implementation of a definition.
-}
inspectCases : K.VerifiedEnv -> ElabCtx -> Term -> S.STerm -> Maybe String -> List CaseArm -> Result String Term
inspectCases env ctx goal syntax equation arms =
    let
        inspect value ty =
            let
                name =
                    "$case"

                inner =
                    Elab.extendElabCtx name QMany ty ctx

                split property branches =
                    runInduction env inner property name False branches
                        |> Result.map (\proof -> App (Lam QMany name ty proof) value)
            in
            case equation of
                Nothing ->
                    split (abstractOver value goal) arms

                Just label ->
                    let
                        eq =
                            Global (Elab.instanceName env ctx "Eq" [ ty ])

                        refl =
                            Global (Elab.instanceName env ctx "Refl" [ ty ])

                        premise =
                            App (Elab.shiftCore 0 1 (App (App eq ty) value)) (Var 0)

                        introduce arm =
                            { arm | tactics = TIntro [ label ] :: arm.tactics }
                    in
                    split (Pi QMany label premise (Elab.shiftCore 0 2 goal)) (List.map introduce arms)
                        |> Result.map (\proof -> App proof (App (App refl ty) value))
    in
    case ( syntax, equation ) of
        ( S.SVar name, Nothing ) ->
            runInduction env ctx goal name False arms

        _ ->
            Elab.elabTerm env ctx syntax
                |> Result.andThen
                    (\value ->
                        Elab.inferCoreInElabCtx env ctx value
                            |> Result.andThen (inspect value)
                    )


runInduction : K.VerifiedEnv -> ElabCtx -> Term -> String -> Bool -> List CaseArm -> Result String Term
runInduction env ctx goalTy varName withIH arms =
    let
        resolve arm =
            Names.resolve ctx.names False arm.ctorName
                |> Result.map (\name -> { arm | ctorName = name })
    in
    traverseResult resolve arms
        |> Result.andThen (runCases env ctx goalTy varName withIH)


runCases : K.VerifiedEnv -> ElabCtx -> Term -> String -> Bool -> List CaseArm -> Result String Term
runCases env ctx goalTy varName withIH arms =
    case findInCtx varName ctx of
        Nothing ->
            Err ("induction/cases: variable '" ++ varName ++ "' not found in context")

        Just ( varIdx, rawVarTy ) ->
            normalizeTerm env ctx rawVarTy
                |> Result.andThen
                    (\varTy ->
                        casesUsing env ctx goalTy varName withIH (List.map (recordArm env ctx rawVarTy varTy) arms) (Var varIdx) varTy
                    )


{-| Accept the constructor of the scrutinee's record alias. The source
orders both fields and induction hypotheses by declaration. The checked
record recursor expects both in alphabetical field order.
-}
recordArm : K.VerifiedEnv -> ElabCtx -> Term -> Term -> CaseArm -> CaseArm
recordArm env ctx source normal arm =
    let
        fromAlias alias shape types =
            let
                field ( q, name, _ ) =
                    if q == QZero then
                        Nothing

                    else
                        Just name

                names =
                    K.lookupDef arm.ctorName env
                        |> Maybe.map (.ty >> Eliminate.telescope >> Tuple.first >> List.filterMap field)
                        |> Maybe.withDefault []

                sorted =
                    List.sort names

                hasMotive ( name, ty ) =
                    if List.any (\motive -> inferArguments motive.parameters motive.subject ty /= Nothing) ctx.motives then
                        Just name

                    else
                        Nothing

                children =
                    List.map2 Tuple.pair sorted types |> List.filterMap hasMotive

                hypotheses =
                    List.filter (\name -> List.member name children) names

                reorder keys values =
                    List.map2 Tuple.pair keys (values ++ List.repeat (List.length keys) "_")
                        |> List.sortBy Tuple.first
                        |> List.map Tuple.second

                extra =
                    List.drop (List.length names) arm.binders
            in
            if Names.sameAlias alias arm.ctorName && shape == Elab.recordIndName sorted && List.length extra <= List.length children then
                { arm
                    | ctorName = Elab.recordCtorName sorted
                    , binders =
                        reorder names arm.binders
                            ++ (if List.isEmpty extra then
                                    []

                                else
                                    reorder hypotheses extra
                               )
                }

            else
                arm
    in
    case ( unrollCoreApp source, unrollCoreApp normal ) of
        ( ( Global alias, _ ), ( Global shape, types ) ) ->
            if String.startsWith "$Rec:" shape then
                fromAlias alias shape types

            else
                arm

        _ ->
            arm


casesUsing : K.VerifiedEnv -> ElabCtx -> Term -> String -> Bool -> List CaseArm -> Term -> Term -> Result String Term
casesUsing env ctx goalTy varName withIH arms major varTy =
    let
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
                            List.map (.name >> Sorts.base) indDecl.ctors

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
                            split =
                                Eliminate.plan env indDecl allTypeArgs major LProp goalTy

                            wildArm =
                                findArm "_" arms

                            buildArm reintroduce current ctor =
                                let
                                    explicit =
                                        findArm (Sorts.base ctor.name) arms

                                    selected =
                                        case explicit of
                                            Just arm ->
                                                Just arm

                                            Nothing ->
                                                wildArm

                                    intro arm =
                                        { arm | tactics = TIntro reintroduce :: arm.tactics }
                                in
                                buildInductionMinor env ctx current ctor (Maybe.map intro selected) withIH

                            normal =
                                if withIH && List.isEmpty arms then
                                    inferCases env ctx split
                                        |> Result.mapError (inductionHelp ctx varName split)

                                else
                                    traverseResult (buildArm [] split) indDecl.ctors
                                        |> Result.map (Eliminate.finish split)

                            specialized reintroduce possible current ctor =
                                if ctor.name == possible.name then
                                    buildArm reintroduce current ctor

                                else
                                    let
                                        branch =
                                            Eliminate.branch current ctor
                                    in
                                    Ok (Eliminate.wrap Lam (branch.fields ++ branch.hypotheses) (Global "Triv"))

                            ( property, parameters ) =
                                abstractDependents ctx split goalTy

                            namesToIntro =
                                List.map Tuple.second parameters

                            restore proof =
                                List.foldl (\( i, _ ) f -> App f (Var i)) proof parameters

                            -- A dependent local must follow its subject into the
                            -- motive. Keep existing proofs that already check.
                            dependent () =
                                let
                                    current =
                                        Eliminate.plan env indDecl allTypeArgs major LProp property
                                in
                                traverseResult (buildArm namesToIntro current) indDecl.ctors
                                    |> Result.map (Eliminate.finish current >> restore)
                        in
                        if not withIH && List.isEmpty split.indices && not (List.isEmpty parameters) then
                            case normal of
                                Ok proof ->
                                    if K.checkFactInCtx env ctx.locals "$case" goalTy proof == Ok () then
                                        normal

                                    else
                                        dependent ()

                                Err _ ->
                                    dependent ()

                        else
                            case normal of
                                Ok _ ->
                                    normal

                                Err _ ->
                                    case Eliminate.restrictProof env property split of
                                        Just ( possible, current ) ->
                                            if withIH || List.any ((/=) possible.name) nonWildNames then
                                                normal

                                            else
                                                traverseResult (specialized namesToIntro possible current) indDecl.ctors
                                                    |> Result.map (Eliminate.finish current >> restore)

                                        Nothing ->
                                            normal

        _ ->
            Err ("induction/cases: '" ++ varName ++ "' does not have an inductive type")


{-| A variable such as i : Fin n must follow the new n inside a case
on xs : Vec a (Succ n). Quantify those variables in dependency order,
then apply the resulting proof to the original variables.
-}
abstractDependents : ElabCtx -> Eliminate.Plan -> Term -> ( Term, List ( Int, String ) )
abstractDependents ctx split goal =
    let
        bind previous term =
            let
                depth =
                    List.length previous

                replace ( target, ( source, _ ) ) =
                    abstractTerm (Var (depth + source)) target
            in
            List.foldl replace (Term.shiftAbove 0 depth term) (List.indexedMap Tuple.pair previous)

        collect index subject ( i, ( n, q, ty ) ) previous =
            let
                full =
                    Term.shiftAbove 0 (i + 1) ty

                depends =
                    List.any (\j -> K.occursVar j full) (index :: subject :: List.map Tuple.first previous)
            in
            if i /= subject && depends then
                ( i, ( q, n, bind previous full ) ) :: previous

            else
                previous

        quantify index subject =
            let
                previous =
                    List.take index ctx.locals |> List.indexedMap Tuple.pair |> List.foldr (collect index subject) []

                ordered =
                    List.reverse previous
            in
            ( Eliminate.wrap Pi (List.map Tuple.second ordered) (bind previous goal)
            , List.map (\( i, ( _, name, _ ) ) -> ( i, name )) ordered
            )
    in
    case ( split.indices, split.major ) of
        ( [], Var subject ) ->
            quantify subject subject

        ( [ App (Global "Succ") (Var index) ], Var subject ) ->
            quantify index subject

        _ ->
            ( goal, [] )


{-| Bounded finite-domain decision procedure (`decide`):
Automatically introduces leading finite-domain binders (Bool, finite enums,
closed records/tuples of finite types), case-splits exhaustively within a
leaf budget shared by all child cases, and closes every leaf with kernel-checked
`refl`, `contradiction`, or `Triv`.
-}
runDecide : Int -> K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
runDecide budget env ctx goalTy =
    if budget <= 0 then
        Err ("decide: finite search exceeded the budget of " ++ String.fromInt ctx.proofFuel ++ " cases. Increase --proof-fuel or split the goal.")

    else
        Result.map2 Tuple.pair (normalizeTerm env ctx goalTy) (normalizedLocals env ctx)
            |> Result.andThen (decideNormal budget env ctx)


decideNormal : Int -> K.VerifiedEnv -> ElabCtx -> ( Term, List ( Int, String, Term ) ) -> Result String Term
decideNormal budget env ctx ( normGoal, locals ) =
    case runRefl env ctx normGoal of
        Ok pf ->
            Ok pf

        Err _ ->
            case contradictionWith env ctx normGoal locals of
                Ok pf ->
                    Ok pf

                Err _ ->
                    case normGoal of
                        Pi q name dom cod ->
                            let
                                freshName =
                                    if name == "_" then
                                        "_d" ++ String.fromInt (List.length ctx.locals)

                                    else
                                        name

                                nextCtx =
                                    Elab.extendElabCtx freshName q dom ctx
                            in
                            runDecide budget env nextCtx cod
                                |> Result.map (\body -> Lam q freshName dom body)

                        _ ->
                            -- Find a finite non-recursive variable in `ctx` that occurs in `normGoal` to case-split on!
                            case findSplittableFiniteVar env locals normGoal of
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
                                        Err ("decide: finite search exceeded the budget of " ++ String.fromInt ctx.proofFuel ++ " cases. Increase --proof-fuel or split the goal.")

                                    else
                                        let
                                            split =
                                                Eliminate.plan env cand.indDecl cand.paramTerms (Var cand.varIdx) LProp normGoal

                                            buildFiniteMinor ctor =
                                                buildInductionMinor env { ctx | decisionBudget = subBudget } split ctor (Just { ctorName = ctor.name, binders = [], tactics = [ TDecide ] }) False
                                        in
                                        traverseResult buildFiniteMinor cand.indDecl.ctors
                                            |> Result.map (Eliminate.finish split)


type alias FiniteSplitCandidate =
    { varIdx : Int
    , varName : String
    , indDecl : K.IndDecl
    , paramTerms : List Term
    , varTy : Term
    }


findSplittableFiniteVar : K.VerifiedEnv -> List ( Int, String, Term ) -> Term -> Maybe FiniteSplitCandidate
findSplittableFiniteVar env locals goalTerm =
    let
        go rem =
            case rem of
                [] ->
                    Nothing

                ( i, name, ty ) :: rest ->
                    if not (K.occursVar i goalTerm) then
                        go rest

                    else
                        let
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
                                            go rest

                                    Nothing ->
                                        go rest

                            _ ->
                                go rest
    in
    go locals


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


{-| Match a constructor field against the other induction subjects. For
example the subject "List (Tree a)" supplies the list lemma in a Node
branch. The application and each inferred index are checked again with
the enclosing proof. A direct recursive field still uses the recursor's
own hypothesis.
-}
type Child
    = Direct
    | Related Term Term


childHypotheses : ElabCtx -> Eliminate.Plan -> List Eliminate.Binder -> Int -> List Child
childHypotheses ctx split fields count =
    let
        depth =
            List.length ctx.locals + count

        specialize field ty candidate =
            let
                call args =
                    let
                        supplied =
                            args ++ [ field ]

                        head =
                            Var (depth - candidate.level - 1)
                    in
                    Related (Term.substitute 0 supplied candidate.result)
                        (List.foldl (\arg fn -> App fn arg) head supplied)
            in
            inferArguments candidate.parameters candidate.subject ty
                |> Maybe.map call

        child i ( _, _, ty ) =
            if K.isDirectRecArgWithParams split.family ty /= Nothing then
                Just Direct

            else
                let
                    field =
                        Var (count - 1 - i)

                    actual =
                        Term.shiftAbove 0 (count - i) ty
                in
                List.filterMap (specialize field actual) ctx.motives |> List.head
    in
    List.indexedMap child fields |> List.filterMap identity


freshNames : ElabCtx -> List String -> List String
freshNames ctx hints =
    let
        choose used base n =
            let
                candidate =
                    if n == 0 then
                        base

                    else
                        base ++ String.fromInt n
            in
            if Set.member candidate used then
                choose used base (n + 1)

            else
                candidate

        fresh hint ( used, names ) =
            let
                base =
                    case String.uncons hint of
                        Just ( c, _ ) ->
                            if Char.isLower c && String.all (\x -> Char.isAlphaNum x || x == '_') hint then
                                hint

                            else
                                "arg"

                        Nothing ->
                            "arg"

                name =
                    choose used base 0
            in
            ( Set.insert name used, name :: names )

        occupied =
            Set.fromList (List.map (\( name, _, _ ) -> name) ctx.locals)
    in
    List.foldl fresh ( occupied, [] ) hints |> Tuple.second |> List.reverse


branchNames : ElabCtx -> List Eliminate.Binder -> Int -> List String
branchNames ctx fields count =
    freshNames ctx (List.map (\( _, name, _ ) -> name) fields ++ List.repeat count "ih")


inductionHelp : ElabCtx -> String -> Eliminate.Plan -> String -> String
inductionHelp ctx subject split problem =
    let
        arm ctor =
            let
                { fields, hypotheses, assumptions } =
                    Eliminate.branch split ctor

                count =
                    List.length fields + List.length hypotheses + List.length assumptions

                args =
                    branchNames ctx fields (List.length (childHypotheses ctx split fields count))

                name =
                    Names.valueSpelling ctx.names ctor.name
            in
            "        case " ++ String.join " " (name :: args) ++ " -> ?step"
    in
    problem
        ++ "\n\nYou can fill in these cases:\n\n    by\n        induction "
        ++ subject
        ++ "\n"
        ++ String.join "\n" (List.map arm split.family.ctors)


{-| Do not substitute a term that merely prints like the target. In
particular, the induction hypothesis may still contain a motive applied
to a field. Conversion checks that application in the extended context.
-}
localEvidence : K.VerifiedEnv -> ElabCtx -> Term -> Maybe Term
localEvidence env ctx goal =
    let
        find remaining =
            case remaining of
                [] ->
                    Nothing

                ( proof, ty ) :: more ->
                    if Eliminate.sameTerm ty goal || K.compareInCtx ctx.proofFuel env ctx.locals ty goal == Ok () then
                        Just proof

                    else
                        find more
    in
    find (Facts.locals ctx)


{-| Try one application of congruence at the exposed outer constructor.
This keeps a blocked recursive call intact for the induction hypothesis.
-}
congruent : K.VerifiedEnv -> ElabCtx -> Term -> Maybe Term
congruent env ctx goal =
    let
        congruence carrier left right =
            case ( left, right ) of
                ( App fn x, App other y ) ->
                    if K.compareInCtx ctx.proofFuel env ctx.locals fn other == Ok () then
                        let
                            use domain =
                                let
                                    equality =
                                        App (App (App (Global (Elab.instanceName env ctx "Eq" [ domain ])) domain) x) y
                                in
                                localEvidence env ctx equality
                                    |> Maybe.map (buildCongProof env ctx domain carrier fn x y)
                        in
                        Elab.inferCoreInElabCtx env ctx x |> Result.toMaybe |> Maybe.andThen use

                    else
                        Nothing

                _ ->
                    Nothing

        -- A common definition can expose the same function on two
        -- different input types, as in the lengths of two cons cells.
        -- Stop before unfolding that function into its own eliminator.
        openShared left right =
            case ( K.unrollApp left, K.unrollApp right ) of
                ( ( Global name, _ ), ( Global other, _ ) ) ->
                    if name == other && K.lookupDef name env /= Nothing then
                        K.simplifyInCtx ctx.proofFuel (Set.singleton name) env ctx.locals goal
                            |> Result.toMaybe
                            |> Maybe.andThen extractEq
                            |> Maybe.andThen (\( ty, x, y ) -> congruence ty x y)

                    else
                        Nothing

                _ ->
                    Nothing
    in
    case extractEq goal of
        Just ( carrier, left, right ) ->
            case congruence carrier left right of
                Just proof ->
                    Just proof

                Nothing ->
                    case openShared left right of
                        Just proof ->
                            Just proof

                        Nothing ->
                            Maybe.map2 (congruence carrier)
                                (expose env ctx left |> Result.toMaybe)
                                (expose env ctx right |> Result.toMaybe)
                                |> Maybe.andThen identity

        Nothing ->
            Nothing


introductions : ElabCtx -> Term -> Auto.Branch
introductions ctx goal =
    let
        ( binders, body ) =
            Eliminate.telescope goal

        names =
            freshNames ctx (List.map (\( _, n, _ ) -> n) binders)

        named =
            List.map2 (\n ( q, _, ty ) -> ( q, n, ty )) names binders

        inner =
            List.foldl (\( q, n, ty ) -> Elab.extendElabCtx n q ty) ctx named
    in
    { context = inner, goal = body, wrap = Eliminate.wrap Lam named }


{-| Leave symbolic integer comparisons to the checked arithmetic
solver. Keep the usual normalization for explicit simp and decide.
-}
searchNormal : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
searchNormal env ctx goal =
    if Linear.signedGoal goal then
        -- A comparison can already be decided after a case split
        -- on the sign. Expose just its head, keeping unknown digits
        -- out of the normalizer.
        case goal of
            App (App eq left) right ->
                Result.map2 (\a b -> App (App eq a) b)
                    (expose env ctx left)
                    (expose env ctx right)

            _ ->
                Ok goal

    else
        normalizeTerm env ctx goal


searchContradiction : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
searchContradiction env ctx goal =
    localTypes (searchNormal env ctx) ctx |> Result.andThen (contradictionWith env ctx goal)


close : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
close env inner body =
    case localEvidence env inner body of
        Just proof ->
            Ok proof

        Nothing ->
            case runRefl env inner body of
                Ok proof ->
                    Ok proof

                Err _ ->
                    case congruent env inner body of
                        Just proof ->
                            Ok proof

                        Nothing ->
                            runSimp (searchNormal env inner) env inner body [] []


{-| Only a completely armless induction asks for inference. Keep the
first unsolved case for the diagnostic and share the remaining budget.
-}
inferCases : K.VerifiedEnv -> ElabCtx -> Eliminate.Plan -> Result String Term
inferCases env ctx split =
    let
        loop budget pending proofs =
            case pending of
                [] ->
                    Ok (Eliminate.finish split (List.reverse proofs))

                ctor :: more ->
                    let
                        solve branch =
                            solveWith budget env branch.context branch.goal
                                |> Result.map (Tuple.mapSecond branch.wrap)
                    in
                    case prepareMinor ctx split ctor Nothing True |> Result.andThen solve of
                        Err reason ->
                            Err ("I could not finish the " ++ Names.valueSpelling ctx.names ctor.name ++ " case.\n" ++ reason)

                        Ok ( remaining, proof ) ->
                            loop remaining more (proof :: proofs)
    in
    loop ctx.searchSteps split.family.ctors []


buildInductionMinor :
    K.VerifiedEnv
    -> ElabCtx
    -> Eliminate.Plan
    -> K.CtorDecl
    -> Maybe CaseArm
    -> Bool
    -> Result String Term
buildInductionMinor env ctx split ctor selected withIH =
    let
        solve prepared =
            let
                missing guards =
                    case guards of
                        [] ->
                            Err ("induction/cases: missing 'case " ++ Names.local ctor.name ++ " -> ...' arm")

                        ( _, n, _ ) :: rest ->
                            case runDiscriminate env prepared.context prepared.goal n of
                                Ok proof ->
                                    Ok proof

                                Err _ ->
                                    missing rest

                result =
                    case selected of
                        Just arm ->
                            runInCtx env prepared.context prepared.goal arm.tactics

                        Nothing ->
                            missing (Eliminate.branch split ctor).assumptions
            in
            Result.map prepared.wrap result
    in
    prepareMinor ctx split ctor (Just (Maybe.map .binders selected |> Maybe.withDefault [])) withIH
        |> Result.andThen solve


prepareMinor : ElabCtx -> Eliminate.Plan -> K.CtorDecl -> Maybe (List String) -> Bool -> Result String Auto.Branch
prepareMinor ctx split ctor written withIH =
    let
        { fields, hypotheses, assumptions, target } =
            Eliminate.branch split ctor

        names =
            case written of
                Just bindersFromSource ->
                    bindersFromSource

                Nothing ->
                    branchNames ctx fields (List.length children)

        visible =
            List.length (List.filter (\( q, _, _ ) -> q /= QZero) fields)

        count =
            List.length fields + List.length hypotheses + List.length assumptions

        -- A written branch that only names the usual hypotheses keeps
        -- its meaning when a neighbouring proof also forms a group.
        directOnly =
            case written of
                Just supplied ->
                    List.length supplied <= visible + List.length hypotheses

                Nothing ->
                    False

        children =
            if not withIH then
                []

            else if List.isEmpty ctx.motives || directOnly then
                List.repeat (List.length hypotheses) Direct

            else
                childHypotheses ctx split fields count

        omitErased =
            List.length names == visible + List.length children

        nameField i ( q, _, ty ) ( rest, rev ) =
            let
                anon =
                    ( q, "$arg" ++ String.fromInt i, ty )
            in
            case rest of
                name :: more ->
                    if omitErased && q == QZero then
                        ( rest, anon :: rev )

                    else
                        ( more, ( q, name, ty ) :: rev )

                [] ->
                    ( [], anon :: rev )

        ( remaining, reversed ) =
            List.indexedMap Tuple.pair fields
                |> List.foldl (\( i, entry ) -> nameField i entry) ( names, [] )

        named i child =
            ( Term.listGet i remaining |> Maybe.withDefault ("$ih" ++ String.fromInt i), child )

        steps =
            List.indexedMap named children

        direct =
            List.filterMap
                (\( n, child ) ->
                    case child of
                        Direct ->
                            Just n

                        Related _ _ ->
                            Nothing
                )
                steps

        nameHypothesis i ( q, _, ty ) =
            ( q, Term.listGet i direct |> Maybe.withDefault ("$ih" ++ String.fromInt i), ty )

        binders =
            List.reverse reversed ++ List.indexedMap nameHypothesis hypotheses ++ assumptions

        extended =
            List.foldl (\( q, n, ty ) -> Elab.extendElabCtx n q ty) { ctx | motives = [] } binders

        -- Related families supply ordinary checked local bindings.
        -- The recursor keeps the exact telescope produced by Eliminate.
        introduce inner offset rest wrap =
            case rest of
                [] ->
                    { context = inner, goal = Term.shiftAbove 0 offset target, wrap = wrap }

                ( _, Direct ) :: more ->
                    introduce inner offset more wrap

                ( n, Related ty proof ) :: more ->
                    let
                        domain =
                            Term.shiftAbove 0 offset ty

                        bind =
                            Let n domain (Term.shiftAbove 0 offset proof)
                    in
                    introduce (Elab.extendElabCtx n QMany domain inner) (offset + 1) more (bind >> wrap)
    in
    if List.length remaining > List.length children then
        Err ("Too many names in the " ++ Names.local ctor.name ++ " branch.")

    else if hasDupStrings (List.filter ((/=) "_") names) then
        Err ("Duplicate name in the " ++ Names.local ctor.name ++ " branch.")

    else
        Ok (introduce extended 0 steps (Eliminate.wrap Lam binders))


runDiscriminate : K.VerifiedEnv -> ElabCtx -> Term -> String -> Result String Term
runDiscriminate env ctx goalTy hypName =
    case findInCtx hypName ctx of
        Nothing ->
            Err ("discriminate: hypothesis '" ++ hypName ++ "' not found")

        Just ( hypIdx, hypTy ) ->
            normalizeTerm env ctx hypTy
                |> Result.andThen (discriminateUsing env ctx goalTy hypName hypIdx)


distinctConstructors : String -> String -> K.IndDecl -> Maybe K.IndDecl
distinctConstructors left right family =
    let
        member name =
            List.any (\ctor -> ctor.name == name) family.ctors
    in
    if member left && member right then
        Just family

    else
        Nothing


discriminateUsing : K.VerifiedEnv -> ElabCtx -> Term -> String -> Int -> Term -> Result String Term
discriminateUsing env ctx goalTy hypName hypIdx normHypTy =
    case extractEq normHypTy of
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
                        case K.lookupInd indName env |> Maybe.andThen (distinctConstructors c1 c2) of
                            Nothing ->
                                Err "discriminate: both sides must start with constructors of the same type"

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
                                                        ( q, "_d" ++ String.fromInt fIdx, Term.substitute fIdx (List.map (Term.shiftAbove 0 2) paramTerms) rawTy )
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
                                                (App (App (App (Global (Elab.instanceName env ctx "Eq" [ eqTy ])) (Elab.shiftCore 0 1 eqTy)) (Elab.shiftCore 0 1 lhs)) (Var 0))
                                                discrApp
                                            )

                                    emptyProof =
                                        Rec
                                            { indName = Elab.instanceName env ctx "Eq" [ eqTy ]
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
            normalizeTerm env ctx hypTy
                |> Result.andThen (injectUsing env ctx goalTy hypName newNames rest hypIdx)


injectUsing : K.VerifiedEnv -> ElabCtx -> Term -> String -> List String -> List Tactic -> Int -> Term -> Result String Term
injectUsing env ctx goalTy hypName newNames rest hypIdx normHypTy =
    case extractEq normHypTy of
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
                                                            buildCongProof env ctx eqTy fieldTy projFn lhs rhs (Var hypIdx)

                                                        eqFieldTy =
                                                            App (App (App (Global (Elab.instanceName env ctx "Eq" [ fieldTy ])) fieldTy) uVal) vVal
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
                            ( q, "_p" ++ String.fromInt fIdx, Term.substitute fIdx (List.map (Term.shiftAbove 0 1) paramTerms) rawTy )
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


buildSymProof : K.VerifiedEnv -> ElabCtx -> Term -> Term -> Term -> Term -> Term
buildSymProof env ctx tyA x y eqProof =
    Rec
        { indName = Elab.instanceName env ctx "Eq" [ tyA ]
        , motiveLevel = LProp
        , params = [ tyA, x ]
        , motive =
            Lam QZero "_y" tyA
                (Lam QZero "_h"
                    (App (App (App (Global (Elab.instanceName env ctx "Eq" [ tyA ])) (Elab.shiftCore 0 1 tyA)) (Elab.shiftCore 0 1 x)) (Var 0))
                    (App (App (App (Global (Elab.instanceName env ctx "Eq" [ tyA ])) (Elab.shiftCore 0 2 tyA)) (Var 1)) (Elab.shiftCore 0 2 x))
                )
        , minors = [ App (App (Global (Elab.instanceName env ctx "Refl" [ tyA ])) tyA) x ]
        , indices = [ y ]
        , major = eqProof
        }


buildCongProof : K.VerifiedEnv -> ElabCtx -> Term -> Term -> Term -> Term -> Term -> Term -> Term
buildCongProof env ctx tyA tyB fn x y eqProof =
    let
        fx =
            App fn x
    in
    Rec
        { indName = Elab.instanceName env ctx "Eq" [ tyA ]
        , motiveLevel = LProp
        , params = [ tyA, x ]
        , motive =
            Lam QZero "_y" tyA
                (Lam QZero "_h"
                    (App (App (App (Global (Elab.instanceName env ctx "Eq" [ tyA ])) (Elab.shiftCore 0 1 tyA)) (Elab.shiftCore 0 1 x)) (Var 0))
                    (App (App (App (Global (Elab.instanceName env ctx "Eq" [ tyB ])) (Elab.shiftCore 0 2 tyB)) (Elab.shiftCore 0 2 fx)) (App (Elab.shiftCore 0 2 fn) (Var 1)))
                )
        , minors = [ App (App (Global (Elab.instanceName env ctx "Refl" [ tyB ])) tyB) fx ]
        , indices = [ y ]
        , major = eqProof
        }



-- ====== TERM NORMALIZATION & ABSTRACTION FOR REWRITE ======


reductionError : ElabCtx -> KernelError -> String
reductionError ctx error =
    case error of
        OutOfFuel ->
            "Tactic reduction exhausted its budget of " ++ String.fromInt ctx.proofFuel ++ ". Use simp [name] to open fewer definitions or increase --proof-fuel."

        _ ->
            K.errorToString error


normalizeTerm : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
normalizeTerm env ctx term =
    K.normalizeInCtx ctx.proofFuel env ctx.locals term |> Result.mapError (reductionError ctx)


expose : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
expose env ctx term =
    K.exposeInCtx ctx.proofFuel env ctx.locals term |> Result.mapError (reductionError ctx)


normalizedLocals : K.VerifiedEnv -> ElabCtx -> Result String (List ( Int, String, Term ))
normalizedLocals env ctx =
    localTypes (normalizeTerm env ctx) ctx


localTypes : (Term -> Result String Term) -> ElabCtx -> Result String (List ( Int, String, Term ))
localTypes normalize ctx =
    ctx.locals
        |> List.take (List.length ctx.locals - ctx.jointBinders)
        |> List.indexedMap
            (\i ( name, _, ty ) ->
                normalize (Elab.shiftCore 0 (i + 1) ty)
                    |> Result.map (\norm -> ( i, name, norm ))
            )
        |> List.foldr (Result.map2 (::)) (Ok [])


-- ====== HELPERS ======


extractEq : Term -> Maybe ( Term, Term, Term )
extractEq term =
    case term of
        App (App (App (Global name) ty) lhs) rhs ->
            if Sorts.base name == "Eq" then
                Just ( ty, lhs, rhs )

            else
                Nothing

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
    go ctx.locals 0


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


traverseResult : (a -> Result e b) -> List a -> Result e (List b)
traverseResult f xs =
    let
        loop remaining rev =
            case remaining of
                [] ->
                    Ok (List.reverse rev)

                x :: rest ->
                    case f x of
                        Ok y ->
                            loop rest (y :: rev)

                        Err error ->
                            Err error
    in
    loop xs []

module FormElm.Joint exposing (Group, check, select)

{-| Infer joint induction from adjacent theorem signatures. The constructor
fields determine the dependencies, including specialized containers. The
group is abstracted over ordinary local hypotheses while constructing the
proofs. No provisional global is exposed to the elaborator.
-}

import FormElm.Elab as Elab exposing (ElabCtx, Motive)
import FormElm.Eliminate as Eliminate
import FormElm.Kernel as K
import FormElm.Kernel.Term as Term exposing (Level(..), Quantity(..), Term(..))
import FormElm.Signature as Signature
import FormElm.Surface as S exposing (Tactic(..))
import FormElm.Tactic as Tactic
import Set


type alias Goal =
    { name : String
    , ty : Term
    , script : List Tactic
    , motive : Motive
    , fields : List Term
    }


type alias Group =
    { names : List String, goals : List Goal }


subject : List String -> List Tactic -> Maybe Int
subject names tactics =
    case tactics of
        (TAt _ tactic) :: rest ->
            subject names (tactic :: rest)

        (TIntro introduced) :: rest ->
            subject (names ++ introduced) rest

        [ TInduction target _ ] ->
            if List.head (List.reverse names) == Just target then
                Just (List.length names - 1)

            else
                Nothing

        _ ->
            Nothing


{-| A branch can supply all arguments before the subject by matching
its type. Arguments after it stay quantified in the hypothesis.
-}
candidate : K.VerifiedEnv -> ElabCtx -> Int -> S.Decl -> Maybe Goal
candidate env ctx level decl =
    case decl of
        S.TheoremDecl { name, ty, proof } ->
            case proof of
                S.TacticProof script ->
                    subject [] script
                        |> Maybe.andThen (\index -> prepare env ctx level name ty index script)

                S.TermProof _ ->
                    Nothing

        _ ->
            Nothing


prepare : K.VerifiedEnv -> ElabCtx -> Int -> String -> S.STerm -> Int -> List Tactic -> Maybe Goal
prepare env ctx level name ty explicit script =
    let
        build ( hidden, signature ) =
            let
                index =
                    List.length hidden + explicit

                ( binders, body ) =
                    Eliminate.telescope signature

                result =
                    Eliminate.wrap Pi (List.drop (index + 1) binders) body

                goal ( _, _, domain ) =
                    fieldsOf env domain
                        |> Maybe.map
                            (\fields ->
                                { name = name
                                , ty = signature
                                , script = TIntro hidden :: script
                                , motive = Motive level index domain result
                                , fields = fields
                                }
                            )
            in
            if K.sortInCtx env ctx.locals signature == Ok LProp then
                Term.listGet index binders |> Maybe.andThen goal

            else
                Nothing
    in
    Elab.elabSignature env ctx Signature.Theorem ty |> Result.toMaybe |> Maybe.andThen build


fieldsOf : K.VerifiedEnv -> Term -> Maybe (List Term)
fieldsOf env domain =
    case K.unrollApp domain of
        ( Global key, args ) ->
            let
                specialize family =
                    let
                        params =
                            List.take (List.length family.params) args

                        field i ( _, _, ty ) =
                            Term.substitute i params ty
                    in
                    List.concatMap (\ctor -> List.indexedMap field ctor.args) family.ctors
            in
            K.lookupInd key env |> Maybe.map specialize

        _ ->
            Nothing


select : K.VerifiedEnv -> ElabCtx -> List S.Decl -> Maybe Group
select env ctx declarations =
    let
        gather index rev rest =
            case rest of
                [] ->
                    List.reverse rev

                decl :: more ->
                    case candidate env ctx index decl of
                        Just goal ->
                            if List.any (\other -> Eliminate.sameTerm goal.motive.subject other.motive.subject) rev then
                                List.reverse rev

                            else
                                gather (index + 1) (goal :: rev) more

                        Nothing ->
                            List.reverse rev

        edge left right =
            left.name
                /= right.name
                && List.any (\ty -> Tactic.inferArguments right.motive.parameters right.motive.subject ty /= Nothing) left.fields

        component first goals =
            let
                visit connected seen pending =
                    case pending of
                        [] ->
                            seen

                        current :: rest ->
                            if Set.member current.name seen then
                                visit connected seen rest

                            else
                                visit connected (Set.insert current.name seen) (List.filter (connected current) goals ++ rest)

                reach direction =
                    visit direction Set.empty [ first ]

                both =
                    Set.intersect (reach edge) (reach (\x y -> edge y x))

                members =
                    List.take (Set.size both) goals
            in
            if Set.size both > 1 && List.all (\g -> Set.member g.name both) members then
                Just (Group (List.map .name members) members)

            else
                Nothing
    in
    case gather (List.length ctx.locals) [] declarations of
        (first :: _ :: _) as goals ->
            component first goals

        _ ->
            Nothing


check : (String -> String) -> K.VerifiedEnv -> ElabCtx -> Group -> Result String K.VerifiedEnv
check key env ctx group =
    let
        local =
            List.foldl (\g -> Elab.extendElabCtx g.name QZero g.ty) ctx group.goals

        references =
            List.map (Global << key) group.names

        build goal previous =
            let
                companions =
                    group.goals |> List.filter (\other -> other.name /= goal.name) |> List.map .motive

                close proof rest =
                    ( key goal.name, goal.ty, Term.substitute 0 references proof ) :: rest
            in
            previous
                |> Result.andThen
                    (\rev ->
                        Tactic.runInCtx env { local | motives = companions } goal.ty goal.script
                            |> Result.mapError (\err -> "theorem " ++ goal.name ++ " proof error: " ++ err)
                            |> Result.map (\proof -> close proof rev)
                    )
    in
    List.foldl build (Ok []) group.goals
        |> Result.map List.reverse
        |> Result.andThen
            (\proofs ->
                K.checkJointTheorems env proofs
                    |> Result.mapError (\err -> "theorem " ++ String.join ", " group.names ++ " kernel rejected: " ++ K.errorToString err)
            )

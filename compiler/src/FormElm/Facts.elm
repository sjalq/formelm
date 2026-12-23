module FormElm.Facts exposing (Fact, Index, earlier, evidence, locals, rewrites)

{-| Candidates for proof search. An index is only a filter. Matching and
the kernel still check the entire type, including universe arguments.
-}

import Dict exposing (Dict)
import FormElm.Elab exposing (ElabCtx)
import FormElm.Eliminate as Eliminate
import FormElm.Kernel as K
import FormElm.Kernel.Term as Term exposing (Term(..))
import FormElm.Names as Names
import FormElm.Sort as Sorts
import Set


type alias Fact =
    ( Term, Term )


type Index
    = Index (Dict String (List Fact)) (Dict String (List Fact))


{-| Joint proofs bind provisional signatures outside the local context.
Only the hypotheses constructed for actual children are available.
-}
locals : ElabCtx -> List Fact
locals ctx =
    ctx.locals
        |> List.take (List.length ctx.locals - ctx.jointBinders)
        |> List.indexedMap (\i ( _, _, ty ) -> ( Var i, Term.shiftAbove 0 (i + 1) ty ))


head : Term -> Maybe String
head term =
    case term of
        App f _ ->
            head f

        Global name ->
            Just name

        _ ->
            Nothing


{-| Scope knows the public keys behind aliases and qualified imports.
The checked environment contains only completed theorems. Intersecting
the two also excludes later declarations of the current module.
-}
earlier : K.VerifiedEnv -> ElabCtx -> Index
earlier env ctx =
    let
        visible =
            Dict.values ctx.names.values |> List.filterMap Result.toMaybe |> Set.fromList

        insert term fact dict =
            case head term of
                Just key ->
                    Dict.update key (\old -> Just (fact :: Maybe.withDefault [] old)) dict

                Nothing ->
                    dict

        add ( name, ty ) ((Index proofs rules) as index) =
            if Set.member name visible || Names.resolve ctx.names False name == Ok name then
                case K.lookupTheorem name env of
                    Nothing ->
                        index

                    Just _ ->
                        let
                            result =
                                Tuple.second (Eliminate.telescope ty)

                            fact =
                                ( Global name, ty )

                            next =
                                case result of
                                    App (App (App (Global eq) _) left) _ ->
                                        if Sorts.base eq == "Eq" then
                                            insert left fact rules

                                        else
                                            rules

                                    _ ->
                                        rules
                        in
                        Index (insert result fact proofs) next

            else
                index
    in
    List.foldr add (Index Dict.empty Dict.empty) (K.listTheorems env)


evidence : Index -> Term -> List Fact
evidence (Index proofs _) term =
    head term |> Maybe.andThen (\key -> Dict.get key proofs) |> Maybe.withDefault []


rewrites : Index -> List Term -> List Fact
rewrites (Index _ rules) terms =
    terms
        |> List.filterMap head
        |> Set.fromList
        |> Set.toList
        |> List.concatMap (\key -> Dict.get key rules |> Maybe.withDefault [])

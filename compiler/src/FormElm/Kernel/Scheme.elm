module FormElm.Kernel.Scheme exposing (Bounds, closed, declare, resolve)

{-| A declaration binds its own level variables, in order of first
appearance in the signature. An instance substitutes a vector of caller
levels in one pass. No ambient level variable is visible in a global.

For each parameter remember the largest offset needed to check the
declaration, including its proof and any earlier declarations it uses.
A call must leave enough room below the implementation's level limit.

-}

import Dict exposing (Dict)
import FormElm.Integer exposing (Digits(..))
import FormElm.Kernel.Term as Term exposing (Level(..), Term(..))
import FormElm.Levels as Levels
import FormElm.Sort as Sorts
import FormElm.Universe as Universe exposing (Normal(..))


type alias Bounds =
    Dict String (List Int)


type alias Uses =
    Dict Int Int


note : Int -> Level -> Uses -> Uses
note cost level uses =
    case level of
        LSymbolic (Form _ slots) ->
            let
                step i slot =
                    case slot of
                        Nothing ->
                            identity

                        Just d ->
                            let
                                required =
                                    Sorts.number d + cost
                            in
                            Dict.update i (Maybe.withDefault 0 >> max required >> Just)
            in
            List.foldl (<|) uses (List.indexedMap step slots)

        _ ->
            uses


reference : Bounds -> String -> Uses -> Uses
reference bounds name uses =
    case Sorts.instance name of
        Just i ->
            List.foldl (note 1) uses i.levels

        Nothing ->
            case Sorts.specialization name of
                Just ( member, levels ) ->
                    let
                        costs =
                            Dict.get member bounds |> Maybe.withDefault (List.map (always 1) levels)
                    in
                    List.foldl (<|) uses (List.map2 note costs levels)

                Nothing ->
                    uses


collect : Bounds -> Term -> Uses -> Uses
collect bounds term uses =
    let
        visit =
            collect bounds
    in
    case term of
        Var _ ->
            uses

        Global name ->
            reference bounds name uses

        Sort level ->
            note 1 level uses

        App f x ->
            uses |> visit f |> visit x

        Lam _ _ domain body ->
            uses |> visit domain |> visit body

        Pi _ _ domain body ->
            uses |> visit domain |> visit body

        Let _ ty value body ->
            uses |> visit ty |> visit value |> visit body

        Rec r ->
            uses
                |> reference bounds r.indName
                |> note 1 r.motiveLevel
                |> visit r.motive
                |> visit r.major
                |> (\acc -> List.foldl visit acc (r.params ++ r.minors ++ r.indices))

        QuotType a r ->
            uses |> visit a |> visit r

        QuotMk a r x ->
            uses |> visit a |> visit r |> visit x

        QuotLift a r b f h q ->
            uses |> visit a |> visit r |> visit b |> visit f |> visit h |> visit q

        QuotSound a r x y proof ->
            uses |> visit a |> visit r |> visit x |> visit y |> visit proof


closed : Term -> Bool
closed term =
    Dict.isEmpty (collect Dict.empty term Dict.empty)


declare : Bounds -> String -> Term -> Term -> Result String Bounds
declare bounds name ty body =
    let
        signature =
            collect bounds ty Dict.empty

        all =
            collect bounds body signature

        arity =
            Dict.size signature
    in
    if Dict.keys signature /= List.range 0 (arity - 1) then
        Err ("Unused universe parameter in the signature of " ++ name ++ ".")

    else if Dict.size all /= arity then
        Err ("A universe variable escapes the signature of " ++ name ++ ".")

    else if arity == 0 then
        Ok bounds

    else if List.any ((<=) Levels.limit) (Dict.values all) then
        Err ("The universe parameters of " ++ name ++ " have no legal instance.")

    else
        Ok (Dict.insert name (Dict.values all) bounds)


instantiate : List Normal -> Term -> Term
instantiate arguments term =
    let
        sub level =
            case level of
                LSymbolic form ->
                    Sorts.fromNormal (Universe.substitute arguments form)

                _ ->
                    level

        rename global =
            case Sorts.instance global of
                Just i ->
                    Sorts.key i.member (List.map sub i.levels)

                Nothing ->
                    case Sorts.specialization global of
                        Just ( name, levels ) ->
                            Sorts.specialize name (List.map sub levels)

                        Nothing ->
                            global

        visit =
            instantiate arguments
    in
    case term of
        Sort level ->
            Sort (sub level)

        Global name ->
            Global (rename name)

        Rec r ->
            Term.mapChildren visit
                visit
                (Rec { r | indName = rename r.indName, motiveLevel = sub r.motiveLevel })

        _ ->
            Term.mapChildren visit visit term


{-| An ordinary Elm reference specializes all universes to zero.
Use the plain name for that instance only.
-}
resolve : Bounds -> String -> Maybe ( String, Term -> Term )
resolve bounds name =
    case Sorts.specialization name of
        Nothing ->
            case Dict.get name bounds of
                Nothing ->
                    Just ( name, identity )

                Just costs ->
                    Just ( name, instantiate (List.repeat (List.length costs) (Form One [])) )

        Just ( member, arguments ) ->
            let
                enough cost (Form base _) =
                    Sorts.number base + cost < Levels.limit

                values =
                    List.filterMap Sorts.normal arguments
            in
            case Dict.get member bounds of
                Just costs ->
                    if List.length costs == List.length values && List.all identity (List.map2 enough costs values) then
                        Just ( member, instantiate values )

                    else
                        Nothing

                Nothing ->
                    Nothing

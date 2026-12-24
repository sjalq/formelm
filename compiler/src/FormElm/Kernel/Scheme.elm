module FormElm.Kernel.Scheme exposing (Bounds, closed, collection, declare, readServices, resolve, services)

{-| A declaration binds its own level variables, in order of first
appearance in the signature. An instance substitutes a vector of caller
levels in one pass. No ambient level variable is visible in a global.

For each parameter remember the largest offset needed to check the
declaration, including its proof and any earlier declarations it uses.
A call must leave enough room below the implementation's level limit.

-}

import Dict exposing (Dict)
import FormElm.Kernel.NameIndex exposing (route)
import FormElm.Kernel.NameTable as Table exposing (Table)
import FormElm.Kernel.SchemeRead as SchemeRead
import FormElm.Kernel.SchemeWrite as SchemeWrite
import FormElm.Kernel.Term as Term exposing (Level(..), Term(..))
import FormElm.Kernel.TheoremStore as Store
import FormElm.Levels as Levels
import FormElm.Sort as Sorts
import FormElm.Universe as Universe exposing (Normal(..))


type alias Bounds =
    Table (List Int)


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
                            Table.get route member bounds |> Maybe.withDefault (List.map (always 1) levels)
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
    Dict.isEmpty (collect Table.Empty term Dict.empty)


collection : Store.Collection Uses
collection =
    { empty = Dict.empty
    , collect = collect
    , size = Dict.size
    , dense = \uses arity -> Dict.keys uses == List.range 0 (arity - 1)
    , excessive = List.any ((<=) Levels.limit)
    , values = Dict.values
    }


services : SchemeWrite.Services Bounds Uses
services =
    Store.scheme route collection


declare : Bounds -> String -> Term -> Term -> Result String Bounds
declare =
    SchemeWrite.declare services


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


readServices : SchemeRead.Services
readServices =
    { specialization = Sorts.specialization
    , normal = Sorts.normal
    , enough = \cost (Form base _) -> Sorts.number base + cost < Levels.limit
    , instantiate = instantiate
    }


{-| An ordinary Elm reference specializes all universes to zero.
Use the plain name for that instance only.
-}
resolve : Bounds -> String -> Maybe ( String, Term -> Term )
resolve =
    SchemeRead.resolve readServices (Table.get route)

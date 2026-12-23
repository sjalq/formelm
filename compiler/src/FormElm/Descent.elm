module FormElm.Descent exposing (Call, Origin(..), check, child, common)

{-| Size-change termination on checked argument positions.

For a call from f to g, entry j describes the value passed as g's
argument j relative to the inputs of f. Composition follows these
origins back along a path. Only constructor fields establish strict
descent. Every repeatable (idempotent) cycle needs a strictly descending
diagonal. A finite number of functions and argument positions makes
the closure finite.

-}

import Dict exposing (Dict)
import Set exposing (Set)


type Origin
    = Unknown
    | Same Int
    | Smaller Int


type alias Call =
    { caller : String, callee : String, arguments : List Origin }


child : Origin -> Origin
child origin =
    case origin of
        Unknown ->
            Unknown

        Same i ->
            Smaller i

        Smaller _ ->
            origin


common : Origin -> Origin -> Origin
common left right =
    if left == right then
        left

    else if child left == right then
        left

    else if left == child right then
        right

    else
        Unknown


compose : Call -> Call -> Call
compose first second =
    let
        source i =
            List.drop i first.arguments |> List.head |> Maybe.withDefault Unknown

        follow origin =
            case origin of
                Unknown ->
                    Unknown

                Same i ->
                    source i

                Smaller i ->
                    child (source i)
    in
    Call first.caller second.callee (List.map follow second.arguments)


decreases : Call -> List Int
decreases call =
    List.indexedMap
        (\i arg ->
            if arg == Smaller i then
                Just i

            else
                Nothing
        )
        call.arguments
        |> List.filterMap identity


type alias Closure =
    { paths : Dict ( String, String ) (List Call)
    , guards : Dict String (Set Int)
    }


check : List Call -> Result String (Dict String (List Int))
check calls =
    let
        prepend edge origin acc =
            if edge.caller == origin.callee then
                compose origin edge :: acc

            else
                acc

        loop pending known =
            case pending of
                [] ->
                    Ok (Dict.map (\_ -> Set.toList) known.guards)

                path :: rest ->
                    let
                        key =
                            ( path.caller, path.callee )

                        seen =
                            Dict.get key known.paths |> Maybe.withDefault []
                    in
                    if List.member path seen then
                        loop rest known

                    else
                        let
                            remember guards =
                                { paths = Dict.insert key (path :: seen) known.paths
                                , guards = guards
                                }

                            more =
                                List.foldl (\edge -> prepend edge path) rest calls
                        in
                        if path.caller == path.callee && compose path path == path then
                            case decreases path of
                                [] ->
                                    Err ("No argument gets smaller around a recursive cycle through '" ++ path.caller ++ "'.")

                                positions ->
                                    let
                                        add guard =
                                            Set.union (Set.fromList positions) (Maybe.withDefault Set.empty guard)
                                    in
                                    loop more (remember (Dict.update path.caller (Just << add) known.guards))

                        else
                            loop more (remember known.guards)
    in
    loop calls (Closure Dict.empty Dict.empty)

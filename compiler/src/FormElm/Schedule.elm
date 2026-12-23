module FormElm.Schedule exposing (Graph, callers, defer, empty, fromReferences, names, pending)

{-| Staging for modules with Elm helpers, checked definitions and their
Elm callers. Use the canonicalizer's real free-variable edges. The graph
never supplies a definition to either the solver or the kernel.
-}

import Compiler.Core.Annotation as A
import Compiler.IR.Source as Src
import Dict exposing (Dict)
import FormElm.Surface as S
import Set exposing (Set)


type Graph
    = Graph (Set String) (Dict String (List String))


empty : Graph
empty =
    Graph Set.empty Dict.empty


names : S.Module -> List String
names surface =
    List.filterMap
        (\decl ->
            case decl of
                S.DepDefDecl d ->
                    Just d.name

                _ ->
                    Nothing
        )
        surface.decls


fromReferences : List String -> Dict String (List String) -> Graph
fromReferences definitions refs =
    let
        reverse caller deps acc =
            List.foldl
                (\dep -> Dict.update dep (Maybe.withDefault [] >> (::) caller >> Just))
                acc
                deps
    in
    Graph (Set.fromList definitions) (Dict.foldl reverse Dict.empty refs)


pending : Graph -> List String -> Set String
pending (Graph definitions uses) available =
    let
        visit queue seen =
            case queue of
                [] ->
                    seen

                n :: rest ->
                    let
                        more =
                            Dict.get n uses
                                |> Maybe.withDefault []
                                |> List.filter (\m -> not (Set.member m seen))
                    in
                    visit (more ++ rest) (List.foldl Set.insert seen more)
    in
    visit (Set.toList (Set.diff definitions (Set.fromList available))) Set.empty


callers : Graph -> Set String
callers graph =
    pending graph []


defer : Set String -> Src.Module -> Src.Module
defer delayed ((Src.Module data) as modul) =
    if Set.isEmpty delayed then
        modul

    else
        let
            keep (A.At _ (Src.Value v)) =
                not (Set.member (A.toValue (Src.c1Value v.name)) delayed)

            (A.At region _) =
                data.exports
        in
        Src.Module
            { data
                | values = List.filter keep data.values
                , exports = A.At region (Src.Open [] [])
            }

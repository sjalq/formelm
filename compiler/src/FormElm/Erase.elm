module FormElm.Erase exposing (header)

{-| Remove proof names at the positions given by the Elm parser. Preserve
line numbers. The verifier parses the result again before canonicalization
so the builder and the proof checker consume the same runtime program.
-}

import Compiler.Core.Annotation as A
import Compiler.IR.Source as Src
import Dict exposing (Dict)
import FormElm.Names as Names
import FormElm.Surface as S
import Set exposing (Set)


type alias Change =
    { start : A.Position, end : A.Position, text : String }


header : Dict String Names.Interface -> List String -> S.Module -> Src.Module -> String -> Result String String
header dependencies emitted surface (Src.Module data) source =
    let
        reserved =
            Set.fromList (Names.proofNames surface)

        proofs =
            Set.diff reserved (Set.fromList emitted)

        values =
            List.map (\(A.At _ (Src.Value v)) -> Src.c1Value v.name |> (\(A.At _ n) -> n)) data.values |> Set.fromList

        (A.At _ exports) =
            data.exports

        ( exportChange, suffix ) =
            case filterList proofs exports of
                Just ( start, end, [] ) ->
                    -- An Elm module needs at least one export. A private
                    -- implementation must stay private in the erased file.
                    let
                        fresh name =
                            if Set.member name values || Set.member name reserved then
                                fresh (name ++ "_")

                            else
                                name

                        stub =
                            fresh "formelmInterface__"
                    in
                    ( [ Change start end (stub ++ ")") ], "\n" ++ stub ++ " : ()\n" ++ stub ++ " = ()\n" )

                Just ( start, end, rest ) ->
                    ( [ Change start end (render rest) ], "" )

                Nothing ->
                    ( [], "" )

        changeImport (Src.Import ( _, A.At (A.Region nameStart _) name ) alias ( _, exposed )) =
            let
                hidden =
                    Dict.get name dependencies |> Maybe.map .proofOnly |> Maybe.withDefault Set.empty
            in
            case filterList hidden exposed of
                Just ( _, end, [] ) ->
                    Just (Change nameStart end (name ++ (Maybe.map (Src.c2Value >> (++) " as ") alias |> Maybe.withDefault "")))

                Just ( start, end, rest ) ->
                    Just (Change start end (render rest))

                Nothing ->
                    Nothing

        changes =
            exportChange ++ List.filterMap changeImport data.imports
    in
    case Set.toList (Set.intersect values reserved) of
        n :: _ ->
            Err ("Duplicate declaration '" ++ n ++ "' in Elm and FormElm")

        [] ->
            Ok (List.foldr applyChange source changes ++ suffix)


filterList : Set String -> Src.Exposing -> Maybe ( A.Position, A.Position, List Src.Exposed )
filterList hidden exposed =
    case exposed of
        Src.Open _ _ ->
            Nothing

        Src.Explicit (A.At (A.Region start end) items) ->
            let
                keep item =
                    case item of
                        Src.Lower (A.At _ n) ->
                            not (Set.member n hidden)

                        _ ->
                            True

                kept =
                    List.map Src.c2Value items |> List.filter keep
            in
            if List.length kept == List.length items then
                Nothing

            else
                Just ( start, end, kept )


render : List Src.Exposed -> String
render items =
    let
        print item =
            case item of
                Src.Lower (A.At _ n) ->
                    n

                Src.Upper (A.At _ n) ( _, Src.Public _ ) ->
                    n ++ "(..)"

                Src.Upper (A.At _ n) _ ->
                    n

                Src.Operator _ op ->
                    "(" ++ op ++ ")"
    in
    String.join ", " (List.map print items) ++ ")"


applyChange : Change -> String -> String
applyChange { start, end, text } source =
    let
        (A.Position first col) =
            start

        (A.Position last after) =
            end

        lines =
            String.lines source

        line i =
            List.drop (i - 1) lines |> List.head |> Maybe.withDefault "" |> String.toList

        replacement =
            String.fromList (List.take (col - 1) (line first))
                ++ text
                ++ String.fromList (List.drop (after - 1) (line last))
    in
    String.join "\n" (List.take (first - 1) lines ++ [ replacement ] ++ List.repeat (last - first) "" ++ List.drop last lines)

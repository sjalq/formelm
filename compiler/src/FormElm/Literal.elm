module FormElm.Literal exposing (Value(..), holes, splitSteps, take)

{-| Reuse Elm's escape and layout rules even where a proof adds its own
tokens. Keep literal spelling while scanning a signature, a comment or a
tactic, and retain the parsed value when building a term.
-}

import Compiler.Lexer.Primitives as P
import Compiler.Parse.String as Elm


type Value
    = Character String
    | Text String


type alias Token =
    { value : Value
    , raw : String
    , after : List Char
    }


take : List Char -> Maybe Token
take chars =
    let
        missing _ _ =
            ()

        invalid _ _ _ =
            ()

        read (P.Parser parser) =
            let
                src =
                    String.fromList chars
            in
            case parser (P.State { src = src, pos = 0, end = String.length src, indent = 0, row = 1, col = 1 }) of
                P.Cok value (P.State next) ->
                    Just (Token value (String.left next.pos src) (String.toList (String.dropLeft next.pos src)))

                _ ->
                    Nothing
    in
    case chars of
        '"' :: _ ->
            read (Elm.string missing invalid |> P.map (Tuple.first >> Text))

        '\'' :: _ ->
            read (Elm.character missing invalid |> P.map Character)

        _ ->
            Nothing


holes : String -> String -> String
holes prefix str =
    String.join prefix (splitOutside '?' str)


splitSteps : String -> List String
splitSteps =
    splitOutside ';'


splitOutside : Char -> String -> List String
splitOutside delimiter text =
    let
        finish rev =
            String.fromList (List.reverse rev)

        go chars part rev =
            case chars of
                [] ->
                    List.reverse (finish part :: rev)

                c :: rest ->
                    if c == delimiter then
                        go rest [] (finish part :: rev)

                    else
                        case take chars of
                            Just token ->
                                go token.after (List.reverse (String.toList token.raw) ++ part) rev

                            Nothing ->
                                go rest (c :: part) rev
    in
    go (String.toList text) [] []

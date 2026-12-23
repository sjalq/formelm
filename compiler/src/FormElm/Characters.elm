module FormElm.Characters exposing (character, encode, render, split, string, units, value)

{-| The Elm parser retains escapes. Use the compiler's own decoded
code points so different spellings of the same character agree in the
kernel, in patterns and in projected source.
-}

import Compiler.IR.Source.StringLiteral as Source
import FormElm.Kernel.Term exposing (Term(..))
import FormElm.Literal exposing (Value(..))
import FormElm.Machine as Machine
import Hex


string : String
string =
    "formelm/standard:FormElm.Text:type:Text"


character : String
character =
    "formelm/standard:FormElm.Text:type:Letter"


split : String
split =
    "elm/core:String:value:split"


value : String -> String
value name =
    "formelm/standard:FormElm.Text:value:" ++ name


scalar : Int -> Bool
scalar n =
    n >= 0 && n <= 0x0010FFFF && (n < 0xD800 || n > 0xDFFF)


letter : Int -> Result String Term
letter n =
    if scalar n then
        Machine.encode n |> Result.map (App (Global (value "Letter")))

    else
        Err "Use a Unicode scalar value. An isolated surrogate cannot represent an Elm character."


encode : Value -> Result String Term
encode input =
    case input of
        Character raw ->
            case Source.codePoints raw of
                [ n ] ->
                    letter n

                _ ->
                    Err "A character literal contains exactly one Unicode scalar value."

        Text raw ->
            let
                cons n result =
                    Result.map2 (App << App (App (Global "Cons") (Global character))) (letter n) result
            in
            List.foldr cons (Ok (App (Global "Nil") (Global character))) (Source.codePoints raw)
                |> Result.map (App (Global (value "Text")))


decodeLetter : Term -> Maybe Int
decodeLetter term =
    case term of
        App (Global name) n ->
            if name == value "Letter" then
                Machine.literal n

            else
                Nothing

        _ ->
            Nothing


units : Term -> Maybe Int
units term =
    let
        count xs n =
            case xs of
                App (Global "Nil") _ ->
                    Just n

                App (App (App (Global "Cons") _) c) rest ->
                    case decodeLetter c of
                        Just point ->
                            count rest
                                (if point <= 0xFFFF then
                                    n + 1

                                 else
                                    n + 2
                                )

                        Nothing ->
                            Nothing

                _ ->
                    Nothing
    in
    case term of
        App (Global key) letters ->
            if key == value "Text" then
                count letters 0

            else
                Nothing

        _ ->
            Nothing


render : Term -> Maybe String
render term =
    let
        escaped n =
            if not (scalar n) then
                Nothing

            else if n < 32 || n > 126 then
                Just ("\\u{" ++ String.padLeft 4 '0' (String.toUpper (Hex.toString n)) ++ "}")

            else
                case Char.fromCode n of
                    '"' ->
                        Just "\\\""

                    '\'' ->
                        Just "\\'"

                    '\\' ->
                        Just "\\\\"

                    c ->
                        Just (String.fromChar c)

        text xs rev =
            case xs of
                App (Global "Nil") (Global item) ->
                    if item == character then
                        Just ("\"" ++ String.concat (List.reverse rev) ++ "\"")

                    else
                        Nothing

                App (App (App (Global "Cons") (Global item)) c) rest ->
                    case ( item == character, decodeLetter c |> Maybe.andThen escaped ) of
                        ( True, Just chunk ) ->
                            text rest (chunk :: rev)

                        _ ->
                            Nothing

                _ ->
                    Nothing
    in
    case term of
        App (Global name) letters ->
            if name == value "Text" then
                text letters []

            else
                decodeLetter term
                    |> Maybe.andThen escaped
                    |> Maybe.map (\s -> "'" ++ s ++ "'")

        _ ->
            Nothing

module FormElm.Machine exposing (binary, count, encode, fromWhole, literal, spelling, tipe, value, whole)

{-| Give Elm integers a checked, ordinary inductive representation.
Only a literal crosses the boundary as data. All the operations below
refer to checked definitions loaded from FormElm.Integer and FormElm.Count.
-}

import FormElm.Integer exposing (Digits(..), Whole(..))
import FormElm.Kernel.Term exposing (Term(..))
import FormElm.Portable as Portable


tipe : String
tipe =
    "formelm/standard:FormElm.Integer:type:Whole"


value : String -> String
value name =
    "formelm/standard:FormElm.Integer:value:" ++ name


count : String -> String
count name =
    "formelm/standard:FormElm.Count:value:" ++ name


encode : Int -> Result String Term
encode n =
    case Portable.fromInt n of
        Nothing ->
            Err "This integer is outside the exact Elm range (-9007199254740991 to 9007199254740991)."

        Just number ->
            Ok (fromWhole number)


fromWhole : Whole -> Term
fromWhole number =
    case number of
        ZeroInt ->
            Global (value "ZeroInt")

        Positive bits ->
            App (Global (value "Positive")) (encodeBits bits)

        Negative bits ->
            App (Global (value "Negative")) (encodeBits bits)


encodeBits : Digits -> Term
encodeBits bits =
    case bits of
        One ->
            Global (value "One")

        Even rest ->
            App (Global (value "Even")) (encodeBits rest)

        Odd rest ->
            App (Global (value "Odd")) (encodeBits rest)


literal : Term -> Maybe Int
literal term =
    whole term |> Maybe.andThen Portable.toInt


whole : Term -> Maybe Whole
whole term =
    case term of
        Global name ->
            if name == value "ZeroInt" then
                Just ZeroInt

            else
                Nothing

        App (Global name) bits ->
            if name == value "Positive" then
                decodeBits bits |> Maybe.map Positive

            else if name == value "Negative" then
                decodeBits bits |> Maybe.map Negative

            else
                Nothing

        _ ->
            Nothing


decodeBits : Term -> Maybe Digits
decodeBits term =
    case term of
        Global key ->
            if key == value "One" then
                Just One

            else
                Nothing

        App (Global key) rest ->
            if key == value "Even" then
                Maybe.map Even (decodeBits rest)

            else if key == value "Odd" then
                Maybe.map Odd (decodeBits rest)

            else
                Nothing

        _ ->
            Nothing


binary : String -> Term -> Term -> Result String Term
binary op x y =
    let
        apply name left right =
            Ok (App (App (Global (value name)) left) right)
    in
    case op of
        "*" ->
            Ok (App (App (Global (count "multiply")) x) y)

        "+" ->
            apply "add" x y

        "-" ->
            apply "subtract" x y

        "<" ->
            apply "below" x y

        "<=" ->
            apply "noGreater" x y

        ">" ->
            apply "below" y x

        ">=" ->
            apply "noGreater" y x

        "==" ->
            apply "equal" x y

        _ ->
            Err ("Unknown integer operator '" ++ op ++ "'.")


spelling : String -> Maybe String
spelling key =
    if key == count "multiply" then
        Just "(*)"

    else if key == value "add" then
        Just "(+)"

    else if key == value "subtract" then
        Just "(-)"

    else if key == value "below" then
        Just "(<)"

    else if key == value "noGreater" then
        Just "(<=)"

    else if key == value "equal" then
        Just "(==)"

    else
        Nothing

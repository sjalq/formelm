module FormElm.Portable exposing (decimal, fromInt, limit, toInt)

{-| The integers with magnitude at most 2^53 - 1 have an exact portable
representation. Inputs, intermediate results and outputs must all fit.
The proof model itself has no such bound.
-}

import FormElm.Integer exposing (Digits(..), Whole(..))


limit : Int
limit =
    9007199254740991


{-| Read an unsigned decimal token. Subtract the code of '0' before
adding to the accumulator. Adding the raw character code first can round
even the last digit of 9007199254740991 on a JavaScript host.
-}
decimal : String -> Maybe Int
decimal token =
    if String.isEmpty token || String.length token > 16 || (String.startsWith "0" token && token /= "0") then
        Nothing

    else if String.all Char.isDigit token then
        let
            n =
                String.foldl (\c acc -> 10 * acc + (Char.toCode c - Char.toCode '0')) 0 token
        in
        if n <= limit then
            Just n

        else
            Nothing

    else
        Nothing


fromInt : Int -> Maybe Whole
fromInt n =
    if n < -limit || n > limit then
        Nothing

    else if n < 0 then
        Just (Negative (digits -n))

    else if n == 0 then
        Just ZeroInt

    else
        Just (Positive (digits n))


digits : Int -> Digits
digits n =
    if n == 1 then
        One

    else
        let
            -- Elm's JS integer division truncates to 32 bits. Halving
            -- an exact positive binary integer is exact before flooring.
            half =
                floor (toFloat n / 2)
        in
        if n == 2 * half then
            Even (digits half)

        else
            Odd (digits half)


toInt : Whole -> Maybe Int
toInt value =
    case value of
        ZeroInt ->
            Just 0

        Positive bits ->
            magnitude bits

        Negative bits ->
            Maybe.map negate (magnitude bits)


magnitude : Digits -> Maybe Int
magnitude bits =
    let
        extend low prefix =
            case prefix of
                Nothing ->
                    Nothing

                Just n ->
                    if n > 4503599627370495 then
                        Nothing

                    else
                        Just (n * 2 + low)
    in
    case bits of
        One ->
            Just 1

        Even prior ->
            extend 0 (magnitude prior)

        Odd prior ->
            extend 1 (magnitude prior)

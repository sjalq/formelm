module FormElm.Count exposing
    ( after
    , appendDigit
    , digit
    , drop
    , indexedFrom
    , indexedMap
    , isDigit
    , length
    , multiply
    , range
    , scale
    , take
    , toInt
    , twoBlocks
    , unsigned
    )

{-| Whole numbers for Elm list positions, ranges and decimal places.
Executable code must establish the portable bounds before conversion.
-}

import FormElm.Integer as Int exposing (Digits(..), Whole(..))
import FormElm.Sequence as Seq
import FormElm.Text as Text exposing (Letter, Text)


length : List a -> Whole
length xs =
    case xs of
        [] ->
            ZeroInt

        _ :: rest ->
            Int.next (length rest)


take : Whole -> List a -> List a
take n xs =
    case xs of
        [] ->
            []

        x :: rest ->
            if Int.positive n then
                x :: take (Int.previous n) rest

            else
                []


drop : Whole -> List a -> List a
drop n xs =
    case xs of
        [] ->
            []

        _ :: rest ->
            if Int.positive n then
                drop (Int.previous n) rest

            else
                xs


indexedFrom : Whole -> (Whole -> a -> b) -> List a -> List b
indexedFrom i f xs =
    case xs of
        [] ->
            []

        x :: rest ->
            f i x :: indexedFrom (Int.next i) f rest


indexedMap : (Whole -> a -> b) -> List a -> List b
indexedMap f xs =
    indexedFrom ZeroInt f xs



-- Build an interval by doubling a smaller block. Recursion follows
-- the digits of the distance, including when the start is negative.


twoBlocks : Digits -> List Whole -> List Whole
twoBlocks width block =
    Seq.append block (Seq.map (Int.add (Positive width)) block)


after : Whole -> Digits -> List Whole
after lo width =
    case width of
        One ->
            [ Int.next lo ]

        Even half ->
            twoBlocks half (after lo half)

        Odd half ->
            let
                start =
                    Int.next lo
            in
            start :: twoBlocks half (after start half)


range : Whole -> Whole -> List Whole
range lo hi =
    case Int.subtract hi lo of
        Negative _ ->
            []

        ZeroInt ->
            [ lo ]

        Positive width ->
            lo :: after lo width


scale : Digits -> Whole -> Whole
scale k n =
    case k of
        One ->
            n

        Even half ->
            Int.double (scale half n)

        Odd half ->
            Int.add n (Int.double (scale half n))


multiply : Whole -> Whole -> Whole
multiply m n =
    case m of
        ZeroInt ->
            ZeroInt

        Positive k ->
            scale k n

        Negative k ->
            Int.negate (scale k n)


digit : Letter -> Whole
digit c =
    Int.subtract (Text.code c) Text.asciiZero


isDigit : Letter -> Bool
isDigit c =
    let
        d =
            digit c
    in
    not (Int.negative d) && Int.below d Text.ten


appendDigit : Letter -> Maybe Whole -> Maybe Whole
appendDigit c prior =
    case prior of
        Nothing ->
            Nothing

        Just n ->
            if isDigit c then
                Just (Int.add (multiply Text.ten n) (digit c))

            else
                Nothing


unsigned : List Letter -> Maybe Whole
unsigned digits =
    case digits of
        [] ->
            Nothing

        _ :: _ ->
            Seq.foldl appendDigit (Just ZeroInt) digits


toInt : Text -> Maybe Whole
toInt text =
    case Text.toList text of
        [] ->
            Nothing

        first :: rest ->
            let
                -- Relative to '0', '-' is three places earlier
                -- and '+' is five places earlier in ASCII.
                sign =
                    digit first
            in
            if Int.equal sign (Negative (Odd One)) then
                Seq.maybeMap Int.negate (unsigned rest)

            else if Int.equal sign (Negative (Odd (Even One))) then
                unsigned rest

            else
                unsigned (first :: rest)

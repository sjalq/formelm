module FormElm.Text exposing
    ( Letter(..)
    , Text(..)
    , all
    , any
    , append
    , asciiZero
    , code
    , concat
    , cons
    , count
    , decimal
    , endsWith
    , equal
    , equalLetters
    , foldl
    , foldr
    , fromChar
    , fromInt
    , fromList
    , isEmpty
    , join
    , length
    , map
    , one
    , parts
    , prefix
    , render
    , reverse
    , same
    , splitOn
    , startsWith
    , supplementary
    , ten
    , timesSixteen
    , toList
    , twice
    , uncons
    )

{-| Model each string as a list of Unicode scalars. Letter operations
work on code points. Length counts UTF-16 units as Elm does.
-}

import FormElm.Integer as Int exposing (Digits(..), Whole(..))
import FormElm.Sequence as Seq


type Letter
    = Letter Whole


type Text
    = Text (List Letter)


code : Letter -> Whole
code (Letter point) =
    point


equalLetters : Letter -> Letter -> Bool
equalLetters a b =
    Int.equal (code a) (code b)


same : List Letter -> List Letter -> Bool
same xs ys =
    case xs of
        [] ->
            Seq.isEmpty ys

        x :: rest ->
            case ys of
                [] ->
                    False

                y :: others ->
                    equalLetters x y && same rest others


equal : Text -> Text -> Bool
equal (Text xs) (Text ys) =
    same xs ys


prefix : List Letter -> List Letter -> Bool
prefix xs ys =
    case xs of
        [] ->
            True

        x :: rest ->
            case ys of
                [] ->
                    False

                y :: others ->
                    equalLetters x y && prefix rest others


startsWith : Text -> Text -> Bool
startsWith (Text xs) (Text ys) =
    prefix xs ys


endsWith : Text -> Text -> Bool
endsWith (Text xs) (Text ys) =
    prefix (Seq.reverse xs) (Seq.reverse ys)


isEmpty : Text -> Bool
isEmpty (Text xs) =
    Seq.isEmpty xs


fromChar : Letter -> Text
fromChar c =
    Text [ c ]


fromList : List Letter -> Text
fromList xs =
    Text xs


toList : Text -> List Letter
toList (Text xs) =
    xs


cons : Letter -> Text -> Text
cons c (Text xs) =
    Text (c :: xs)


uncons : Text -> Maybe ( Letter, Text )
uncons (Text xs) =
    case xs of
        [] ->
            Nothing

        c :: rest ->
            Just ( c, Text rest )


append : Text -> Text -> Text
append (Text xs) (Text ys) =
    Text (Seq.append xs ys)


reverse : Text -> Text
reverse (Text xs) =
    Text (Seq.reverse xs)


concat : List Text -> Text
concat texts =
    Seq.foldr append (Text []) texts


join : Text -> List Text -> Text
join separator texts =
    case texts of
        [] ->
            Text []

        first :: rest ->
            append first (Seq.foldr (\item acc -> append separator (append item acc)) (Text []) rest)


map : (Letter -> Letter) -> Text -> Text
map f (Text xs) =
    Text (Seq.map f xs)


all : (Letter -> Bool) -> Text -> Bool
all test (Text xs) =
    Seq.all test xs


any : (Letter -> Bool) -> Text -> Bool
any test (Text xs) =
    Seq.any test xs


foldl : (Letter -> a -> a) -> a -> Text -> a
foldl f initial (Text xs) =
    Seq.foldl f initial xs


foldr : (Letter -> a -> a) -> a -> Text -> a
foldr f initial (Text xs) =
    Seq.foldr f initial xs


timesSixteen : Whole -> Whole
timesSixteen x =
    Int.double (Int.double (Int.double (Int.double x)))


supplementary : Whole
supplementary =
    timesSixteen (timesSixteen (timesSixteen (timesSixteen (Positive One))))


count : Letter -> Whole -> Whole
count c total =
    if Int.below (code c) supplementary then
        Int.next total

    else
        Int.next (Int.next total)


length : Text -> Whole
length text =
    foldl count ZeroInt text


parts : Letter -> List Letter -> ( Text, List Text )
parts separator xs =
    case xs of
        [] ->
            ( Text [], [] )

        x :: rest ->
            let
                suffix =
                    parts separator rest
            in
            if equalLetters x separator then
                ( Text [], Tuple.first suffix :: Tuple.second suffix )

            else
                ( cons x (Tuple.first suffix), Tuple.second suffix )


splitOn : Letter -> Text -> List Text
splitOn separator (Text xs) =
    let
        pair =
            parts separator xs
    in
    Tuple.first pair :: Tuple.second pair


one : Whole
one =
    Positive One


ten : Whole
ten =
    Positive (Even (Odd (Even One)))


asciiZero : Whole
asciiZero =
    timesSixteen (Positive (Odd One))


twice : Whole -> List Whole -> List Whole
twice carry digits =
    case digits of
        [] ->
            if Int.isZero carry then
                []

            else
                [ carry ]

        x :: rest ->
            let
                n =
                    Int.add (Int.double x) carry
            in
            if Int.below n ten then
                n :: twice ZeroInt rest

            else
                Int.subtract n ten :: twice one rest


decimal : Digits -> List Whole
decimal bits =
    case bits of
        One ->
            [ one ]

        Even prior ->
            twice ZeroInt (decimal prior)

        Odd prior ->
            twice one (decimal prior)


render : Digits -> Text
render bits =
    let
        digit n =
            Letter (Int.add asciiZero n)
    in
    Text (Seq.map digit (Seq.reverse (decimal bits)))


fromInt : Whole -> Text
fromInt n =
    case n of
        ZeroInt ->
            fromChar (Letter asciiZero)

        Positive bits ->
            render bits

        Negative bits ->
            let
                minus =
                    Int.subtract asciiZero (Positive (Odd One))
            in
            cons (Letter minus) (render bits)

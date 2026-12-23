module FormElm.BuiltinSources exposing (all)

{-| The build embeds these ordinary Elm modules in dependency order.
For plain Elm builds refresh the baseline in src-version with the same
file from the build tree's version directory.
-}


all : List String
all =
    [ """module FormElm.Integer exposing
    ( Digits(..)
    , Whole(..)
    , add
    , below
    , decrement
    , difference
    , double
    , equal
    , increment
    , isZero
    , maximum
    , minimum
    , negative
    , negate
    , next
    , noGreater
    , positive
    , previous
    , subtract
    , sum
    , twiceLessOne
    )

{-| Signed integers for proofs. One is the leading bit. Each constructor
adds a less significant bit, so there are no leading zeroes and there
is only one zero. Operations use structural recursion on digits.
-}


type Digits
    = One
    | Even Digits
    | Odd Digits


type Whole
    = ZeroInt
    | Positive Digits
    | Negative Digits


increment : Digits -> Digits
increment x =
    case x of
        One ->
            Even One

        Even n ->
            Odd n

        Odd n ->
            Even (increment n)


twiceLessOne : Digits -> Digits
twiceLessOne x =
    case x of
        One ->
            One

        Even n ->
            Odd (twiceLessOne n)

        Odd n ->
            Odd (Even n)


decrement : Digits -> Whole
decrement x =
    case x of
        One ->
            ZeroInt

        Even n ->
            Positive (twiceLessOne n)

        Odd n ->
            Positive (Even n)


double : Whole -> Whole
double x =
    case x of
        ZeroInt ->
            ZeroInt

        Positive n ->
            Positive (Even n)

        Negative n ->
            Negative (Even n)


negate : Whole -> Whole
negate x =
    case x of
        ZeroInt ->
            ZeroInt

        Positive n ->
            Negative n

        Negative n ->
            Positive n


next : Whole -> Whole
next x =
    case x of
        ZeroInt ->
            Positive One

        Positive n ->
            Positive (increment n)

        Negative n ->
            negate (decrement n)


previous : Whole -> Whole
previous x =
    negate (next (negate x))


sum : Digits -> Digits -> Digits
sum x y =
    case x of
        One ->
            increment y

        Even a ->
            case y of
                One ->
                    Odd a

                Even b ->
                    Even (sum a b)

                Odd b ->
                    Odd (sum a b)

        Odd a ->
            case y of
                One ->
                    Even (increment a)

                Even b ->
                    Odd (sum a b)

                Odd b ->
                    Even (increment (sum a b))


difference : Digits -> Digits -> Whole
difference x y =
    case x of
        One ->
            negate (decrement y)

        Even a ->
            case y of
                One ->
                    Positive (twiceLessOne a)

                Even b ->
                    double (difference a b)

                Odd b ->
                    previous (double (difference a b))

        Odd a ->
            case y of
                One ->
                    Positive (Even a)

                Even b ->
                    next (double (difference a b))

                Odd b ->
                    double (difference a b)


add : Whole -> Whole -> Whole
add x y =
    case x of
        ZeroInt ->
            y

        Positive a ->
            case y of
                ZeroInt ->
                    x

                Positive b ->
                    Positive (sum a b)

                Negative b ->
                    difference a b

        Negative a ->
            case y of
                ZeroInt ->
                    x

                Positive b ->
                    difference b a

                Negative b ->
                    Negative (sum a b)


subtract : Whole -> Whole -> Whole
subtract x y =
    add x (negate y)


positive : Whole -> Bool
positive x =
    case x of
        Positive _ ->
            True

        _ ->
            False


negative : Whole -> Bool
negative x =
    case x of
        Negative _ ->
            True

        _ ->
            False


isZero : Whole -> Bool
isZero x =
    case x of
        ZeroInt ->
            True

        _ ->
            False


equal : Whole -> Whole -> Bool
equal x y =
    isZero (subtract x y)


below : Whole -> Whole -> Bool
below x y =
    negative (subtract x y)


noGreater : Whole -> Whole -> Bool
noGreater x y =
    not (positive (subtract x y))


maximum : Whole -> Whole -> Whole
maximum x y =
    if below x y then
        y

    else
        x


minimum : Whole -> Whole -> Whole
minimum x y =
    if below x y then
        x

    else
        y
"""
    , """module FormElm.Sequence exposing
    ( all
    , any
    , append
    , concat
    , concatMap
    , filter
    , filterMap
    , foldl
    , foldr
    , fromMaybe
    , head
    , isEmpty
    , map
    , map2
    , maybeDefault
    , maybeMap
    , maybeMap2
    , maybeThen
    , resultDefault
    , resultMap
    , resultMap2
    , resultMap3
    , resultMapError
    , resultThen
    , reverse
    , tail
    , toMaybe
    )

{-| Structural operations for the checked List, Maybe and Result models.
Argument order, short circuiting and the first error agree with elm/core.
-}


isEmpty : List a -> Bool
isEmpty xs =
    case xs of
        [] ->
            True

        _ ->
            False


head : List a -> Maybe a
head xs =
    case xs of
        [] ->
            Nothing

        x :: _ ->
            Just x


tail : List a -> Maybe (List a)
tail xs =
    case xs of
        [] ->
            Nothing

        _ :: rest ->
            Just rest


map : (a -> b) -> List a -> List b
map f xs =
    case xs of
        [] ->
            []

        x :: rest ->
            f x :: map f rest


map2 : (a -> b -> c) -> List a -> List b -> List c
map2 f xs ys =
    case xs of
        [] ->
            []

        x :: rest ->
            case ys of
                [] ->
                    []

                y :: others ->
                    f x y :: map2 f rest others


foldl : (a -> b -> b) -> b -> List a -> b
foldl step acc xs =
    case xs of
        [] ->
            acc

        x :: rest ->
            foldl step (step x acc) rest


foldr : (a -> b -> b) -> b -> List a -> b
foldr step acc xs =
    case xs of
        [] ->
            acc

        x :: rest ->
            step x (foldr step acc rest)


append : List a -> List a -> List a
append xs ys =
    case xs of
        [] ->
            ys

        x :: rest ->
            x :: append rest ys


reverse : List a -> List a
reverse xs =
    foldl (\\x acc -> x :: acc) [] xs


filter : (a -> Bool) -> List a -> List a
filter keep xs =
    case xs of
        [] ->
            []

        x :: rest ->
            if keep x then
                x :: filter keep rest

            else
                filter keep rest


filterMap : (a -> Maybe b) -> List a -> List b
filterMap choose xs =
    case xs of
        [] ->
            []

        x :: rest ->
            case choose x of
                Nothing ->
                    filterMap choose rest

                Just y ->
                    y :: filterMap choose rest


concat : List (List a) -> List a
concat =
    foldr append []


concatMap : (a -> List b) -> List a -> List b
concatMap f xs =
    concat (map f xs)


all : (a -> Bool) -> List a -> Bool
all p xs =
    case xs of
        [] ->
            True

        x :: rest ->
            p x && all p rest


any : (a -> Bool) -> List a -> Bool
any p xs =
    case xs of
        [] ->
            False

        x :: rest ->
            p x || any p rest


maybeMap : (a -> b) -> Maybe a -> Maybe b
maybeMap f item =
    case item of
        Nothing ->
            Nothing

        Just a ->
            Just (f a)


maybeMap2 : (a -> b -> c) -> Maybe a -> Maybe b -> Maybe c
maybeMap2 f first second =
    case first of
        Nothing ->
            Nothing

        Just a ->
            maybeMap (f a) second


maybeThen : (a -> Maybe b) -> Maybe a -> Maybe b
maybeThen f item =
    case item of
        Nothing ->
            Nothing

        Just x ->
            f x


maybeDefault : a -> Maybe a -> a
maybeDefault fallback item =
    case item of
        Nothing ->
            fallback

        Just x ->
            x


resultMap : (a -> b) -> Result e a -> Result e b
resultMap f item =
    case item of
        Err e ->
            Err e

        Ok x ->
            Ok (f x)


resultMap2 : (a -> b -> c) -> Result e a -> Result e b -> Result e c
resultMap2 f first second =
    case first of
        Err e ->
            Err e

        Ok x ->
            resultMap (f x) second


resultMap3 : (a -> b -> c -> d) -> Result e a -> Result e b -> Result e c -> Result e d
resultMap3 f first second third =
    case first of
        Err e ->
            Err e

        Ok x ->
            resultMap2 (f x) second third


resultMapError : (e -> f) -> Result e a -> Result f a
resultMapError f item =
    case item of
        Err e ->
            Err (f e)

        Ok x ->
            Ok x


resultThen : (a -> Result e b) -> Result e a -> Result e b
resultThen f item =
    case item of
        Err e ->
            Err e

        Ok x ->
            f x


fromMaybe : e -> Maybe a -> Result e a
fromMaybe error item =
    case item of
        Nothing ->
            Err error

        Just x ->
            Ok x


toMaybe : Result e a -> Maybe a
toMaybe item =
    case item of
        Err _ ->
            Nothing

        Ok x ->
            Just x


resultDefault : a -> Result e a -> a
resultDefault fallback item =
    case item of
        Err _ ->
            fallback

        Ok x ->
            x
"""
    , """module FormElm.Text exposing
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
            append first (Seq.foldr (\\item acc -> append separator (append item acc)) (Text []) rest)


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
"""
    , """module FormElm.Count exposing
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
"""
    ]

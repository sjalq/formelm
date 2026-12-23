module FormElm.BuiltinSources exposing (all, linear)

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


linear : String
linear =
    """module LinearProofs exposing (..)


-- Integer arithmetic in the binary model. The proofs below use the
-- same definitions that arithmetic expressions in companions denote.


theorem carryBorrow : (d : Int.Digits) -> Int.increment (Int.twiceLessOne d) == Int.Even d
carryBorrow d =
    by
        induction d
        case Int.One -> refl
        case Int.Even n ih ->
            rewrite ih
            refl

        case Int.Odd n ih -> refl


theorem borrowCarry : (d : Int.Digits) -> Int.twiceLessOne (Int.increment d) == Int.Odd d
borrowCarry d =
    by
        induction d
        case Int.One -> refl
        case Int.Even n ih -> refl
        case Int.Odd n ih ->
            rewrite ih
            refl


theorem sumOne : (d : Int.Digits) -> Int.sum d Int.One == Int.increment d
sumOne d =
    by
        cases d
        case Int.One -> refl
        case Int.Even n -> refl
        case Int.Odd n -> refl


theorem dropCarry : (d : Int.Digits) -> Int.decrement (Int.increment d) == Int.Positive d
dropCarry d =
    by
        cases d
        case Int.One -> refl
        case Int.Even n -> refl
        case Int.Odd n ->
            rewrite borrowCarry n
            refl


theorem subtractOne : (d : Int.Digits) -> Int.difference d Int.One == Int.decrement d
subtractOne d =
    by
        cases d
        case Int.One -> refl
        case Int.Even n -> refl
        case Int.Odd n -> refl


theorem negateTwice : (x : Int) -> Int.negate (Int.negate x) == x
negateTwice x =
    by
        cases x
        case Int.ZeroInt -> refl
        case Int.Positive n -> refl
        case Int.Negative n -> refl


theorem negateDouble : (x : Int) -> Int.negate (Int.double x) == Int.double (Int.negate x)
negateDouble x =
    by
        cases x
        case Int.ZeroInt -> refl
        case Int.Positive n -> refl
        case Int.Negative n -> refl


theorem restoreDigit : (d : Int.Digits) -> Int.next (Int.decrement d) == Int.Positive d
restoreDigit d =
    by
        cases d
        case Int.One -> refl
        case Int.Even n ->
            rewrite carryBorrow n
            refl

        case Int.Odd n -> refl


theorem downUp : (x : Int) -> Int.previous (Int.next x) == x
downUp x =
    by
        cases x
        case Int.ZeroInt -> refl
        case Int.Positive n ->
            rewrite dropCarry n
            refl

        case Int.Negative n ->
            rewrite negateTwice (Int.decrement n)
            rewrite restoreDigit n
            refl


theorem upDown : (x : Int) -> Int.next (Int.previous x) == x
upDown x =
    by
        cases x
        case Int.ZeroInt -> refl
        case Int.Positive n ->
            rewrite negateTwice (Int.decrement n)
            rewrite restoreDigit n
            refl

        case Int.Negative n ->
            rewrite dropCarry n
            refl


theorem doubleNext : (x : Int) -> Int.double (Int.next x) == Int.next (Int.next (Int.double x))
doubleNext x =
    by
        cases x
        case Int.ZeroInt -> refl
        case Int.Positive n -> refl
        case Int.Negative n ->
            cases n
            case Int.One -> refl
            case Int.Even a -> refl
            case Int.Odd a -> refl


theorem beforeDouble : (x : Int) -> Int.previous (Int.double x) == Int.negate (Int.next (Int.double (Int.negate x)))
beforeDouble x =
    by
        rewrite negateDouble x
        refl


theorem differenceSwap :
    (a : Int.Digits)
    -> (b : Int.Digits)
    -> Int.difference a b == Int.negate (Int.difference b a)
differenceSwap a =
    by
        induction a
        case Int.One ->
            intro b
            cases b
            case Int.One -> refl
            case Int.Even y -> refl
            case Int.Odd y -> refl

        case Int.Even x ih ->
            intro b
            cases b
            case Int.One -> refl
            case Int.Even y ->
                rewrite negateDouble (Int.difference y x)
                rewrite ih y
                refl

            case Int.Odd y ->
                rewrite beforeDouble (Int.difference x y)
                rewrite ih y
                rewrite negateTwice (Int.difference y x)
                refl

        case Int.Odd x ih ->
            intro b
            cases b
            case Int.One -> refl
            case Int.Even y ->
                rewrite beforeDouble (Int.difference y x)
                rewrite negateTwice (Int.next (Int.double (Int.negate (Int.difference y x))))
                rewrite ih y
                refl

            case Int.Odd y ->
                rewrite negateDouble (Int.difference y x)
                rewrite ih y
                refl


theorem differenceStep :
    (a : Int.Digits)
    -> (b : Int.Digits)
    -> Int.difference (Int.increment a) b == Int.next (Int.difference a b)
differenceStep a =
    by
        induction a
        case Int.One ->
            intro b
            cases b
            case Int.One -> refl
            case Int.Even y ->
                cases y
                case Int.One -> refl
                case Int.Even n -> refl
                case Int.Odd n -> refl

            case Int.Odd y ->
                cases y
                case Int.One -> refl
                case Int.Even n -> refl
                case Int.Odd n -> refl

        case Int.Even x ih ->
            intro b
            cases b
            case Int.One ->
                rewrite carryBorrow x
                refl

            case Int.Even y -> refl
            case Int.Odd y ->
                rewrite upDown (Int.double (Int.difference x y))
                refl

        case Int.Odd x ih ->
            intro b
            cases b
            case Int.One ->
                rewrite borrowCarry x
                refl

            case Int.Even y ->
                rewrite ih y
                rewrite doubleNext (Int.difference x y)
                refl

            case Int.Odd y ->
                rewrite ih y
                rewrite doubleNext (Int.difference x y)
                rewrite downUp (Int.next (Int.double (Int.difference x y)))
                refl


theorem reverseSign : (x : Int) -> Int.negative (Int.negate x) == Int.positive x
reverseSign x =
    by
        cases x
        case Int.ZeroInt -> refl
        case Int.Positive n -> refl
        case Int.Negative n -> refl


theorem positiveStep : (x : Int) -> Int.positive (Int.next x) == not (Int.negative x)
positiveStep x =
    by
        cases x
        case Int.ZeroInt -> refl
        case Int.Positive _ -> refl
        case Int.Negative d ->
            cases d
            case Int.One -> refl
            case Int.Even _ -> refl
            case Int.Odd _ -> refl


theorem sumCommutes :
    (x : Int.Digits)
    -> (y : Int.Digits)
    -> Int.sum x y == Int.sum y x
sumCommutes x =
    by
        induction x
        case Int.One ->
            intro y
            rewrite sumOne y
            refl

        case Int.Even n ih ->
            intro y
            cases y
            case Int.One -> refl
            case Int.Even m -> rewrite ih m; refl
            case Int.Odd m -> rewrite ih m; refl

        case Int.Odd n ih ->
            intro y
            cases y
            case Int.One -> refl
            case Int.Even m -> rewrite ih m; refl
            case Int.Odd m -> rewrite ih m; refl


theorem sumStep :
    (x : Int.Digits)
    -> (y : Int.Digits)
    -> Int.sum (Int.increment x) y == Int.increment (Int.sum x y)
sumStep x =
    by
        induction x
        case Int.One ->
            intro y
            cases y
            case Int.One -> refl
            case Int.Even m -> refl
            case Int.Odd m -> refl

        case Int.Even n ih ->
            intro y
            cases y
            case Int.One -> refl
            case Int.Even m -> refl
            case Int.Odd m -> refl

        case Int.Odd n ih ->
            intro y
            cases y
            case Int.One -> refl
            case Int.Even m -> rewrite ih m; refl
            case Int.Odd m -> rewrite ih m; refl


theorem addZero : (n : Int) -> n + 0 == n
addZero n =
    by
        cases n
        case Int.ZeroInt -> refl
        case Int.Positive d -> refl
        case Int.Negative d -> refl


theorem plusOne : (n : Int) -> n + 1 == Int.next n
plusOne n =
    by
        cases n
        case Int.ZeroInt -> refl
        case Int.Positive d ->
            rewrite sumOne d
            refl

        case Int.Negative d ->
            cases d
            case Int.One -> refl
            case Int.Even k -> refl
            case Int.Odd k -> refl


theorem minusOne : (n : Int) -> n - 1 == Int.previous n
minusOne n =
    by
        cases n
        case Int.ZeroInt -> refl
        case Int.Positive d ->
            rewrite subtractOne d
            rewrite negateTwice (Int.decrement d)
            refl

        case Int.Negative d ->
            rewrite sumOne d
            refl


theorem commute : (x : Int) -> (y : Int) -> x + y == y + x
commute x y =
    by
        cases x
        case Int.ZeroInt -> rewrite addZero y; refl
        case Int.Positive a ->
            cases y
            case Int.ZeroInt -> refl
            case Int.Positive b -> rewrite sumCommutes a b; refl
            case Int.Negative b -> refl

        case Int.Negative a ->
            cases y
            case Int.ZeroInt -> refl
            case Int.Positive b -> refl
            case Int.Negative b -> rewrite sumCommutes a b; refl


theorem negateSum : (x : Int) -> (y : Int) -> Int.negate (x + y) == Int.negate x + Int.negate y
negateSum x y =
    by
        cases x
        case Int.ZeroInt -> refl
        case Int.Positive a ->
            cases y
            case Int.ZeroInt -> refl
            case Int.Positive b -> refl
            case Int.Negative b -> rewrite differenceSwap b a; refl

        case Int.Negative a ->
            cases y
            case Int.ZeroInt -> refl
            case Int.Positive b -> rewrite differenceSwap a b; refl
            case Int.Negative b -> refl


theorem cancelDigits : (d : Int.Digits) -> Int.difference d d == 0
cancelDigits d =
    by
        induction d
        case Int.One -> refl
        case Int.Even n ih -> rewrite ih; refl
        case Int.Odd n ih -> rewrite ih; refl


theorem cancel : (x : Int) -> x + Int.negate x == 0
cancel x =
    by
        cases x
        case Int.ZeroInt -> refl
        case Int.Positive d -> exact (cancelDigits d)
        case Int.Negative d -> exact (cancelDigits d)


theorem positiveAdd : (a : Int.Digits) -> (x : Int) -> Int.next (Int.Positive a) + x == Int.next (Int.Positive a + x)
positiveAdd a x =
    by
        cases x
        case Int.ZeroInt -> refl
        case Int.Positive b -> rewrite sumStep a b; refl
        case Int.Negative b -> exact (differenceStep a b)


theorem addOne : (x : Int) -> 1 + x == Int.next x
addOne x =
    by
        rewrite commute 1 x
        exact (plusOne x)


theorem positivePred :
    (d : Int.Digits)
    -> (x : Int)
    -> Int.Positive d + x == Int.next (Int.decrement d + x)
positivePred d x =
    by
        cases d
        case Int.One -> exact (addOne x)
        case Int.Even n ->
            rewrite <- carryBorrow n
            rewrite dropCarry (Int.twiceLessOne n)
            exact (positiveAdd (Int.twiceLessOne n) x)

        case Int.Odd n -> exact (positiveAdd (Int.Even n) x)


theorem invertStep : (x : Int) -> Int.next (Int.negate (Int.next x)) == Int.negate x
invertStep x =
    by
        rewrite <- negateTwice (Int.next (Int.negate (Int.next x)))
        rewrite downUp x
        refl


theorem opposite : (x : Int) -> (y : Int) -> Int.negate x + y == Int.negate (x + Int.negate y)
opposite x y =
    by
        rewrite negateSum x (Int.negate y)
        rewrite negateTwice y
        refl


theorem invertAddStep :
    (x : Int)
    -> (y : Int)
    -> (z : Int)
    -> x + Int.negate z == Int.next (y + Int.negate z)
    -> Int.negate y + z == Int.next (Int.negate x + z)
invertAddStep x y z step =
    by
        rewrite opposite x z
        rewrite opposite y z
        rewrite step
        rewrite invertStep (y + Int.negate z)
        refl


theorem addNext : (x : Int) -> (y : Int) -> Int.next x + y == Int.next (x + y)
addNext x y =
    by
        cases x
        case Int.ZeroInt -> exact (addOne y)
        case Int.Positive a -> exact (positiveAdd a y)
        case Int.Negative a ->
            exact
                invertAddStep (Int.Positive a) (Int.decrement a) y
                    (positivePred a (Int.negate y))


theorem addPrevious : (x : Int) -> (y : Int) -> Int.previous x + y == Int.previous (x + y)
addPrevious x y =
    by
        rewrite <- downUp (Int.previous x + y)
        rewrite <- addNext (Int.previous x) y
        rewrite upDown x
        refl


theorem doubleStep :
    (p : Int -> Prop)
    -> ((x : Int) -> p x -> p (Int.next x))
    -> (x : Int)
    -> p (Int.double x)
    -> p (Int.double (Int.next x))
doubleStep p step x base =
    by
        rewrite doubleNext x
        exact (step (Int.next (Int.double x)) (step (Int.double x) base))


theorem positiveInduction :
    (d : Int.Digits)
    -> (p : Int -> Prop)
    -> p 0
    -> ((x : Int) -> p x -> p (Int.next x))
    -> p (Int.Positive d)
positiveInduction d =
    by
        induction d
        case Int.One ->
            intro p base step
            exact (step 0 base)

        case Int.Even n ih ->
            intro p base step
            exact (ih (\\(t : Int) -> p (Int.double t)) base (doubleStep p step))

        case Int.Odd n ih ->
            intro p base step
            exact
                step (Int.Positive (Int.Even n))
                    (ih (\\(t : Int) -> p (Int.double t)) base (doubleStep p step))


theorem negativeStep :
    (p : Int -> Prop)
    -> ((x : Int) -> p x -> p (Int.previous x))
    -> (x : Int)
    -> p (Int.negate x)
    -> p (Int.negate (Int.next x))
negativeStep p step x base =
    by
        let
            previous : Int.previous (Int.negate x) == Int.negate (Int.next x)
            previous =
                by
                    rewrite negateTwice x
                    refl
        in
        rewrite <- previous
        exact (step (Int.negate x) base)


theorem integerInduction :
    (p : Int -> Prop)
    -> p 0
    -> ((x : Int) -> p x -> p (Int.next x))
    -> ((x : Int) -> p x -> p (Int.previous x))
    -> (x : Int)
    -> p x
integerInduction p base up down x =
    by
        cases x
        case Int.ZeroInt -> exact base
        case Int.Positive d -> exact (positiveInduction d p base up)
        case Int.Negative d ->
            exact (positiveInduction d (\\(t : Int) -> p (Int.negate t)) base (negativeStep p down))


theorem assocNext :
    (y : Int)
    -> (z : Int)
    -> (x : Int)
    -> (x + y) + z == x + (y + z)
    -> (Int.next x + y) + z == Int.next x + (y + z)
assocNext y z x known =
    by
        rewrite addNext x y
        rewrite addNext (x + y) z
        rewrite addNext x (y + z)
        rewrite known
        refl


theorem assocPrevious :
    (y : Int)
    -> (z : Int)
    -> (x : Int)
    -> (x + y) + z == x + (y + z)
    -> (Int.previous x + y) + z == Int.previous x + (y + z)
assocPrevious y z x known =
    by
        rewrite addPrevious x y
        rewrite addPrevious (x + y) z
        rewrite addPrevious x (y + z)
        rewrite known
        refl


theorem associate : (x : Int) -> (y : Int) -> (z : Int) -> (x + y) + z == x + (y + z)
associate x y z =
    by
        exact
            integerInduction (\\(n : Int) -> (n + y) + z == n + (y + z))
                (Refl Int (y + z))
                (assocNext y z)
                (assocPrevious y z)
                x


theorem exchange : (x : Int) -> (y : Int) -> (z : Int) -> x + (y + z) == y + (x + z)
exchange x y z =
    by
        rewrite <- associate x y z
        rewrite commute x y
        exact (associate y x z)


theorem clear : (x : Int) -> (y : Int) -> x + (Int.negate x + y) == y
clear x y =
    by
        rewrite <- associate x (Int.negate x) y
        rewrite cancel x
        refl


theorem clearLeft : (x : Int) -> (y : Int) -> Int.negate x + (x + y) == y
clearLeft x y =
    by
        rewrite exchange (Int.negate x) x y
        exact (clear x y)


theorem differenceZero : (x : Int) -> (y : Int) -> x - y == 0 -> x == y
differenceZero x y zero =
    by
        let
            recover : (x - y) + y == x
            recover =
                by
                    rewrite commute (x - y) y
                    rewrite commute x (Int.negate y)
                    exact (clear y x)
        in
        rewrite <- recover
        rewrite zero
        refl


-- The order operators in a companion return Elm Bool.


theorem flipTwice : (x : Bool) -> not (not x) == x
flipTwice x =
    by
        cases x
        case True -> refl
        case False -> refl


theorem negativeStepTest :
    (x : Int) -> Int.negative x == not (Int.positive (x + 1))
negativeStepTest x =
    by
        rewrite plusOne x
        rewrite positiveStep x
        rewrite flipTwice (Int.negative x)
        refl


theorem atMost : (x : Int) -> (y : Int) -> (x <= y) == (x - y <= 0)
atMost x y =
    by
        rewrite addZero (x - y)
        refl


theorem strict : (x : Int) -> (y : Int) -> (x < y) == (x - y + 1 <= 0)
strict x y =
    by
        rewrite addZero (x - y + 1)
        exact (negativeStepTest (x - y))


theorem sumBound :
    (x : Int)
    -> (y : Int)
    -> (x <= 0) == True
    -> (y <= 0) == True
    -> (x + y <= 0) == True
sumBound x y =
    by
        cases x
        case Int.ZeroInt -> intro _ known; exact known
        case Int.Positive a -> intro impossible; discriminate impossible
        case Int.Negative a ->
            cases y
            case Int.ZeroInt -> intro _ _; refl
            case Int.Positive b -> intro _ impossible; discriminate impossible
            case Int.Negative b -> intro _ _; refl


theorem tight :
    (x : Int)
    -> (x <= 0) == True
    -> (Int.negate x <= 0) == True
    -> x == 0
tight x =
    by
        cases x
        case Int.ZeroInt -> intro _ _; refl
        case Int.Positive a -> intro impossible; discriminate impossible
        case Int.Negative a -> intro _ impossible; discriminate impossible


theorem oppositeBound : (x : Int) -> not (x <= 0) == (Int.negate x + 1 <= 0)
oppositeBound x =
    by
        rewrite addZero x
        rewrite flipTwice (Int.positive x)
        rewrite <- reverseSign x
        rewrite negativeStepTest (Int.negate x)
        rewrite addZero (Int.negate x + 1)
        refl


theorem sameTest : (x : Bool) -> (y : Bool) -> x == y -> not x == not y
sameTest x y same =
    by
        cong not
        exact same


theorem falseTest : (x : Bool) -> x == False -> not x == True
falseTest x false =
    by
        rewrite false
        refl


theorem recoverFalse : (x : Bool) -> not x == True -> x == False
recoverFalse x =
    by
        cases x
        case True -> intro impossible; discriminate impossible
        case False -> intro _; refl


theorem reflectEqual : (x : Int) -> (y : Int) -> Int.equal x y == True -> x == y
reflectEqual x y known =
    by
        let
            zero : (n : Int) -> Int.isZero n == True -> n == 0
            zero n =
                by
                    cases n
                    case Int.ZeroInt -> intro _; refl
                    case Int.Positive _ -> intro impossible; discriminate impossible
                    case Int.Negative _ -> intro impossible; discriminate impossible
        in
        exact (differenceZero x y (zero (x - y) known))


theorem proveEqual : (x : Int) -> (y : Int) -> x == y -> Int.equal x y == True
proveEqual x y same =
    by
        let
            diagonal : Int.equal y y == True
            diagonal =
                by
                    rewrite cancel y
                    refl
        in
        rewrite same
        exact diagonal


-- Proof constructors used by the arithmetic tactic. All endpoints are
-- visible to the checker, even for a step obtained by computation.


theorem flip : (0 a : Type) -> (x : a) -> (y : a) -> x == y -> y == x
flip x y proof =
    by
        rewrite proof
        refl


theorem chain :
    (0 a : Type)
    -> (x : a)
    -> (y : a)
    -> (z : a)
    -> x == y
    -> y == z
    -> x == z
chain x y z first second =
    by
        rewrite first
        exact second


theorem sums :
    (x : Int)
    -> (y : Int)
    -> (a : Int)
    -> (b : Int)
    -> x == a
    -> y == b
    -> x + y == a + b
sums x y a b left right =
    by
        rewrite left
        rewrite right
        refl


theorem signs : (x : Int) -> (y : Int) -> x == y -> Int.negate x == Int.negate y
signs x y same =
    by
        cong Int.negate
        exact same


theorem compare : (x : Int) -> (y : Int) -> x == y -> (x <= 0) == (y <= 0)
compare x y same =
    by
        rewrite same
        refl


theorem asBound : (x : Int) -> (y : Int) -> x == y -> (x <= y) == True
asBound x y same =
    by
        rewrite same
        rewrite cancel y
        refl
"""

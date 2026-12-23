module FormElm.BuiltinSources exposing (integer)

{-| The build embeds the ordinary Elm source from FormElm/Integer.elm.
For plain Elm builds refresh the baseline in src-version with the same
file from the build tree's version directory.
-}


integer : String
integer =
    """module FormElm.Integer exposing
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

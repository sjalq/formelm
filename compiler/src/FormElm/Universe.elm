module FormElm.Universe exposing
    ( Expr(..)
    , Normal(..)
    , add
    , applySlots
    , combine
    , covered
    , decrease
    , fits
    , greater
    , join
    , leq
    , merge
    , normalize
    , offset
    , offsetSlots
    , parameter
    , product
    , raise
    , raiseSlots
    , substitute
    , successor
    )

{-| A level is a maximum of a constant and some variables with offsets.
The constant is the value when all variables are zero. Slot i is the
largest offset on variable i, or Nothing when it does not occur. Omit
unused trailing slots. Digits encode one more than the natural number,
so One is zero and every offset is nonnegative.
-}

import FormElm.CoreRules as Rules exposing (Nat(..), ULevel)
import FormElm.Integer as Integer exposing (Digits(..), Whole(..))


type Expr variable
    = Constant Digits
    | Parameter variable
    | Successor (Expr variable)
    | Maximum (Expr variable) (Expr variable)


type Normal
    = Form Digits (List (Maybe Digits))


parameter : Nat -> List (Maybe Digits)
parameter i =
    case i of
        Zero ->
            [ Just One ]

        Succ j ->
            Nothing :: parameter j


raiseSlots : List (Maybe Digits) -> List (Maybe Digits)
raiseSlots slots =
    case slots of
        [] ->
            []

        slot :: rest ->
            Maybe.map Integer.increment slot :: raiseSlots rest


raise : Normal -> Normal
raise level =
    case level of
        Form base slots ->
            Form (Integer.increment base) (raiseSlots slots)


greater : Digits -> Digits -> Digits
greater x y =
    if Integer.noGreater (Positive x) (Positive y) then
        y

    else
        x


combine : Maybe Digits -> Maybe Digits -> Maybe Digits
combine x y =
    case x of
        Nothing ->
            y

        Just a ->
            case y of
                Nothing ->
                    x

                Just b ->
                    Just (greater a b)


merge : List (Maybe Digits) -> List (Maybe Digits) -> List (Maybe Digits)
merge left right =
    case left of
        [] ->
            right

        x :: xs ->
            case right of
                [] ->
                    left

                y :: ys ->
                    combine x y :: merge xs ys


join : Normal -> Normal -> Normal
join left right =
    case left of
        Form a xs ->
            case right of
                Form b ys ->
                    Form (greater a b) (merge xs ys)


normalize : Expr Nat -> Normal
normalize expr =
    case expr of
        Constant n ->
            Form n []

        Parameter i ->
            Form One (parameter i)

        Successor inner ->
            raise (normalize inner)

        Maximum left right ->
            join (normalize left) (normalize right)


successor : ULevel Normal -> ULevel Normal
successor =
    Rules.uSuccWith (Form One []) raise


product : ULevel Normal -> ULevel Normal -> ULevel Normal
product =
    Rules.uImaxWith join


{-| Offsets are stored one higher than their value. Adding two stored
numbers therefore requires a single decrement. A sum is always at least
two, even when both offsets are zero.
-}
decrease : Digits -> Digits
decrease digits =
    case digits of
        One ->
            One

        Even n ->
            Integer.twiceLessOne n

        Odd n ->
            Even n


add : Digits -> Digits -> Digits
add a b =
    decrease (Integer.sum a b)


offsetSlots : Digits -> List (Maybe Digits) -> List (Maybe Digits)
offsetSlots amount slots =
    case slots of
        [] ->
            []

        slot :: rest ->
            Maybe.map (add amount) slot :: offsetSlots amount rest


offset : Digits -> Normal -> Normal
offset amount level =
    case level of
        Form base slots ->
            Form (add amount base) (offsetSlots amount slots)


{-| Substitute simultaneously. Variables of each argument refer to the
caller. Missing entries stand for zero. The kernel checks the exact
arity of the whole signature before instantiating any of its parts.
-}
applySlots : List (Maybe Digits) -> List Normal -> Digits -> Normal
applySlots slots arguments base =
    case slots of
        [] ->
            Form base []

        slot :: rest ->
            let
                use value tail =
                    case slot of
                        Nothing ->
                            tail

                        Just amount ->
                            join (offset amount value) tail
            in
            case arguments of
                [] ->
                    use (Form One []) (applySlots rest [] base)

                value :: remaining ->
                    use value (applySlots rest remaining base)


substitute : List Normal -> Normal -> Normal
substitute arguments level =
    case level of
        Form base slots ->
            applySlots slots arguments base


fits : Maybe Digits -> Maybe Digits -> Bool
fits lower upper =
    case lower of
        Nothing ->
            True

        Just a ->
            case upper of
                Nothing ->
                    False

                Just b ->
                    Integer.noGreater (Positive a) (Positive b)


covered : List (Maybe Digits) -> List (Maybe Digits) -> Bool
covered lower upper =
    case lower of
        [] ->
            True

        x :: xs ->
            case upper of
                [] ->
                    False

                y :: ys ->
                    fits x y && covered xs ys


{-| An assignment can make any variable arbitrarily large. Comparing
the constants alone would therefore accept invalid universe bounds.
-}
leq : Normal -> Normal -> Bool
leq lower upper =
    case lower of
        Form a xs ->
            case upper of
                Form b ys ->
                    Integer.noGreater (Positive a) (Positive b) && covered xs ys

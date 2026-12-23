module FormElm.IntegerTest exposing (suite)

import Expect
import FormElm.CoreRules as Rules
import FormElm.Integer as I
import FormElm.Portable as Portable
import Fuzz
import Test exposing (Test, describe, fuzz, fuzz2, fuzz3, test)


suite : Test
suite =
    describe "Signed binary integers"
        [ fuzz exact "machine and digit representations round trip" <|
            \x ->
                Portable.fromInt x |> Maybe.andThen Portable.toInt |> Expect.equal (Just x)
        , fuzz exact "decimal conversion retains every digit on a JS host" <|
            \x ->
                Portable.decimal (String.fromInt (abs x))
                    |> Expect.equal (Just (abs x))
        , test "reject rounded, signed, padded and overflowing tokens" <|
            \_ ->
                List.map Portable.decimal [ "9007199254740992", "9007199254740993", "01", "-1", "+1", "1.0", "" ]
                    |> Expect.equal (List.repeat 7 Nothing)
        , fuzz2 exact exact "addition, subtraction and comparisons agree across all 53 bits" checkPair
        , fuzz3 exact exact exact "the signed shift agrees with the host exactly when the result fits" <|
            \cutoff delta index ->
                Maybe.map3 (Rules.shiftWith I.noGreater I.add)
                    (Portable.fromInt cutoff)
                    (Portable.fromInt delta)
                    (Portable.fromInt index)
                    |> Maybe.andThen Portable.toInt
                    |> Expect.equal (bounded (Rules.shiftWith (<=) (+) cutoff delta index))
        , test "carries, borrows, cancellation and both ends of the range" <|
            \_ ->
                let
                    around high =
                        [ high - 1, high, high + 1 ]

                    points =
                        List.concatMap around [ 0, 64, 2147483648, 4294967296, 4503599627370496 ]
                            ++ [ 9007199254740990, 9007199254740991 ]

                    signed =
                        points ++ List.map negate points
                in
                Expect.all
                    (List.concatMap (\a -> List.map (\b () -> checkPair a b) signed) signed)
                    ()
        , test "refuse an out-of-range input or intermediate even if a later operation cancels it" <|
            \_ ->
                let
                    first =
                        Portable.fromInt Portable.limit |> Maybe.map I.next |> Maybe.andThen Portable.toInt

                    cancelled =
                        first |> Maybe.andThen Portable.fromInt |> Maybe.map I.previous |> Maybe.andThen Portable.toInt
                in
                ( Portable.fromInt 9007199254740992, Portable.fromInt -9007199254740992, cancelled )
                    |> Expect.equal ( Nothing, Nothing, Nothing )
        ]


exact : Fuzz.Fuzzer Int
exact =
    Fuzz.map3
        (\negative high low ->
            let
                x =
                    high * 134217728 + low
            in
            if negative then
                -x

            else
                x
        )
        Fuzz.bool
        (Fuzz.intRange 0 67108863)
        (Fuzz.intRange 0 134217727)


bounded : Int -> Maybe Int
bounded n =
    if abs n <= 9007199254740991 then
        Just n

    else
        Nothing


checkPair : Int -> Int -> Expect.Expectation
checkPair x y =
    case ( Portable.fromInt x, Portable.fromInt y ) of
        ( Just a, Just b ) ->
            Expect.equal
                { sum = bounded (x + y)
                , diff = bounded (x - y)
                , above = x > y
                , below = x < y
                , equal = x == y
                , min = Just (min x y)
                , max = Just (max x y)
                , next = bounded (x + 1)
                , previous = bounded (x - 1)
                }
                { sum = Portable.toInt (I.add a b)
                , diff = Portable.toInt (I.subtract a b)
                , above = not (I.noGreater a b)
                , below = I.below a b
                , equal = I.equal a b
                , min = Portable.toInt (I.minimum a b)
                , max = Portable.toInt (I.maximum a b)
                , next = Portable.toInt (I.next a)
                , previous = Portable.toInt (I.previous a)
                }

        _ ->
            Expect.fail "A portable input failed to encode."

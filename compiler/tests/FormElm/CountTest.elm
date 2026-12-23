module FormElm.CountTest exposing (suite)

import Expect
import FormElm.Count as Count
import FormElm.Integer exposing (Whole(..))
import FormElm.Levels as Levels
import FormElm.Portable as Portable
import FormElm.Text exposing (Letter(..), Text(..))
import Fuzz
import Test exposing (Test, describe, fuzz, fuzz2, test)


suite : Test
suite =
    describe "Positions and decimal places"
        [ fuzz2 (Fuzz.intRange -128 128) (Fuzz.list Fuzz.bool) "all list positions match Elm" <|
            \n xs ->
                let
                    index i x =
                        ( Just i, x )

                    pair i x =
                        ( Portable.toInt i, x )
                in
                case Portable.fromInt n of
                    Nothing ->
                        Expect.fail "The position is in range."

                    Just k ->
                        Expect.all
                            [ \_ -> Count.take k xs |> Expect.equal (List.take n xs)
                            , \_ -> Count.drop k xs |> Expect.equal (List.drop n xs)
                            , \_ -> Count.length xs |> Portable.toInt |> Expect.equal (Just (List.length xs))
                            , \_ -> Count.indexedMap pair xs |> Expect.equal (List.indexedMap index xs)
                            ]
                            ()
        , fuzz2 (Fuzz.intRange -32 32) (Fuzz.intRange -32 32) "ascending and empty ranges" checkRange
        , test "ranges do not round at either end" <|
            \_ ->
                Expect.all
                    [ \_ -> checkRange -Portable.limit (-Portable.limit + 3)
                    , \_ -> checkRange (Portable.limit - 3) Portable.limit
                    , \_ -> checkRange Portable.limit -Portable.limit
                    ]
                    ()
        , fuzz2 factor factor "signed multiplication is exact across the portable range" <|
            \x y ->
                Maybe.map2 Count.multiply (Portable.fromInt x) (Portable.fromInt y)
                    |> Maybe.andThen Portable.toInt
                    |> Expect.equal (Just (x * y))
        , fuzz (Fuzz.intRange -99999999 99999999) "parse and render integers" <|
            \x -> checkDecimal (String.fromInt x)
        , fuzz (Fuzz.map (String.left 15) Fuzz.asciiString) "reject nonnumeric inputs" checkDecimal
        , test "signs, leading zeros, invalid suffixes and intermediate digit carries" <|
            \_ ->
                [ "", "-", "+", "000", "01", "+12", "-012", "2-", " 2", "2.5", "2a", "９", "999999999999999" ]
                    |> List.map (\s () -> checkDecimal s)
                    |> (\checks -> Expect.all checks ())
        , fuzz (Fuzz.intRange 1 (Levels.limit - 1)) "nonzero levels round trip across all families" <|
            \n ->
                let
                    roundTrip family member levels () =
                        Levels.instance (Levels.key member levels)
                            |> Expect.equal (Just (Levels.Instance family member levels))
                in
                Expect.all
                    [ roundTrip "Eq" "Refl" [ -1 ]
                    , roundTrip "List" "Cons" [ n ]
                    , roundTrip "Maybe" "Nothing" [ n ]
                    , roundTrip "Result" "Ok" [ 0, n ]
                    , roundTrip "Pair" "MkPair" [ n, 0 ]
                    , roundTrip "Triple" "Triple" [ n, n, 0 ]
                    ]
                    ()
        , fuzz2 Fuzz.asciiString Fuzz.asciiString "the six-character guard agrees with canonical parsing" <|
            \left right ->
                [ left, right, "1" ++ left, "999999", "1000000", "+123456", "-1", "0,1", "1234567", "0012345" ]
                    |> List.map (\token () -> compareParser ("$u:Eq:" ++ token))
                    |> (\checks -> Expect.all checks ())
        ]


factor : Fuzz.Fuzzer Int
factor =
    Fuzz.intRange -94906265 94906265


checkRange : Int -> Int -> Expect.Expectation
checkRange lo hi =
    Maybe.map2 Count.range (Portable.fromInt lo) (Portable.fromInt hi)
        |> Maybe.map (List.map Portable.toInt)
        |> Expect.equal (Just (List.map Just (List.range lo hi)))


checkDecimal : String -> Expect.Expectation
checkDecimal raw =
    let
        letter c =
            Letter (Portable.fromInt (Char.toCode c) |> Maybe.withDefault ZeroInt)
    in
    Count.toInt (Text (List.map letter (String.toList raw)))
        |> Maybe.andThen Portable.toInt
        |> Expect.equal (String.toInt raw)


{-| The earlier parser applied String.toInt before checking that printing
the numbers reproduced the original key. Its result is the oracle.
-}
compareParser : String -> Expect.Expectation
compareParser name =
    let
        parse member digits ( family, arity ) =
            let
                levels =
                    String.split "," digits |> List.filterMap String.toInt
            in
            if List.length levels == arity && List.all (Levels.valid family) levels && Levels.key member levels == name then
                Just (Levels.Instance family member levels)

            else
                Nothing

        original =
            case String.split ":" name of
                [ "$u", member, digits ] ->
                    Levels.owner member |> Maybe.andThen (parse member digits)

                _ ->
                    Nothing
    in
    Levels.instance name |> Expect.equal original

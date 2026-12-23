module FormElm.TextTest exposing (suite)

import Expect
import FormElm.Integer exposing (Whole(..))
import FormElm.Portable as Portable
import FormElm.Text as Text exposing (Letter(..), Text(..))
import Fuzz
import Test exposing (Test, describe, fuzz, fuzz2, test)


suite : Test
suite =
    describe "Elm strings in checked code"
        [ fuzz2 unicode unicode "count UTF-16 units but reverse, map and split whole scalars" check
        , test "surrogate boundaries, combining marks, quotes and empty fields" <|
            \_ ->
                let
                    edges =
                        [ "", ":", ":a::", "😀", String.fromList (List.map Char.fromCode [ 0xD7FF, 0xE000, 0xFFFF ]), "𐀀\u{10FFFF}", "é", "\\'\"\n" ]
                in
                Expect.all (List.concatMap (\a -> List.map (\b () -> check a b) edges) edges) ()
        , fuzz magnitude "print all exact positive and negative integers as decimal strings" <|
            \n -> checkNumber n
        , test "handle carry, zero, sign and both extremes exactly" <|
            \_ ->
                Expect.all (List.map (\n () -> checkNumber n) [ 0, 9, -10, -19, 99, -100, 2147483648, Portable.limit, -Portable.limit ]) ()
        ]


unicode : Fuzz.Fuzzer String
unicode =
    Fuzz.oneOf
        [ Fuzz.string
        , Fuzz.list (Fuzz.oneOf [ Fuzz.intRange 0 0xD7FF, Fuzz.intRange 0xE000 0x0010FFFF ])
            |> Fuzz.map (List.map Char.fromCode >> String.fromList)
        ]


magnitude : Fuzz.Fuzzer Int
magnitude =
    Fuzz.map3
        (\high low negative ->
            let
                n =
                    134217728 * high + low
            in
            if negative then
                -n

            else
                n
        )
        (Fuzz.intRange 0 67108863)
        (Fuzz.intRange 0 134217727)
        Fuzz.bool


checkNumber : Int -> Expect.Expectation
checkNumber n =
    Portable.fromInt n |> Maybe.map Text.fromInt |> Expect.equal (Just (toText (String.fromInt n)))


toLetter : Char -> Letter
toLetter c =
    Letter (Portable.fromInt (Char.toCode c) |> Maybe.withDefault ZeroInt)


toText : String -> Text
toText =
    String.toList >> List.map toLetter >> Text


check : String -> String -> Expect.Expectation
check a b =
    let
        x =
            toText a

        y =
            toText b

        c =
            String.uncons a |> Maybe.map Tuple.first |> Maybe.withDefault ':'
    in
    Expect.all
        [ \_ -> Text.length x |> Portable.toInt |> Expect.equal (Just (String.length a))
        , \_ -> Text.equal x y |> Expect.equal (a == b)
        , \_ -> Text.reverse x |> Expect.equal (toText (String.reverse a))
        , \_ -> Text.append x y |> Expect.equal (toText (String.append a b))
        , \_ -> Text.startsWith x y |> Expect.equal (String.startsWith a b)
        , \_ -> Text.endsWith x y |> Expect.equal (String.endsWith a b)
        , \_ -> Text.map (always (toLetter c)) y |> Expect.equal (toText (String.map (always c) b))
        , \_ -> Text.uncons y |> Expect.equal (String.uncons b |> Maybe.map (Tuple.mapBoth toLetter toText))
        , \_ -> Text.splitOn (toLetter c) x |> Expect.equal (List.map toText (String.split (String.fromChar c) a))
        , \_ -> Text.join x [ x, y, y ] |> Expect.equal (toText (String.join a [ a, b, b ]))
        ]
        ()

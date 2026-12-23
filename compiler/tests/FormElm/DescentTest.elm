module FormElm.DescentTest exposing (suite)

import Dict
import Expect
import FormElm.Descent as Descent exposing (Call, Origin(..))
import Fuzz
import Test exposing (Test, describe, fuzz, test)


suite : Test
suite =
    describe "Size change along actual call cycles"
        [ fuzz (Fuzz.listOfLengthBetween 1 12 Fuzz.bool) "a ring is safe exactly when it contains descent" <|
            \strict ->
                let
                    edge i smaller =
                        Call (String.fromInt i)
                            (String.fromInt (modBy (List.length strict) (i + 1)))
                            [ if smaller then
                                Smaller 0

                              else
                                Same 0
                            ]

                    calls =
                        List.indexedMap edge strict
                in
                case Descent.check calls of
                    Ok guards ->
                        if List.member True strict then
                            Dict.size guards |> Expect.equal (List.length strict)

                        else
                            Expect.fail "A cycle of unchanged inputs cannot terminate."

                    Err _ ->
                        List.member True strict |> Expect.equal False
        , test "swapping the arguments and shrinking one terminates" <|
            \_ ->
                Descent.check [ Call "swap" "swap" [ Same 1, Smaller 0 ] ]
                    |> Expect.equal (Ok (Dict.singleton "swap" [ 0, 1 ]))
        , test "either branch can shorten its own input" <|
            \_ ->
                Descent.check
                    [ Call "merge" "merge" [ Smaller 0, Same 1 ]
                    , Call "merge" "merge" [ Same 0, Smaller 1 ]
                    ]
                    |> Expect.equal (Ok (Dict.singleton "merge" [ 0, 1 ]))
        , test "shrinking an argument and rebuilding the other can loop" <|
            \_ ->
                Descent.check
                    [ Call "reset" "reset" [ Smaller 0, Unknown ]
                    , Call "reset" "reset" [ Unknown, Smaller 1 ]
                    ]
                    |> Expect.err
        , test "an escape into a cycle loses the provenance of its arguments" <|
            \_ ->
                Descent.check
                    [ Call "f" "g" [ Smaller 0 ]
                    , Call "g" "h" [ Unknown ]
                    , Call "h" "f" [ Same 0 ]
                    ]
                    |> Expect.err
        , test "a smaller argument travelling sideways does not justify a loop" <|
            \_ ->
                Descent.check [ Call "repeat" "repeat" [ Smaller 1, Same 1 ] ]
                    |> Expect.err
        , test "a repeated argument joins a proper child as non-increasing" <|
            \_ ->
                [ Descent.common (Same 0) (Smaller 0)
                , Descent.common (Smaller 0) (Same 0)
                , Descent.common (Smaller 0) (Smaller 1)
                ]
                    |> Expect.equal [ Same 0, Same 0, Unknown ]
        ]

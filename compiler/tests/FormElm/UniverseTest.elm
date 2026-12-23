module FormElm.UniverseTest exposing (suite)

import Expect
import FormElm.CoreRules as Rules exposing (Nat(..), ULevel(..))
import FormElm.Kernel as K exposing (KernelError(..), Value(..))
import FormElm.Kernel.Term exposing (Level(..), Term(..))
import FormElm.Levels as Levels
import Fuzz
import Test exposing (Test, describe, fuzz2, test)


suite : Test
suite =
    describe "Machine levels and inductive universe laws"
        [ fuzz2 small small "both representations give the same order, successor and imax" <|
            \a b ->
                let
                    left =
                        machine a

                    right =
                        machine b
                in
                ( K.imax left right, K.levelSucc left, K.levelLeq left right )
                    |> Expect.equal
                        ( machine (Rules.uImax a b), machine (Rules.uSucc a), Rules.uLeq a b )
        , fuzz2 level level "a type-valued function takes the higher universe" <|
            \i j ->
                ( K.imax (LType i) (LType j), K.levelLeq (LType i) (LType j) )
                    |> Expect.equal ( LType (max i j), i <= j )
        , fuzz2 level level "paired level keys round trip without a lower tower" <|
            \i j ->
                let
                    key =
                        Levels.key "MkPair" [ i, j ]

                    expected =
                        if i == 0 && j == 0 then
                            Nothing

                        else
                            Just { family = "Pair", member = "MkPair", levels = [ i, j ] }
                in
                Expect.equal ( "MkPair", expected ) ( Levels.base key, Levels.instance key )
        , test "levels have one spelling and users cannot define a derived family" <|
            \_ ->
                let
                    impossible =
                        { name = "$u:Eq:2", params = [], indices = [], resultLevel = LProp, ctors = [] }
                in
                ( List.filterMap Levels.instance
                    [ "$u:Eq:0", "$u:Eq:03", "$u:Eq:-2", "$u:Pair:1", "$u:List:-1", "$u:Nil:1000000" ]
                , K.checkInductive K.emptyEnv impossible |> Result.map (always ())
                )
                    |> Expect.equal ( [], Err (DuplicateGlobal "$u:Eq:2") )
        , test "Prop interacts with the largest level in constant space" <|
            \_ ->
                let
                    high =
                        LType 999999
                in
                ( K.imax high LProp, K.imax LProp high, K.levelLeq high LProp )
                    |> Expect.equal ( LProp, high, False )
        , test "the maximum sort can be inferred but cannot be its own successor" <|
            \_ ->
                ( K.infer K.emptyEnv (Sort (LType 999998))
                , K.infer K.emptyEnv (Sort (LType 999999))
                , K.infer K.emptyEnv (Sort (LType -1))
                )
                    |> Expect.equal
                        ( Ok (VSort (LType 999999))
                        , Err (InvalidUniverseLevel 1000000)
                        , Err (InvalidUniverseLevel -1)
                        )
        ]


level : Fuzz.Fuzzer Int
level =
    Fuzz.intRange 0 999999


small : Fuzz.Fuzzer (ULevel Nat)
small =
    Fuzz.intRange -1 128
        |> Fuzz.map
            (\i ->
                if i < 0 then
                    UProp

                else
                    UType (List.foldl (\_ acc -> Succ acc) Zero (List.range 1 i))
            )


machine : ULevel Nat -> Level
machine l =
    let
        height n =
            case n of
                Zero ->
                    0

                Succ k ->
                    1 + height k
    in
    case l of
        UProp ->
            LProp

        UType n ->
            LType (height n)

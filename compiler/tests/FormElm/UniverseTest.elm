module FormElm.UniverseTest exposing (suite)

import Expect
import FormElm.CoreRules as Rules exposing (Nat(..), ULevel(..))
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Context exposing (Value(..))
import FormElm.Kernel.Term exposing (Level(..), Quantity(..), Term(..))
import FormElm.Levels as Levels
import FormElm.Sort as Sorts
import FormElm.Universe as Universe exposing (Expr(..), Normal(..))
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
        , fuzz2 level level "normalizing and instantiating a maximum agrees with direct arithmetic" <|
            \i j ->
                let
                    open =
                        Universe.normalize
                            (Maximum (Successor (Parameter Zero)) (Parameter (Succ Zero)))

                    actual =
                        Maybe.map2 (\a b -> Universe.substitute [ Form a [], Form b [] ] open)
                            (Sorts.digits i)
                            (Sorts.digits j)
                in
                Expect.equal (Just (LType (max (i + 1) j))) (Maybe.map Sorts.fromNormal actual)
        , test "a larger constant alone cannot dominate a variable" <|
            \_ ->
                let
                    upper =
                        K.imax u v
                in
                ( K.levelLeq u (LType 999999), K.levelLeq u upper, K.levelLeq upper v )
                    |> Expect.equal ( False, True, False )
        , test "both variable positions and the floor have canonical encodings" <|
            \_ ->
                ( List.map Sorts.encode [ u, v, K.levelSucc (K.imax u v) ]
                , List.filterMap Sorts.decode [ "0._", "0.1", "1..1", "00.0", "0.-1", "0.0._", "1000000.1" ]
                )
                    |> Expect.equal ( [ "0.0", "0._.0", "1.1.1" ], [] )
        , test "an abstract sort is strictly below its successor" <|
            \_ ->
                K.checkBody K.emptyEnv (Sort u) (Sort u)
                    |> Expect.err
        , test "a fresh variable cannot appear only in the body or proof" <|
            \_ ->
                let
                    hidden =
                        Let "hidden" (Sort (K.levelSucc u)) (Sort u)

                    rejected result =
                        case result of
                            Err (ExpectedSort message) ->
                                String.contains "escapes" message

                            _ ->
                                False
                in
                ( K.checkDef K.emptyEnv
                    { name = "x", ty = Global "Bool", body = hidden (Global "True"), transparent = True }
                    |> rejected
                , K.checkTheorem K.emptyEnv "t" (Global "TrueProp") (hidden (Global "Triv")) |> rejected
                )
                    |> Expect.equal ( True, True )
        , test "an abstract signature cannot skip a level binder" <|
            \_ ->
                K.checkDef K.emptyEnv (keepAt v) |> Result.map (always ()) |> Expect.err
        , test "substitute the same declaration at concrete and abstract levels" <|
            \_ ->
                let
                    apply key ty x =
                        App (App (Global key) ty) x

                    identity key ty x =
                        K.checkDef K.emptyEnv (keepAt u)
                            |> Result.andThen
                                (\env ->
                                    K.infer env (apply key ty x)
                                        |> Result.andThen (\_ -> K.normalizeInCtx 500 env [] (apply key ty x))
                                )
                in
                ( identity "keep" (Global "Bool") (Global "True")
                , identity "$p:2:keep" (Sort (LType 1)) (Sort (LType 0))
                , identity "$p:2.2:keep" (Sort (K.levelSucc u)) (Sort u)
                )
                    |> Expect.equal ( Ok (Global "True"), Ok (Sort (LType 0)), Ok (Sort u) )
        , test "reject forged, redundant, wrong-arity and overflowing instances" <|
            \_ ->
                let
                    candidates =
                        [ "$p:0:keep", "$p:-1:keep", "$p:2:Bool", "$p:1,2:keep", "$p:999999:keep", "$p:1.2:keep" ]
                in
                K.checkDef K.emptyEnv (keepAt u)
                    |> Result.map (\env -> List.filterMap (\key -> K.infer env (Global key) |> Result.toMaybe) candidates)
                    |> Expect.equal (Ok [])
        ]


u : Level
u =
    Sorts.fromNormal (Universe.normalize (Parameter Zero))


v : Level
v =
    Sorts.fromNormal (Universe.normalize (Parameter (Succ Zero)))


keepAt : Level -> K.DefDecl
keepAt l =
    { name = "keep"
    , ty = Pi QZero "a" (Sort l) (Pi QOne "x" (Var 0) (Var 1))
    , body = Lam QZero "a" (Sort l) (Lam QOne "x" (Var 0) (Var 0))
    , transparent = True
    }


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

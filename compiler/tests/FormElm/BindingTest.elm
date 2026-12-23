module FormElm.BindingTest exposing (suite)

import Expect
import FormElm.CoreRules as Rules exposing (Nat(..))
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term as Term exposing (Level(..), Quantity(..), Term(..))
import Fuzz
import Test exposing (Test, describe, fuzz, fuzz2, fuzz3, test)


suite : Test
suite =
    describe "Production binding and machine index adapters"
        [ fuzz3 index index index "machine shifts agree with the inductive operation" <|
            \cutoff delta i ->
                Rules.shiftIdx (nat cutoff) (nat delta) (nat i)
                    |> toInt
                    |> Var
                    |> Expect.equal (Term.shiftAbove cutoff delta (Var i))
        , fuzz2 index (Fuzz.list Fuzz.bool) "machine lookup agrees on present and missing entries" <|
            \i xs ->
                Term.listGet i xs |> Expect.equal (Rules.ctxLookup (nat i) xs)
        , fuzz2 index (Fuzz.list Fuzz.int) "adding a new binder retains old lookup results" <|
            \i xs ->
                case Term.shiftAbove 0 1 (Var i) of
                    Var j ->
                        Term.listGet j (Rules.ctxExtend 42 xs) |> Expect.equal (Term.listGet i xs)

                    _ ->
                        Expect.fail "Shifting an index must return an index."
        , fuzz3 index index index "shifts compose across every core form" <|
            \cutoff a b ->
                let
                    t =
                        allForms (Var cutoff) (Var (cutoff + 1))
                in
                t
                    |> Term.shiftAbove cutoff a
                    |> Term.shiftAbove cutoff b
                    |> Expect.equal (Term.shiftAbove cutoff (a + b) t)
        , fuzz2 index index "removing new binders undoes weakening under existing binders" <|
            \locals count ->
                let
                    term =
                        allForms (Var locals) (Var (locals + 1))
                in
                term
                    |> Term.shiftAbove locals count
                    |> Term.substitute locals (List.repeat count (Global "unused"))
                    |> Expect.equal term
        , fuzz index "simultaneous substitution visits every slot without capturing a variable" <|
            \i ->
                let
                    replacement =
                        App (Var i) (Var (i + 1))

                    under =
                        App (Var (i + 1)) (Var (i + 2))
                in
                allForms (Var 1) (Var 2)
                    |> Term.substitute 0 [ replacement, Global "inner" ]
                    |> Expect.equal (allForms replacement under)
        , test "a telescope is supplied in declaration order and instantiated simultaneously" <|
            \_ ->
                let
                    body =
                        App (App (Var 2) (Var 1)) (App (Var 0) (Var 3))
                in
                Term.substitute 1 [ Var 0, Var 1 ] body
                    |> Expect.equal (App (App (Var 1) (Var 2)) (App (Var 0) (Var 1)))
        , test "lookup rejects negative and missing machine indices" <|
            \_ ->
                [ -1, 1, 65, 9007199254740991 ]
                    |> List.map (\i -> Term.listGet i [ True ])
                    |> Expect.equal [ Nothing, Nothing, Nothing, Nothing ]
        , test "no change in semantics at the old threshold, or at the last safe successor" <|
            \_ ->
                [ 63, 64, 65, 9007199254740990 ]
                    |> List.map (\i -> Term.shiftAbove i 1 (Var i))
                    |> Expect.equal [ Var 64, Var 65, Var 66, Var 9007199254740991 ]
        , test "large out-of-scope indices cannot wrap into the scope" <|
            \_ ->
                let
                    huge =
                        9007199254740991
                in
                K.infer K.emptyEnv (Lam QMany "x" (Global "Bool") (Term.shiftAbove 0 1 (Var huge)))
                    |> Result.mapError
                        (\err ->
                            case err of
                                UnboundVar _ ->
                                    True

                                _ ->
                                    False
                        )
                    |> Expect.equal (Err True)
        , test "lookup traverses a long context without growing the call stack" <|
            \_ ->
                Term.listGet 100000 (List.range 0 100000)
                    |> Expect.equal (Just 100000)
        ]


index : Fuzz.Fuzzer Int
index =
    Fuzz.intRange 0 256


nat : Int -> Nat
nat n =
    List.foldl (\_ acc -> Succ acc) Zero (List.range 1 n)


toInt : Nat -> Int
toInt n =
    case n of
        Zero ->
            0

        Succ k ->
            1 + toInt k


{-| A one-step scope change occurs only in the codomain of a Pi and the
bodies of a lambda and a let. Every recursor and quotient slot is visited.
-}
allForms : Term -> Term -> Term
allForms same under =
    Rec
        { indName = "Test"
        , motiveLevel = LType 0
        , params = [ same, Pi QOne "x" same under, Sort LProp ]
        , motive = Lam QZero "y" same under
        , minors =
            [ same
            , Let "z" same same under
            , QuotType same same
            , QuotMk same same same
            , QuotLift same same same same same same
            , QuotSound same same same same same
            ]
        , indices = [ App same same ]
        , major = same
        }

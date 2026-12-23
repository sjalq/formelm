module FormElm.NormalizationTest exposing (suite)

import Expect
import FormElm.Kernel as K exposing (Closure(..), KernelError(..), Level(..), Neutral(..), Quantity(..), Term(..), Value(..))
import Fuzz
import Test exposing (Test, describe, fuzz, test)


suite : Test
suite =
    describe "Open conversion"
        [ test "a neutral spine cannot reset its caller's remaining fuel" <|
            \_ ->
                let
                    predicate =
                        VPi QMany "a" bool (Closure [] (Pi QMany "b" (Global "Bool") (Sort LProp)))

                    ty =
                        VNeutral (NApp (NApp (NVar 0) true) true)

                    check fuel =
                        K.convert fuel K.emptyEnv (context [ predicate ]) ty true true
                in
                Expect.equal ( Err OutOfFuel, Ok () ) ( check 5, check 32 )
        , test "an unknown neutral type is an error even for identical arguments" <|
            \_ ->
                K.convert 32 K.emptyEnv (context []) (VNeutral (NGlobal "unknown")) true true
                    |> Expect.equal (Err (UnknownGlobal "unknown"))
        , test "an out of scope variable cannot serve as the head of an application" <|
            \_ ->
                let
                    term =
                        VNeutral (NApp (NVar 0) true)
                in
                K.convert 32 K.emptyEnv (context []) bool term term
                    |> Expect.equal (Err (UnboundVar -1))
        , test "neutral type inference keeps z distinct from the argument of an identity" <|
            \_ ->
                -- The type of f is stuck on p : (\\u -> z) == (\\u -> u).
                -- Dropping the context would capture z and expose the minor Pi,
                -- incorrectly permitting the application f True.
                let
                    z =
                        VNeutral (NVar 0)

                    p =
                        VNeutral (NVar 1)
                in
                case K.eval K.emptyEnv [ p, z ] stuckFamily of
                    Err err ->
                        Expect.fail (K.errorToString err)

                    Ok family ->
                        let
                            equality =
                                VInd "Eq"
                                    [ VPi QMany "_" bool (Closure [] (Global "Bool"))
                                    , VLam QMany "u" bool (Closure [ z ] (Var 1))
                                    , VLam QMany "u" bool (Closure [] (Var 0))
                                    ]
                        in
                        case K.convert 200 K.emptyEnv (context [ bool, equality, family ]) (VNeutral (NApp (NVar 2) true)) true true of
                            Err (ExpectedPi _) ->
                                Expect.pass

                            _ ->
                                Expect.fail "An open non-function type should stay stuck."
        , fuzz (Fuzz.intRange 0 256) "open quotation keeps the original index under a fresh binder" <|
            \depth ->
                let
                    binders =
                        List.repeat (depth + 1) ( "x", QMany, Global "Bool" )

                    term =
                        Lam QMany "x" (Global "Bool") (Var (depth + 1))
                in
                K.normalizeInCtx K.defaultFuel K.emptyEnv binders term |> Expect.equal (Ok term)
        , test "different quantities in an unused type argument can reduce to the same result" <|
            \_ ->
                let
                    constant =
                        { name = "ignoreType"
                        , ty = Pi QZero "t" (Sort (LType 0)) (Global "Bool")
                        , body = Lam QZero "t" (Sort (LType 0)) (Global "True")
                        , transparent = True
                        }

                    applied q =
                        App (Global "ignoreType") (Pi q "x" (Global "Bool") (Global "Bool"))
                in
                K.checkDef K.emptyEnv constant
                    |> Result.andThen (\env -> K.convertInCtx env [] (applied QOne) (applied QMany))
                    |> Expect.equal (Ok ())
        , test "normalization propagates exhausted fuel" <|
            \_ ->
                K.normalizeInCtx 1 K.emptyEnv [] (Lam QMany "x" (Global "Bool") (Var 0))
                    |> Expect.equal (Err OutOfFuel)
        ]


bool : Value
bool =
    VInd "Bool" []


true : Value
true =
    VCtor "True" []


context :
    List Value
    ->
        { depth : Int
        , entries : List { name : String, qty : Quantity, ty : Value, defVal : Maybe Value }
        , envVals : List Value
        }
context types =
    { depth = List.length types
    , entries = List.reverse types |> List.map (\ty -> { name = "x", qty = QMany, ty = ty, defVal = Nothing })
    , envVals = List.indexedMap (\i _ -> VNeutral (NVar i)) types |> List.reverse
    }


stuckFamily : Term
stuckFamily =
    let
        arrow =
            Pi QMany "_" (Global "Bool") (Global "Bool")

        constantZ i =
            Lam QMany "u" (Global "Bool") (Var i)
    in
    Rec
        { indName = "Eq"
        , motiveLevel = LType 1
        , params = [ arrow, constantZ 2 ]
        , motive =
            Lam QZero
                "f"
                arrow
                (Lam QZero
                    "h"
                    (App (App (App (Global "Eq") arrow) (constantZ 3)) (Var 0))
                    (Sort (LType 0))
                )
        , minors = [ Pi QMany "x" (Global "Bool") (Sort LProp) ]
        , indices = [ Lam QMany "u" (Global "Bool") (Var 0) ]
        , major = Var 0
        }

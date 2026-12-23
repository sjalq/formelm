module FormElm.NormalizationTest exposing (suite)

import Expect
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Context exposing (Closure(..), Neutral(..), Value(..))
import FormElm.Kernel.Term exposing (Level(..), Quantity(..), Term(..))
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
        , test "a case skips an unused induction hypothesis without capturing an outer variable" <|
            \_ ->
                let
                    bit =
                        Global "Bool"

                    nat =
                        Global "Nat"

                    family =
                        Pi QMany "b" bit bit

                    count =
                        List.foldl (\_ n -> App (Global "Succ") n) (Global "Zero") (List.range 1 128)

                    run budget body =
                        Rec
                            { indName = "Nat"
                            , motiveLevel = LType 0
                            , params = []
                            , motive = Lam QMany "n" nat family
                            , minors =
                                [ Lam QMany "b" bit (Var 0)
                                , Lam QMany "n" nat (Lam QMany "ih" family (Lam QMany "b" bit body))
                                ]
                            , indices = []
                            , major = count
                            }
                            |> K.normalizeInCtx budget K.emptyEnv [ ( "outer", QMany, bit ) ]

                    use =
                        App (Var 1) (Var 0)
                in
                ( run 300 (Var 3), run 300 use, run K.defaultFuel use )
                    |> Expect.equal ( Ok (Lam QMany "b" bit (Var 1)), Err OutOfFuel, Ok (Lam QMany "b" bit (Var 0)) )
        , test "short-circuiting does not force the unselected Boolean input" <|
            \_ ->
                let
                    run operation first =
                        VNeutral (NApp (NApp (NGlobal operation) first) delayed)
                            |> K.whnf 40 K.emptyEnv
                            |> Result.map Tuple.first

                    false =
                        VCtor "False" []
                in
                ( run "andBool" false, run "orBool" true, run "andBool" true )
                    |> Expect.equal ( Ok false, Ok true, Err OutOfFuel )
        , test "a case inside a partial function waits for its remaining argument" <|
            \_ ->
                let
                    partial =
                        NApp (NGlobal "andBool") delayed

                    head v =
                        K.whnf 40 K.emptyEnv (VNeutral v) |> Result.map Tuple.first
                in
                case ( head partial, head (NApp partial true) ) of
                    ( Ok (VLam _ _ _ _), Err OutOfFuel ) ->
                        Expect.pass

                    _ ->
                        Expect.fail "Only applying the second argument should demand the first."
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
        , test "eta preserves a neutral function's argument quantity in both directions" <|
            \_ ->
                let
                    f =
                        Var 0

                    expand q =
                        Lam q "x" (Global "Bool") (App (Var 1) (Var 0))

                    equal =
                        K.convertInCtx K.emptyEnv [ ( "f", QMany, Pi QZero "b" (Global "Bool") (Global "Bool") ) ]
                in
                case ( equal f (expand QZero), equal f (expand QMany), equal (expand QMany) f ) of
                    ( Ok (), Err (QuantityMismatch _), Err (QuantityMismatch _) ) ->
                        Expect.pass

                    _ ->
                        Expect.fail "Eta must not turn a runtime argument into an erased argument."
        , test "eta instantiates the domain of partially applied constructors" <|
            \_ ->
                let
                    just =
                        App (Global "Just") (Global "Bool")

                    expand ty =
                        Lam QMany "x" (Global ty) (App just (Var 0))

                    equal =
                        K.convertInCtx K.emptyEnv []
                in
                case ( equal just (expand "Bool"), equal just (expand "Nat") ) of
                    ( Ok (), Err (TypeMismatch _) ) ->
                        Expect.pass

                    _ ->
                        Expect.fail "Just Bool accepts Bool."
        , test "eta expansion of a type constructor retains its erased type argument" <|
            \_ ->
                let
                    expand q =
                        Lam q "t" (Sort (LType 0)) (App (Global "List") (Var 0))

                    equal =
                        K.convertInCtx K.emptyEnv [] (Global "List")
                in
                case ( equal (expand QZero), equal (expand QMany) ) of
                    ( Ok (), Err (QuantityMismatch _) ) ->
                        Expect.pass

                    _ ->
                        Expect.fail "List's parameter is erased."
        , test "two constant lambdas with different domain types are distinct" <|
            \_ ->
                let
                    alwaysTrue ty =
                        Lam QMany "x" (Global ty) (Global "True")
                in
                case K.convertInCtx K.emptyEnv [] (alwaysTrue "Nat") (alwaysTrue "Bool") of
                    Err (TypeMismatch _) ->
                        Expect.pass

                    _ ->
                        Expect.fail "The lambda's domain is part of its type."
        , test "proof irrelevance extends through a family, its constructor and a stuck recursor" <|
            \_ ->
                let
                    proof =
                        Global "TrueProp"

                    family =
                        { name = "Tagged"
                        , params = [ ( QZero, "p", Sort LProp ) ]
                        , indices = [ ( QZero, "h", Var 0 ) ]
                        , resultLevel = LType 0
                        , ctors = [ { name = "Tag", args = [ ( QZero, "h", Var 0 ) ], indexArgs = [ Var 0 ] } ]
                        }

                    at name h =
                        App (App (Global name) proof) h

                    eliminate h =
                        Rec
                            { indName = "Tagged"
                            , motiveLevel = LType 0
                            , params = [ proof ]
                            , indices = [ h ]
                            , motive = Lam QZero "p" proof (Lam QMany "x" (at "Tagged" (Var 0)) (Global "Bool"))
                            , minors = [ Lam QZero "h" proof (Global "True") ]
                            , major = Var 0
                            }

                    abstract body =
                        Lam QZero "p" proof (Lam QZero "q" proof (Lam QMany "z" (at "Tagged" (Var 1)) body))

                    check env make =
                        let
                            t =
                                abstract (make (Var 2))

                            u =
                                abstract (make (Var 1))
                        in
                        K.infer env t
                            |> Result.andThen (\_ -> K.infer env u)
                            |> Result.andThen (\_ -> K.convertInCtx env [] t u)
                in
                K.checkInductive K.emptyEnv family
                    |> Result.andThen
                        (\env ->
                            check env (at "Tagged")
                                |> Result.andThen (\() -> check env (at "Tag"))
                                |> Result.andThen (\() -> check env eliminate)
                        )
                    |> Expect.equal (Ok ())
        , test "propositions passed as erased parameters are still distinct" <|
            \_ ->
                let
                    both name =
                        App (App (Global "And") (Global name)) (Global "TrueProp")
                in
                case K.convertInCtx K.emptyEnv [] (both "TrueProp") (both "Empty") of
                    Err (TypeMismatch _) ->
                        Expect.pass

                    _ ->
                        Expect.fail "Proof irrelevance never identifies propositions."
        , test "the domain of a later parameter is not a positive use" <|
            \_ ->
                let
                    declaration =
                        { name = "Dependent"
                        , params =
                            [ ( QZero, "a", Sort (LType 0) )
                            , ( QZero, "b", Sort (LType 0) )
                            , ( QZero, "f", Pi QMany "x" (Var 1) (Var 1) )
                            ]
                        , indices = []
                        , resultLevel = LType 0
                        , ctors = [ { name = "MkDependent", args = [], indexArgs = [] } ]
                        }
                in
                K.checkInductive K.emptyEnv declaration
                    |> Result.map (K.parameterPositivity "Dependent")
                    |> Expect.equal (Ok (Just [ False, True, True ]))
        , test "normalization propagates exhausted fuel" <|
            \_ ->
                K.normalizeInCtx 1 K.emptyEnv [] (Lam QMany "x" (Global "Bool") (Var 0))
                    |> Expect.equal (Err OutOfFuel)
        ]


delayed : Value
delayed =
    List.foldl (\_ value -> VNeutral (NApp (NGlobal "notBool") value)) true (List.range 1 100)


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

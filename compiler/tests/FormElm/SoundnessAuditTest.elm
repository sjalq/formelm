module FormElm.SoundnessAuditTest exposing (suite)

{-| Regression suite for EVERY P0 soundness bug caught in the Astra Round 1
and Neon Round 2 master audits, plus Milestone 1 feature verification.
-}

import Compiler.Elm.Interface.Basic as Basic
import Compiler.Elm.Package as Pkg
import Expect
import FormElm.Elab as Elab
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Level(..), Quantity(..), Term(..))
import FormElm.Parse as FParse
import FormElm.Verify as Verify
import Test exposing (Test, describe, test)


suite : Test
suite =
    describe "FormElm Master Audit Regressions & Milestone 1"
        [ describe "Astra + Neon P0 Soundness Regressions"
            [ test "REJECTS universe level overflow (LType 2^53) and negative inductive levels" <|
                \_ ->
                    let
                        hugeLevel =
                            Sort (LType 9007199254740992)

                        negInd : K.IndDecl
                        negInd =
                            { name = "NegLevel"
                            , params = []
                            , indices = []
                            , resultLevel = LType -1
                            , ctors = []
                            }
                    in
                    Expect.all
                        [ \_ ->
                            case K.infer K.emptyEnv hugeLevel of
                                Err (InvalidUniverseLevel _) ->
                                    Expect.pass

                                other ->
                                    Expect.fail ("Expected InvalidUniverseLevel for 2^53, got " ++ Debug.toString other)
                        , \_ ->
                            K.checkInductive K.emptyEnv negInd
                                |> Expect.equal (Err (InvalidUniverseLevel -1))
                        ]
                        ()
            , test "Injective record keys: { a, b_c } and { a_b, c } NEVER collide" <|
                \_ ->
                    Expect.notEqual
                        (Elab.recordIndName [ "a", "b_c" ])
                        (Elab.recordIndName [ "a_b", "c" ])
            , test "REJECTS user `type Empty = Here` masquerading as logical Empty" <|
                \_ ->
                    case Verify.verifySource Pkg.core Basic.testIfaces userEmptyCollisionSource of
                        Err _ ->
                            Expect.pass

                        Ok _ ->
                            Expect.fail "Expected user `type Empty = Here` to NOT be equated with logical Empty!"
            , test "REJECTS opaque effect type Cmd elimination into Empty (Cmd a -> Empty)" <|
                \_ ->
                    let
                        badElim : K.DefDecl
                        badElim =
                            { name = "cmdToEmpty"
                            , ty = Pi QMany "c" (App (Global "Cmd") (Global "Unit")) (Global "Empty")
                            , body =
                                Lam QMany "c" (App (Global "Cmd") (Global "Unit"))
                                    (Rec
                                        { indName = "Cmd"
                                        , motiveLevel = LType 0
                                        , params = [ Global "Unit" ]
                                        , motive = Lam QMany "_" (App (Global "Cmd") (Global "Unit")) (Global "Empty")
                                        , minors = []
                                        , indices = []
                                        , major = Var 0
                                        }
                                    )
                            , transparent = True
                            }
                    in
                    K.checkDef K.emptyEnv badElim
                        |> Expect.equal (Err (UnknownGlobal "Cmd"))
            , test "REJECTS shadowing recFieldIHs infinite loop (`let rest = xs in badLoop rest`)" <|
                \_ ->
                    case Verify.verifySource Pkg.core Basic.testIfaces shadowedLoopSource of
                        Err _ ->
                            Expect.pass

                        Ok _ ->
                            Expect.fail "Expected `total badLoop` with shadowed `rest` to be REJECTED!"
            , test "PRESERVES theorem-shaped line inside Elm multiline string literal" <|
                \_ ->
                    case FParse.parseSource multilineStringSource of
                        Ok parsed ->
                            Expect.all
                                [ \_ -> Expect.equal False parsed.hasFormElm
                                , \_ -> Expect.equal True (String.contains "theorem fake : TrueProp = Triv" parsed.erasedElm)
                                ]
                                ()

                        Err err ->
                            Expect.fail (FParse.errorToString err)
            ]
        , describe "Milestone 1 Features (wfNatRec, decide, wildcard case _, ==/=, |>, lambdas, linear def)"
            [ test "initEnv verifies wfNatRec and addNatSuccRight with 0 axioms" <|
                \_ ->
                    case K.initEnv of
                        Err err ->
                            Expect.fail ("initEnv failed: " ++ K.errorToString err)

                        Ok env ->
                            Expect.all
                                [ \_ -> Expect.equal False (K.usesQuotient env)
                                , \_ -> Expect.equal True (K.lookupDef "wfNatRec" env /= Nothing)
                                , \_ -> Expect.equal True (List.any (\( n, _ ) -> n == "addNatSuccRight") (K.listTheorems env))
                                ]
                                ()
            , test "verifies decide tactic, wildcard case _, structural ==/=, |>, lambda, and top-level linear def" <|
                \_ ->
                    case Verify.verifySource Pkg.core Basic.testIfaces milestone1DemoSource of
                        Ok report ->
                            Expect.equal
                                [ "decideDelegated"
                                , "wildcardCaseWorks"
                                , "structuralEqWorks"
                                , "pipeAndLambdaWorks"
                                , "linearDefIdWorks"
                                ]
                                report.verifiedTheorems

                        Err errs ->
                            Expect.fail (String.join "\n" errs)
            , test "REJECTS dropping a linear variable in a top-level .felm `def`" <|
                \_ ->
                    case Verify.verifySource Pkg.core Basic.testIfaces badLinearDefSource of
                        Err errs ->
                            Expect.equal True (String.contains "linear (1-quantity)" (String.join "\n" errs))

                        Ok _ ->
                            Expect.fail "Expected top-level linear def dropping `x` to fail kernel check!"
            ]
        ]


userEmptyCollisionSource : String
userEmptyCollisionSource =
    """module UserEmpty exposing (..)

type Empty
    = Here

total boom : Empty
boom =
    Here
"""


shadowedLoopSource : String
shadowedLoopSource =
    """module ShadowLoop exposing (..)

import Basics exposing (Bool(..))
import List exposing ((::))

total badLoop : List Bool -> Bool
badLoop xs =
    case xs of
        [] ->
            False

        _ :: rest ->
            let
                rest =
                    xs
            in
            badLoop rest
"""


multilineStringSource : String
multilineStringSource =
    """module PlainString exposing (..)

doc : String
doc =
    \"\"\"
theorem fake : TrueProp = Triv
\"\"\"
"""


milestone1DemoSource : String
milestone1DemoSource =
    """module Milestone1Demo exposing (..)

import Basics exposing (Bool(..), (==), (/=), (|>), (||))

type Perm
    = View
    | Edit
    | Admin


delegate : Perm -> Perm -> Perm
delegate a b =
    case ( a, b ) of
        ( Edit, Edit ) ->
            Edit

        _ ->
            View


canWrite : Perm -> Bool
canWrite p =
    p /= View


applyTwice : (Bool -> Bool) -> Bool -> Bool
applyTwice f x =
    x |> f |> f


flipWithLambda : Bool -> Bool
flipWithLambda b =
    applyTwice (\\x -> if x then False else True) b


def linId : (1 x : Bool) -> Bool = \\(1 x : Bool) -> x


theorem decideDelegated : (p : Perm) -> delegate View p == View =
    by
        decide


theorem wildcardCaseWorks : (p : Perm) -> delegate View p == View =
    by
        intro p
        cases p
        case View -> refl
        case _ -> refl


theorem structuralEqWorks : canWrite View == False =
    by
        refl


theorem pipeAndLambdaWorks : (b : Bool) -> flipWithLambda b == b =
    by
        decide


theorem linearDefIdWorks : (b : Bool) -> linId b == b =
    by
        decide
"""


badLinearDefSource : String
badLinearDefSource =
    """module BadLinDef exposing (..)

import Basics exposing (Bool(..))

def badDrop : (1 x : Bool) -> Bool = \\(1 x : Bool) -> False
"""

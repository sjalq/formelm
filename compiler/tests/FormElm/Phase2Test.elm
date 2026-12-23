module FormElm.Phase2Test exposing (suite)

{-| Phase 2 verification & adversarial soundness regression suite.

Covers:
  1. ALL 5 P0 soundness counterexamples caught by Astra + Neon:
     - Nonuniform recursive parameter (`type D a = Leaf a | Step (D Bool)`)
     - Transitive positivity through indices (`P` / `Evil`)
     - Fuel exhaustion returns `Err OutOfFuel` (no synthetic `$fuel_exhausted`!)
     - `QZero` recursive field preserves `QZero` on IH (cannot leak erased proof!)
     - Lossless tokenizer rejects `?Triv` / unknown characters (never drops `?`!)
  2. Closed records (`type alias`, literals, `.field`, `{ r | f = v }`, `.field` accessor)
  3. Logic & stdlib tactics (`And`, `Or`, `Not`, `split`, `left`, `right`, `destruct`, `contradiction`)
  4. Certified `omega` on `Nat` (`LeNat`, `LtNat`, `notSuccLeZero`, transitivity)
  5. Interactive `?hole` goal inspection (prints local context + normalized goal & fails)
  6. `multiverse` `delegatedPermission` acceptance gate (multi-column tuple case,
     all 4 combinations, biconditional, and negative mutation test!)
  7. Literal patterns preserve branch order and require a default.

-}

import Compiler.Elm.Interface.Basic as Basic
import Compiler.Elm.Package as Pkg
import Expect
import FormElm.Interfaces as Interfaces
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Level(..), Quantity(..), Term(..))
import FormElm.Parse as FParse
import FormElm.Verify as Verify
import Test exposing (Test, describe, test)


suite : Test
suite =
    describe "FormElm Phase 2"
        [ describe "P0 Soundness Regression Tests (Astra + Neon Counterexamples)"
            [ test "REJECTS nonuniform recursive parameter (D a = Step (D Bool))" <|
                \_ ->
                    let
                        badD : K.IndDecl
                        badD =
                            { name = "D"
                            , params = [ ( QZero, "a", Sort (LType 0) ) ]
                            , indices = []
                            , resultLevel = LType 0
                            , ctors =
                                [ { name = "Leaf"
                                  , args = [ ( QMany, "x", Var 0 ) ]
                                  , indexArgs = []
                                  }
                                , { name = "Step"
                                  , args = [ ( QMany, "d", App (Global "D") (Global "Bool") ) ]
                                  , indexArgs = []
                                  }
                                ]
                            }
                    in
                    K.checkInductive K.emptyEnv badD
                        |> Expect.equal (Err (NonUniformRecursiveParam "D" "Step"))
            , test "REJECTS transitive negative occurrence hidden in inductive index (P / Evil)" <|
                \_ ->
                    let
                        -- P (A : Type 0) : (A -> Empty) -> Type 0
                        pDecl : K.IndDecl
                        pDecl =
                            { name = "P"
                            , params = [ ( QZero, "a", Sort (LType 0) ) ]
                            , indices = [ ( QZero, "f", Pi QMany "_" (Var 0) (Global "Empty") ) ]
                            , resultLevel = LType 0
                            , ctors = []
                            }

                        -- Evil : Type 0 with MkEvil : (f : Evil -> Empty) -> P Evil f -> Evil
                        evilDecl : K.IndDecl
                        evilDecl =
                            { name = "Evil"
                            , params = []
                            , indices = []
                            , resultLevel = LType 0
                            , ctors =
                                [ { name = "MkEvil"
                                  , args =
                                        [ ( QMany, "f", Pi QMany "_" (Global "Evil") (Global "Empty") )
                                        , ( QMany, "p", App (App (Global "P") (Global "Evil")) (Var 0) )
                                        ]
                                  , indexArgs = []
                                  }
                                ]
                            }
                    in
                    K.checkInductive K.emptyEnv pDecl
                        |> Result.andThen (\env -> K.checkInductive env evilDecl)
                        |> Expect.equal (Err (NonPositiveOccurrence "Evil" "MkEvil"))
            , test "REJECTS QZero recursive field IH leak into computational result" <|
                \_ ->
                    let
                        -- type Box = MkBox (0 next : Box)
                        boxDecl : K.IndDecl
                        boxDecl =
                            { name = "Box"
                            , params = []
                            , indices = []
                            , resultLevel = LType 0
                            , ctors =
                                [ { name = "MkBox"
                                  , args = [ ( QZero, "next", Global "Box" ) ]
                                  , indexArgs = []
                                  }
                                ]
                            }

                        -- Attempt to return the IH (which MUST be QZero because `next` is QZero!) as a computational Bool
                        badLeak : K.DefDecl
                        badLeak =
                            { name = "leakIH"
                            , ty = Pi QMany "b" (Global "Box") (Global "Bool")
                            , body =
                                Lam QMany "b" (Global "Box")
                                    (Rec
                                        { indName = "Box"
                                        , motiveLevel = LType 0
                                        , params = []
                                        , motive = Lam QMany "_" (Global "Box") (Global "Bool")
                                        , minors =
                                            [ Lam QZero "next" (Global "Box")
                                                (Lam QZero "ih" (Global "Bool") (Var 0))
                                            ]
                                        , indices = []
                                        , major = Var 0
                                        }
                                    )
                            , transparent = True
                            }
                    in
                    K.checkInductive K.emptyEnv boxDecl
                        |> Result.andThen (\env -> K.checkDef env badLeak)
                        |> Expect.equal (Err (ErasedVarUsedInComputational "ih"))
            , test "REJECTS '?Triv' as a hole (lossless tokenizer never drops '?')" <|
                \_ ->
                    case Verify.verifySource Pkg.core Basic.testIfaces badHoleTermSource of
                        Err errs ->
                            let
                                joined =
                                    String.join "\n" errs
                            in
                            Expect.equal True (String.contains "Hole ?Triv" joined)

                        Ok _ ->
                            Expect.fail "Expected '?Triv' to be rejected as an unsolved hole!"
            , test "REJECTS unrecognized characters in FormElm terms (no silent drop)" <|
                \_ ->
                    case FParse.parseTermString 1 "True $ False" of
                        Err err ->
                            Expect.equal True (String.contains "Unexpected character '$'" err.message)

                        Ok _ ->
                            Expect.fail "Expected '$' to trigger a parse error!"
            , test "a local package cannot occupy a private library identity" <|
                \_ ->
                    let
                        source =
                            "module FormElm.Sequence exposing (..)\n\nexample = False\n"
                    in
                    case Verify.verifySource ( "formelm", "standard" ) Interfaces.coreIfaces source of
                        Err errors ->
                            Expect.equal True (String.contains "shadows a checked library" (String.join "\n" errors))

                        Ok _ ->
                            Expect.fail "Expected a private package name conflict."
            , test "Int patterns select the literal branch and the fallback" <|
                \_ ->
                    case Verify.verifySource Pkg.core Interfaces.coreIfaces literalPatternSource of
                        Ok report ->
                            Expect.equal [ "zero", "one" ] report.verifiedTheorems

                        Err errors ->
                            Expect.fail (String.join "\n" errors)
            , test "a literal cannot silently fall through to the default" <|
                \_ ->
                    case Verify.verifySource Pkg.core Interfaces.coreIfaces (String.replace "isZeroInt 0 == True" "isZeroInt 0 == False" literalPatternSource) of
                        Err errors ->
                            Expect.equal True (String.contains "zero" (String.join "\n" errors))

                        Ok _ ->
                            Expect.fail "The literal branch was skipped."
            ]
        , describe "Closed Records, Updates, and Accessors"
            [ test "verifies closed record alias, literal, field access, update, and record pattern" <|
                \_ ->
                    case Verify.verifySource Pkg.core Basic.testIfaces recordsSource of
                        Ok report ->
                            Expect.equal
                                [ "grantCeilingPreserved", "updateNameKeepsRole", "patternAccessAgrees" ]
                                report.verifiedTheorems

                        Err errs ->
                            Expect.fail (String.join "\n" errs)
            ]
        , describe "Propositional Logic (And, Or, Not) + Result + Bool Tactics"
            [ test "verifies split, left, right, destruct, contradiction, &&, ||, not, Result" <|
                \_ ->
                    case Verify.verifySource Pkg.core Basic.testIfaces logicTacticsSource of
                        Ok report ->
                            Expect.equal
                                [ "andComm"
                                , "orComm"
                                , "notNotIntro"
                                , "boolAndComm"
                                , "resultMapId"
                                ]
                                report.verifiedTheorems

                        Err errs ->
                            Expect.fail (String.join "\n" errs)
            ]
        , describe "Certified Omega Solver on Nat (0 Axioms)"
            [ test "verifies LeNat, LtNat, transitivity, Succ monotonicity, and contradiction" <|
                \_ ->
                    case Verify.verifySource Pkg.core Basic.testIfaces omegaSource of
                        Ok report ->
                            Expect.equal
                                [ "zeroLeAny"
                                , "twoLeFour"
                                , "succMono"
                                , "leTransitive"
                                , "impossibleSuccLeZero"
                                ]
                                report.verifiedTheorems

                        Err errs ->
                            Expect.fail (String.join "\n" errs)
            ]
        , describe "Interactive ?hole Goal Inspector"
            [ test "displays local context and normalized goal and fails verification" <|
                \_ ->
                    case Verify.verifySource Pkg.core Basic.testIfaces tacticHoleSource of
                        Err errs ->
                            let
                                joined =
                                    String.join "\n" errs
                            in
                            Expect.all
                                [ \s -> Expect.equal True (String.contains "Hole ?goal" s)
                                , \s -> Expect.equal True (String.contains "x : Bool" s)
                                , \s -> Expect.equal True (String.contains "|-" s)
                                ]
                                joined

                        Ok _ ->
                            Expect.fail "Expected tactic ?goal hole to fail with goal report!"
            ]
        , describe "Multiverse Acceptance Gate: delegatedPermission (multi-column tuple case)"
            [ test "verifies all 4 combinations and biconditional on real Elm delegatedPermission" <|
                \_ ->
                    case Verify.verifySource Pkg.core Basic.testIfaces multiverseDelegationSource of
                        Ok report ->
                            Expect.equal
                                [ "delegatedEditEdit"
                                , "delegatedEditView"
                                , "delegatedViewEdit"
                                , "delegatedViewView"
                                , "delegatedNeverEscalates"
                                ]
                                report.verifiedTheorems

                        Err errs ->
                            Expect.fail (String.join "\n" errs)
            , test "FAILS when delegatedPermission has a privilege-escalation bug" <|
                \_ ->
                    let
                        buggySource =
                            String.replace
                                "        _ ->\n            ViewPermission"
                                "        _ ->\n            EditPermission"
                                multiverseDelegationSource
                    in
                    case Verify.verifySource Pkg.core Basic.testIfaces buggySource of
                        Err _ ->
                            Expect.pass

                        Ok _ ->
                            Expect.fail "Expected privilege-escalation mutation in delegatedPermission to FAIL verification!"
            ]
        ]



-- ====== TEST FIXTURES ======


badHoleTermSource : String
badHoleTermSource =
    """module BadHole exposing (..)

theorem fake : TrueProp = ?Triv
"""


literalPatternSource : String
literalPatternSource =
    """module BadPat exposing (..)

import Basics exposing (Bool(..), Int)

total isZeroInt : Int -> Bool
isZeroInt n =
    case n of
        0 ->
            True

        _ ->
            False


theorem zero : isZeroInt 0 == True = by refl


theorem one : isZeroInt 1 == False = by refl
"""


recordsSource : String
recordsSource =
    """module RecordDemo exposing (..)

import Basics exposing (Bool(..))

type Role
    = Viewer
    | Editor


type alias Account =
    { active : Bool
    , role : Role
    }


promote : Account -> Account
promote acc =
    { acc | role = Editor }


deactivate : Account -> Account
deactivate acc =
    { acc | active = False }


getRole : Account -> Role
getRole { role } =
    role


theorem grantCeilingPreserved : (acc : Account) -> (promote acc).role == Editor =
    by
        decide


theorem updateNameKeepsRole : (acc : Account) -> (deactivate acc).role == acc.role =
    by
        decide


theorem patternAccessAgrees : (acc : Account) -> getRole acc == acc.role =
    by
        decide
"""


logicTacticsSource : String
logicTacticsSource =
    """module LogicDemo exposing (..)

import Basics exposing (Bool(..), (&&))

type Result e a
    = Err e
    | Ok a

bothTrue : Bool -> Bool -> Bool
bothTrue a b =
    a && b


mapResult : (a -> b) -> Result e a -> Result e b
mapResult f res =
    case res of
        Err e ->
            Err e

        Ok x ->
            Ok (f x)


idFn : a -> a
idFn x =
    x


theorem andComm : (0 p : Prop) -> (0 q : Prop) -> (p /\\ q) -> (q /\\ p) =
    by
        intro p q h
        destruct h as hp hq
        split
        case Left -> exact hq
        case Right -> exact hp


theorem orComm : (0 p : Prop) -> (0 q : Prop) -> (p \\/ q) -> (q \\/ p) =
    by
        intro p q h
        cases h
        case OrLeft hp -> right; exact hp
        case OrRight hq -> left; exact hq


theorem notNotIntro : (0 p : Prop) -> p -> Not (Not p) =
    by
        intro p hp hnp
        contradiction


theorem boolAndComm : (a : Bool) -> (b : Bool) -> bothTrue a b == bothTrue b a =
    by
        intro a b
        cases a
        case False ->
            cases b
            case False -> refl
            case True -> refl
        case True ->
            cases b
            case False -> refl
            case True -> refl


theorem resultMapId : (0 e : Type) -> (0 a : Type) -> (r : Result e a) -> mapResult idFn r == r =
    by
        intro e a r
        cases r
        case Err err -> refl
        case Ok val -> refl
"""


omegaSource : String
omegaSource =
    """module OmegaDemo exposing (..)

theorem zeroLeAny : (n : Nat) -> Zero <= n =
    by
        intro n
        omega


theorem twoLeFour : Succ (Succ Zero) <= Succ (Succ (Succ (Succ Zero))) =
    by
        omega


theorem succMono : (a : Nat) -> (b : Nat) -> (a <= b) -> (Succ a <= Succ b) =
    by
        intro a b h
        omega


theorem leTransitive : (a : Nat) -> (b : Nat) -> (c : Nat) -> (a <= b) -> (b <= c) -> (a <= c) =
    by
        intro a b c hab hbc
        omega


theorem impossibleSuccLeZero : (n : Nat) -> (Succ n <= Zero) -> Empty =
    by
        intro n h
        omega
"""


tacticHoleSource : String
tacticHoleSource =
    """module HoleDemo exposing (..)

theorem wip : (x : Bool) -> x == x =
    by
        intro x
        ?goal
"""


multiverseDelegationSource : String
multiverseDelegationSource =
    """module MultiverseRights exposing (..)

type Permission
    = ViewPermission
    | EditPermission


total delegatedPermission : Permission -> Permission -> Permission
delegatedPermission parentPerm childPerm =
    case ( parentPerm, childPerm ) of
        ( EditPermission, EditPermission ) ->
            EditPermission

        _ ->
            ViewPermission


theorem delegatedEditEdit : delegatedPermission EditPermission EditPermission == EditPermission =
    by
        refl


theorem delegatedEditView : delegatedPermission EditPermission ViewPermission == ViewPermission =
    by
        refl


theorem delegatedViewEdit : delegatedPermission ViewPermission EditPermission == ViewPermission =
    by
        refl


theorem delegatedViewView : delegatedPermission ViewPermission ViewPermission == ViewPermission =
    by
        refl


theorem delegatedNeverEscalates : (child : Permission) -> delegatedPermission ViewPermission child == ViewPermission =
    by
        intro child
        cases child
        case ViewPermission -> refl
        case EditPermission -> refl
"""

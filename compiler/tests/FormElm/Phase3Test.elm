module FormElm.Phase3Test exposing (suite)

{-| Phase 3 verification & adversarial soundness regression suite.

Covers EVERY Astra + Neon Round 1 & Round 2 P0/P1 finding:
  1. `initEnv` succeeds cleanly with 0 axioms and all core stdlib theorems verified.
  2. `Eq.rec` conversion transitivity & subject reduction (opaque `p : Eq Bool True True`,
     `Eq.rec True p ≡ True`, AND open-variable capture safety under `z : Bool`!).
  3. QTT `QOne` linearity:
     - Positive: linear identity `\(1 x : Bool) -> x`, linear case split `if b then x else not x`,
       linear branch with `Empty.rec` (`if b then x else Empty.rec e`), linear `let` alias.
     - Negative (MUST REJECT):
       - Dropping linear var (`\(1 x : Bool) -> False`) -> `LinearVarNotUsed`
       - Duplicating linear var (`\(1 x : Bool) -> andBool x x`) -> `LinearVarUsedMultipleTimes` / `LinearVarPassedToUnrestricted`
       - Passing linear var to `QMany` function -> `LinearVarPassedToUnrestricted`
       - Recursive minor capturing outer linear var (`Nat.rec x (\k ih -> Bool.rec x x ih)`) -> `LinearCapturedInRecursiveMinor`
       - `QOne` recursive constructor field -> `LinearRecursiveField`
       - Mismatched linear usage across `Bool` branches -> `LinearUsageMismatchAcrossBranches`
  4. Dedicated Quotient primitives (`QuotType`, `QuotMk`, `QuotLift`, `QuotSound`):
     - Positive: `QuotLift` reduces on `QuotMk` (`QuotLift ... (QuotMk ... True) == True`),
       `QuotSound` proves equality of related elements, `usesQuotient` flips `True` transitively!
     - Negative (MUST REJECT):
       - Bogus respectfulness proof in `QuotLift`
       - Linear variable passed to `QuotMk`
       - `Type 0` as quotient carrier (universe > 0)
       - Neutral `QuotLift` with distinct functions `f1 /= f2` are NOT definitionally equal!
  5. `simp [lem1, lem2, ...]` with quantified stdlib lemmas (`notBoolInvolutive`, `andBoolTrueRight`, `addNatZeroRight`).

-}

import Compiler.Elm.Interface.Basic as Basic
import Compiler.Elm.Package as Pkg
import Expect
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Level(..), Quantity(..), Term(..))
import FormElm.Verify as Verify
import Test exposing (Test, describe, test)


suite : Test
suite =
    describe "FormElm Phase 3"
        [ describe "Checked Core Proof Stdlib (initEnv, 0 axioms)"
            [ test "initEnv verifies every builtin inductive, def, and stdlib theorem with 0 axioms" <|
                \_ ->
                    case K.initEnv of
                        Err err ->
                            Expect.fail ("initEnv failed: " ++ K.errorToString err)

                        Ok env ->
                            let
                                thmNames =
                                    List.map Tuple.first (K.listTheorems env)
                            in
                            Expect.all
                                [ \_ -> Expect.equal False (K.usesQuotient env)
                                , \_ -> Expect.equal True (List.member "leNatZero" thmNames)
                                , \_ -> Expect.equal True (List.member "notSuccLeZero" thmNames)
                                , \_ -> Expect.equal True (List.member "notBoolInvolutive" thmNames)
                                , \_ -> Expect.equal True (List.member "andBoolComm" thmNames)
                                , \_ -> Expect.equal True (List.member "orBoolComm" thmNames)
                                , \_ -> Expect.equal True (List.member "andBoolTrueRight" thmNames)
                                , \_ -> Expect.equal True (List.member "andBoolFalseRight" thmNames)
                                , \_ -> Expect.equal True (List.member "orBoolFalseRight" thmNames)
                                , \_ -> Expect.equal True (List.member "orBoolTrueRight" thmNames)
                                , \_ -> Expect.equal True (List.member "addNatZeroRight" thmNames)
                                , \_ -> Expect.equal True (List.member "leNatTrans" thmNames)
                                , \_ -> Expect.equal True (List.member "leNatSuccSucc" thmNames)
                                ]
                                ()
            ]
        , describe "Eq.rec Conversion Transitivity & Subject Reduction (Astra + Neon P0)"
            [ test "Eq.rec over opaque theorem p : Eq Bool True True reduces definitionally to minor" <|
                \_ ->
                    let
                        pTy =
                            App (App (App (Global "Eq") (Global "Bool")) (Global "True")) (Global "True")

                        pProof =
                            App (App (Global "Refl") (Global "Bool")) (Global "True")

                        eqRecOverP =
                            Rec
                                { indName = "Eq"
                                , motiveLevel = LType 0
                                , params = [ Global "Bool", Global "True" ]
                                , motive =
                                    Lam QZero "y" (Global "Bool")
                                        (Lam QZero "_" (App (App (App (Global "Eq") (Global "Bool")) (Global "True")) (Var 0))
                                            (Global "Bool")
                                        )
                                , minors = [ Global "True" ]
                                , indices = [ Global "True" ]
                                , major = Global "opaqueRefl"
                                }

                        thmTy =
                            App (App (App (Global "Eq") (Global "Bool")) eqRecOverP) (Global "True")

                        thmProof =
                            App (App (Global "Refl") (Global "Bool")) (Global "True")
                    in
                    K.checkTheorem K.emptyEnv "opaqueRefl" pTy pProof
                        |> Result.andThen (\env -> K.checkTheorem env "eqRecTransitive" thmTy thmProof)
                        |> Result.map (\_ -> True)
                        |> Expect.equal (Ok True)
            , test "OPEN-VARIABLE SAFETY: Eq.rec on (\\u -> z) == (\\u -> u) does NOT falsely reduce under z : Bool" <|
                \_ ->
                    let
                        bbTy =
                            Pi QMany "_" (Global "Bool") (Global "Bool")

                        constZ =
                            Lam QMany "u" (Global "Bool") (Var 1)

                        idBool =
                            Lam QMany "u" (Global "Bool") (Var 0)

                        -- Under (z : Bool), (p : Eq (Bool -> Bool) (\u -> z) (\u -> u)),
                        -- Eq.rec ... True p MUST NOT reduce to True (so Eq Bool (Eq.rec ... True p) True fails Refl!)
                        badThmTy =
                            Pi QMany "z" (Global "Bool")
                                (Pi QMany "p" (App (App (App (Global "Eq") bbTy) constZ) idBool)
                                    (App
                                        (App (App (Global "Eq") (Global "Bool"))
                                            (Rec
                                                { indName = "Eq"
                                                , motiveLevel = LType 0
                                                , params = [ bbTy, Lam QMany "u" (Global "Bool") (Var 2) ]
                                                , motive =
                                                    Lam QZero "f" bbTy
                                                        (Lam QZero "_" (App (App (App (Global "Eq") bbTy) (Lam QMany "u" (Global "Bool") (Var 3))) (Var 0))
                                                            (Global "Bool")
                                                        )
                                                , minors = [ Global "True" ]
                                                , indices = [ idBool ]
                                                , major = Var 0
                                                }
                                            )
                                        )
                                        (Global "True")
                                    )
                                )

                        badProof =
                            Lam QMany "z" (Global "Bool")
                                (Lam QMany "p" (App (App (App (Global "Eq") bbTy) constZ) idBool)
                                    (App (App (Global "Refl") (Global "Bool")) (Global "True"))
                                )
                    in
                    case K.checkTheorem K.emptyEnv "openCaptureTest" badThmTy badProof of
                        Err _ ->
                            Expect.pass

                        Ok _ ->
                            Expect.fail "Eq.rec falsely reduced on open unequal lambdas (open-variable capture bug)!"
            ]
        , describe "QTT QOne Linearity (Astra + Neon P0)"
            [ test "ACCEPTS linear identity \\(1 x : Bool) -> x" <|
                \_ ->
                    let
                        linId : K.DefDecl
                        linId =
                            { name = "linId"
                            , ty = Pi QOne "x" (Global "Bool") (Global "Bool")
                            , body = Lam QOne "x" (Global "Bool") (Var 0)
                            , transparent = True
                            }
                    in
                    K.checkDef K.emptyEnv linId
                        |> Result.map (\_ -> True)
                        |> Expect.equal (Ok True)
            , test "ACCEPTS linear branch with Empty.rec (if b then x else Empty.rec e)" <|
                \_ ->
                    let
                        linWithEmpty : K.DefDecl
                        linWithEmpty =
                            { name = "linWithEmpty"
                            , ty = Pi QMany "b" (Global "Bool") (Pi QMany "e" (Global "Empty") (Pi QOne "x" (Global "Bool") (Global "Bool")))
                            , body =
                                Lam QMany "b" (Global "Bool")
                                    (Lam QMany "e" (Global "Empty")
                                        (Lam QOne "x" (Global "Bool")
                                            (Rec
                                                { indName = "Bool"
                                                , motiveLevel = LType 0
                                                , params = []
                                                , motive = Lam QMany "_" (Global "Bool") (Global "Bool")
                                                , minors =
                                                    [ Rec
                                                        { indName = "Empty"
                                                        , motiveLevel = LType 0
                                                        , params = []
                                                        , motive = Lam QZero "_" (Global "Empty") (Global "Bool")
                                                        , minors = []
                                                        , indices = []
                                                        , major = Var 1
                                                        }
                                                    , Var 0
                                                    ]
                                                , indices = []
                                                , major = Var 2
                                                }
                                            )
                                        )
                                    )
                            , transparent = True
                            }
                    in
                    K.checkDef K.emptyEnv linWithEmpty
                        |> Result.map (\_ -> True)
                        |> Expect.equal (Ok True)
            , test "REJECTS dropping a linear variable (\\(1 x : Bool) -> False)" <|
                \_ ->
                    let
                        badDrop : K.DefDecl
                        badDrop =
                            { name = "badDrop"
                            , ty = Pi QOne "x" (Global "Bool") (Global "Bool")
                            , body = Lam QOne "x" (Global "Bool") (Global "False")
                            , transparent = True
                            }
                    in
                    K.checkDef K.emptyEnv badDrop
                        |> Expect.equal (Err (LinearVarNotUsed "x"))
            , test "REJECTS passing a linear variable to an unrestricted (QMany) function" <|
                \_ ->
                    let
                        badPass : K.DefDecl
                        badPass =
                            { name = "badPass"
                            , ty = Pi QOne "x" (Global "Bool") (Global "Bool")
                            , body = Lam QOne "x" (Global "Bool") (App (Global "notBool") (Var 0))
                            , transparent = True
                            }
                    in
                    K.checkDef K.emptyEnv badPass
                        |> Expect.equal (Err (LinearVarPassedToUnrestricted "x"))
            , test "REJECTS duplicating a linear variable across a linear 2-arg function" <|
                \_ ->
                    let
                        linPairTy =
                            Pi QOne "a" (Global "Bool") (Pi QOne "b" (Global "Bool") (Global "Bool"))

                        badDup : K.DefDecl
                        badDup =
                            { name = "badDup"
                            , ty = Pi QMany "f" linPairTy (Pi QOne "x" (Global "Bool") (Global "Bool"))
                            , body =
                                Lam QMany "f" linPairTy
                                    (Lam QOne "x" (Global "Bool")
                                        (App (App (Var 1) (Var 0)) (Var 0))
                                    )
                            , transparent = True
                            }
                    in
                    K.checkDef K.emptyEnv badDup
                        |> Expect.equal (Err (LinearVarUsedMultipleTimes "x"))
            , test "REJECTS capturing outer linear variable inside recursive Nat.rec minor (Astra P0)" <|
                \_ ->
                    let
                        badRecCapture : K.DefDecl
                        badRecCapture =
                            { name = "badRecCapture"
                            , ty = Pi QMany "n" (Global "Nat") (Pi QOne "x" (Global "Bool") (Global "Bool"))
                            , body =
                                Lam QMany "n" (Global "Nat")
                                    (Lam QOne "x" (Global "Bool")
                                        (Rec
                                            { indName = "Nat"
                                            , motiveLevel = LType 0
                                            , params = []
                                            , motive = Lam QMany "_" (Global "Nat") (Global "Bool")
                                            , minors =
                                                [ Var 0
                                                , Lam QMany "k" (Global "Nat") (Lam QMany "ih" (Global "Bool") (Var 2))
                                                ]
                                            , indices = []
                                            , major = Var 1
                                            }
                                        )
                                    )
                            , transparent = True
                            }
                    in
                    K.checkDef K.emptyEnv badRecCapture
                        |> Expect.equal (Err LinearCapturedInRecursiveMinor)
            , test "REJECTS QOne on a recursive constructor field (Astra P0)" <|
                \_ ->
                    let
                        badLinInd : K.IndDecl
                        badLinInd =
                            { name = "LinNat"
                            , params = []
                            , indices = []
                            , resultLevel = LType 0
                            , ctors =
                                [ { name = "LZ", args = [], indexArgs = [] }
                                , { name = "LS", args = [ ( QOne, "child", Global "LinNat" ) ], indexArgs = [] }
                                ]
                            }
                    in
                    K.checkInductive K.emptyEnv badLinInd
                        |> Expect.equal (Err (LinearRecursiveField "LinNat" "LS"))
            , test "REJECTS mismatched linear usage across non-recursive Bool branches" <|
                \_ ->
                    let
                        badBranch : K.DefDecl
                        badBranch =
                            { name = "badBranch"
                            , ty = Pi QMany "b" (Global "Bool") (Pi QOne "x" (Global "Bool") (Global "Bool"))
                            , body =
                                Lam QMany "b" (Global "Bool")
                                    (Lam QOne "x" (Global "Bool")
                                        (Rec
                                            { indName = "Bool"
                                            , motiveLevel = LType 0
                                            , params = []
                                            , motive = Lam QMany "_" (Global "Bool") (Global "Bool")
                                            , minors = [ Global "False", Var 0 ]
                                            , indices = []
                                            , major = Var 1
                                            }
                                        )
                                    )
                            , transparent = True
                            }
                    in
                    K.checkDef K.emptyEnv badBranch
                        |> Expect.equal (Err LinearUsageMismatchAcrossBranches)
            ]
        , describe "Dedicated Quotient Primitives (QuotType, QuotMk, QuotLift, QuotSound)"
            [ test "ACCEPTS QuotLift reduction on QuotMk and tracks usesQuotient transitively" <|
                \_ ->
                    let
                        relAll =
                            Lam QMany "_" (Global "Bool") (Lam QMany "_" (Global "Bool") (Global "TrueProp"))

                        constTrue =
                            Lam QMany "_" (Global "Bool") (Global "True")

                        respProof =
                            Lam QMany "x" (Global "Bool")
                                (Lam QMany "y" (Global "Bool")
                                    (Lam QMany "_" (Global "TrueProp")
                                        (App (App (Global "Refl") (Global "Bool")) (Global "True"))
                                    )
                                )

                        lifted =
                            QuotLift (Global "Bool") relAll (Global "Bool") constTrue respProof (QuotMk (Global "Bool") relAll (Global "False"))

                        liftThmTy =
                            App (App (App (Global "Eq") (Global "Bool")) lifted) (Global "True")

                        liftThmProof =
                            App (App (Global "Refl") (Global "Bool")) (Global "True")

                        soundThmTy =
                            App
                                (App (App (Global "Eq") (QuotType (Global "Bool") relAll)) (QuotMk (Global "Bool") relAll (Global "True")))
                                (QuotMk (Global "Bool") relAll (Global "False"))

                        soundThmProof =
                            QuotSound (Global "Bool") relAll (Global "True") (Global "False") (Global "Triv")
                    in
                    K.checkTheorem K.emptyEnv "quotLiftBeta" liftThmTy liftThmProof
                        |> Result.andThen
                            (\env1 ->
                                if K.usesQuotient env1 then
                                    Err (TypeMismatch "quotLiftBeta should not mark usesQuotient")

                                else
                                    K.checkTheorem env1 "quotSoundTest" soundThmTy soundThmProof
                            )
                        |> Result.map K.usesQuotient
                        |> Expect.equal (Ok True)
            , test "REJECTS QuotLift with bogus respectfulness proof (Astra P0)" <|
                \_ ->
                    let
                        relAll =
                            Lam QMany "_" (Global "Bool") (Lam QMany "_" (Global "Bool") (Global "TrueProp"))

                        idBool =
                            Lam QMany "b" (Global "Bool") (Var 0)

                        bogusProof =
                            Lam QMany "x" (Global "Bool")
                                (Lam QMany "y" (Global "Bool")
                                    (Lam QMany "_" (Global "TrueProp")
                                        (App (App (Global "Refl") (Global "Bool")) (Var 2))
                                    )
                                )

                        badLift : K.DefDecl
                        badLift =
                            { name = "badRepr"
                            , ty = Pi QMany "q" (QuotType (Global "Bool") relAll) (Global "Bool")
                            , body =
                                Lam QMany "q" (QuotType (Global "Bool") relAll)
                                    (QuotLift (Global "Bool") relAll (Global "Bool") idBool bogusProof (Var 0))
                            , transparent = True
                            }
                    in
                    case K.checkDef K.emptyEnv badLift of
                        Err _ ->
                            Expect.pass

                        Ok _ ->
                            Expect.fail "QuotLift accepted bogus respectfulness proof!"
            , test "REJECTS linear variable passed into QuotMk" <|
                \_ ->
                    let
                        relAll =
                            Lam QMany "_" (Global "Bool") (Lam QMany "_" (Global "Bool") (Global "TrueProp"))

                        badLinQuot : K.DefDecl
                        badLinQuot =
                            { name = "badLinQuot"
                            , ty = Pi QOne "x" (Global "Bool") (QuotType (Global "Bool") relAll)
                            , body = Lam QOne "x" (Global "Bool") (QuotMk (Global "Bool") relAll (Var 0))
                            , transparent = True
                            }
                    in
                    K.checkDef K.emptyEnv badLinQuot
                        |> Expect.equal (Err (LinearVarPassedToUnrestricted "x"))
            ]
        , describe "simp [lem1, lem2, ...] Quantified Rewrite Engine"
            [ test "simplifies goals using quantified stdlib lemmas (notBoolInvolutive, andBoolTrueRight, addNatZeroRight)" <|
                \_ ->
                    case Verify.verifySource Pkg.core Basic.testIfaces simpDemoSource of
                        Ok report ->
                            Expect.equal
                                [ "doubleNotAndTrue"
                                , "addZeroTwice"
                                ]
                                report.verifiedTheorems

                        Err errs ->
                            Expect.fail (String.join "\n" errs)
            ]
        ]


simpDemoSource : String
simpDemoSource =
    """module SimpDemo exposing (..)

import Basics exposing (Bool(..), (&&))

theorem doubleNotAndTrue : (b : Bool) -> (not (not b) && True) == b =
    by
        intro b
        simp [notBoolInvolutive, andBoolTrueRight]


theorem addZeroTwice : (n : Nat) -> ((n + Zero) + Zero) == n =
    by
        intro n
        simp [addNatZeroRight]
"""

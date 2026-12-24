module FormElm.ElabTest exposing (suite)

import Expect
import FormElm.Elab as Elab
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Level(..), Quantity(..), Term(..))
import FormElm.Surface exposing (STerm(..))
import Test exposing (Test, describe, test)


suite : Test
suite =
    describe "Application under a computed premise"
        [ test "only a visible Pi yields its instantiated codomain under a binder" <|
            \_ ->
                let
                    predicate transparent body =
                        K.checkDef K.emptyEnv { name = "Every", ty = Sort LProp, body = body, transparent = transparent }

                    every =
                        Pi QZero "P" (Sort LProp) (Var 0)

                    premise =
                        Global "Every"

                    ctx =
                        Elab.extendElabCtx "h" QZero premise
                            (Elab.extendElabCtx "p" QZero (Sort LProp) Elab.emptyElabCtx)

                    infer env scope =
                        Elab.inferCoreInElabCtx env scope (App (Var 0) (Var 1))

                    rejected =
                        Err "Application of non-function during elaboration"
                in
                case ( predicate True every, predicate False every, predicate True (Global "TrueProp") ) of
                    ( Ok visible, Ok opaque, Ok ordinary ) ->
                        Expect.all
                            [ \_ -> Expect.equal (Ok (Var 1)) (infer visible ctx)
                            , \_ -> Expect.equal rejected (infer opaque ctx)
                            , \_ -> Expect.equal rejected (infer ordinary ctx)
                            , \_ -> Expect.equal rejected (infer visible { ctx | proofFuel = 0 })
                            ]
                            ()

                    _ ->
                        Expect.fail "Expected checked proposition definitions."
        , test "a lambda keeps the exposed binder quantity under the current fuel limit" <|
            \_ ->
                let
                    p =
                        Global "TrueProp"

                    identity q =
                        Pi q "proof" p p

                    elaborate transparent fuel body =
                        let
                            ctx =
                                Elab.emptyElabCtx
                        in
                        K.checkDef K.emptyEnv { name = "Predicate", ty = Sort LProp, body = body, transparent = transparent }
                            |> Result.mapError K.errorToString
                            |> Result.andThen
                                (\env ->
                                    Elab.elabTermWithExpected env { ctx | proofFuel = fuel } (Just (Global "Predicate"))
                                        (SFunction [ "x" ] (SVar "x"))
                                )

                    rejected =
                        Err "Unexpected argument 'x'. The signature has no more arrows."
                in
                Expect.all
                    [ \_ -> Expect.equal (Ok (Lam QZero "x" p (Var 0))) (elaborate True K.defaultFuel (identity QZero))
                    , \_ -> Expect.equal (Ok (Lam QMany "x" p (Var 0))) (elaborate True K.defaultFuel (identity QMany))
                    , \_ -> Expect.equal (Ok (Lam QOne "x" p (Var 0))) (elaborate True K.defaultFuel (identity QOne))
                    , \_ -> Expect.equal rejected (elaborate False K.defaultFuel (identity QZero))
                    , \_ -> Expect.equal rejected (elaborate True 0 (identity QZero))
                    , \_ -> Expect.equal rejected (elaborate True K.defaultFuel p)
                    ]
                    ()
        , test "kernel checks the argument of an application even when its result type is constant" <|
            \_ ->
                let
                    premise =
                        Global "Always"

                    always =
                        Pi QZero "n" (Global "Nat") (Global "TrueProp")

                    result arg env =
                        K.checkTheorem env "use"
                            (Pi QZero "h" premise (Global "TrueProp"))
                            (Lam QZero "h" premise (App (Var 0) arg))
                in
                case K.checkDef K.emptyEnv { name = "Always", ty = Sort LProp, body = always, transparent = True } of
                    Ok env ->
                        case ( result (Global "Zero") env, result (Global "True") env ) of
                            ( Ok _, Err (TypeMismatch _) ) ->
                                Expect.pass

                            _ ->
                                Expect.fail "Expected a Nat argument and rejection of Bool."

                    Err reason ->
                        Expect.fail (K.errorToString reason)
        ]

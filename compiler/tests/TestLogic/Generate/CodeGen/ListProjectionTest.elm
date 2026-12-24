module TestLogic.Generate.CodeGen.ListProjectionTest exposing (suite)

{-| The eco MLIR dialect reads the head and the tail of a cons cell with
`eco.project.list_head` and `eco.project.list_tail`. Each takes the cell as its
one operand and gives one result, and the tail, being a list, must be
`!eco.value`, the type of a boxed value. These tests check that every such op
that code generation emits has that shape, across many programs rather than a
hand-picked few.

The fixture is the standard catalogue of `SourceIR` test programs gathered by
`SourceIR.Suite.StandardTestSuites`. Two of its case modules hold fuzz tests,
whose programs can vary from run to run.

What the tests establish:

  - `suite`: for each program in the catalogue, that
    `TestLogic.TestPipeline.runToMlir` succeeds on it and that, in the MLIR
    module it generates, every `eco.project.list_head` and
    `eco.project.list_tail` op has exactly one operand and one result, and
    every head has a legal heap slot type and every tail is `!eco.value`, as
    `TestLogic.Generate.CodeGen.ListProjection.expectListProjection` describes.

Among what is not tested:

  - whether each head has the right legal slot type for its element;
  - the type of either op's operand;
  - whether a list is ever taken apart by some other operation.

-}

import Compiler.AST.SourceBuilder exposing (boolExpr, callExpr, caseExpr, ifExpr, intExpr, listExpr, makeModuleWithTypedDefsUnionsAliases, pAnything, pCons, pCtor, pVar, tLambda, tType, varExpr)
import Compiler.IR.Source as Src
import Expect
import Mlir.Mlir exposing (MlirOp, MlirType(..))
import SourceIR.Suite.StandardTestSuites as StandardTestSuites
import Test exposing (Test)
import TestLogic.Generate.CodeGen.Invariants exposing (extractResultTypes, findFuncOps, isEcoValueType, walkOpAndChildren)
import TestLogic.Generate.CodeGen.ListProjection exposing (expectListProjection)
import TestLogic.TestPipeline exposing (runToMlir)


{-| The test group that runs the list-projection shape check on every program
in the standard catalogue.
-}
suite : Test
suite =
    Test.describe "CGEN_021: List Projection"
        [ StandardTestSuites.expectSuite expectListProjection "passes list projection invariant"
        , Test.test "a literal True cons test unboxes the projected Boolean" <|
            \_ ->
                headTest "Bool" (boolExpr True) (pCtor "True" []) (intExpr 1) projectedBool
        , Test.test "a branch on a bound Bool unboxes its list head" <|
            \_ ->
                headTest "Bool" (boolExpr False) (pVar "x")
                    (ifExpr (varExpr "x") (intExpr 1) (intExpr 2))
                    projectedBool
        , Test.test "an integer head is read directly as i64" <|
            \_ ->
                headTest "Int" (intExpr 37) (pVar "x") (varExpr "x")
                    (\_ head -> extractResultTypes head == [ I64 ])
        ]


headTest : String -> Src.Expr -> Src.Pattern -> Src.Expr -> (List MlirOp -> MlirOp -> Bool) -> Expect.Expectation
headTest element example pattern value accepts =
    let
        src =
            makeModuleWithTypedDefsUnionsAliases "Test"
                [ { name = "inspect"
                  , args = [ pVar "xs" ]
                  , tipe = tLambda (tType "List" [ tType element [] ]) (tType "Int" [])
                  , body = caseExpr (varExpr "xs") [ ( pCons pattern pAnything, value ), ( pAnything, intExpr 0 ) ]
                  }
                , { name = "testValue"
                  , args = []
                  , tipe = tType "Int" []
                  , body = callExpr (varExpr "inspect") [ listExpr [ example ] ]
                  }
                ]
                []
                []

        reads fn =
            let
                ops =
                    walkOpAndChildren fn
            in
            List.filter (\op -> op.name == "eco.project.list_head") ops
                |> List.map (accepts ops)
    in
    case runToMlir src of
        Err err ->
            Expect.fail err

        Ok { mlirModule } ->
            case List.concatMap reads (findFuncOps mlirModule) of
                [] ->
                    Expect.fail "Expected a list head projection"

                checks ->
                    Expect.equal (List.repeat (List.length checks) True) checks


projectedBool : List MlirOp -> MlirOp -> Bool
projectedBool ops head =
    case head.results of
        [ ( slot, ty ) ] ->
            isEcoValueType ty
                && List.any
                    (\op -> op.name == "eco.unbox" && op.operands == [ slot ] && extractResultTypes op == [ I1 ])
                    ops

        _ ->
            False

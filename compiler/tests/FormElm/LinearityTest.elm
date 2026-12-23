module FormElm.LinearityTest exposing (suite)

import Expect
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Level(..), Quantity(..), Term(..))
import Test exposing (Test, describe, test)


suite : Test
suite =
    describe "Linearity at a closure boundary"
        [ test "returning a closure cannot consume an outer resource by contradiction" <|
            \_ ->
                K.checkDef K.emptyEnv (linear "drop" callback delayed)
                    |> Result.map (always ())
                    |> Expect.equal (Err (LinearVarNotUsed "x"))
        , test "inferred lambdas have the same boundary" <|
            \_ ->
                K.infer K.emptyEnv (Lam QOne "x" bool delayed)
                    |> Result.map (always ())
                    |> Expect.equal (Err (LinearVarNotUsed "x"))
        , test "a higher-order use of a callback does not run its impossible body" <|
            \_ ->
                let
                    use =
                        Pi QOne "cb" callback bool

                    decl =
                        { name = "passCallback"
                        , ty = Pi QMany "use" use (Pi QOne "x" bool bool)
                        , body = Lam QMany "use" use (Lam QOne "x" bool (App (Var 1) delayed))
                        , transparent = True
                        }
                in
                K.checkDef K.emptyEnv decl
                    |> Result.map (always ())
                    |> Expect.equal (Err (LinearVarNotUsed "x"))
        , test "a closure may capture a linear value it really uses" <|
            \_ ->
                K.checkDef K.emptyEnv (linear "keep" callback (Lam QMany "e" empty (Var 1)))
                    |> Result.map (always ())
                    |> Expect.equal (Ok ())
        , test "an impossible alternative may consume a field during branch entry" <|
            \_ ->
                checkChoice bool (Var 0) (Lam QZero "e" empty (absurd (Var 0)))
                    |> Expect.equal (Ok ())
        , test "returning another function from a minor stops the exception at that lambda" <|
            \_ ->
                checkChoice callback (Lam QMany "e" empty (Var 1)) (Lam QZero "p" empty delayed)
                    |> Expect.equal (Err LinearUsageMismatchAcrossBranches)
        ]


bool : Term
bool =
    Global "Bool"


empty : Term
empty =
    Global "Empty"


callback : Term
callback =
    Pi QMany "e" empty bool


delayed : Term
delayed =
    Lam QMany "e" empty (absurd (Var 0))


absurd : Term -> Term
absurd evidence =
    Rec
        { indName = "Empty"
        , motiveLevel = LType 0
        , params = []
        , motive = Lam QZero "_" empty bool
        , minors = []
        , indices = []
        , major = evidence
        }


linear : String -> Term -> Term -> K.DefDecl
linear name result body =
    { name = name
    , ty = Pi QOne "x" bool result
    , body = Lam QOne "x" bool body
    , transparent = True
    }


checkChoice : Term -> Term -> Term -> Result KernelError ()
checkChoice result available impossible =
    let
        choice =
            { name = "Choice"
            , params = []
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "Available", args = [], indexArgs = [] }
                , { name = "Unavailable", args = [ ( QZero, "proof", empty ) ], indexArgs = [] }
                ]
            }

        branches =
            Rec
                { indName = "Choice"
                , motiveLevel = LType 0
                , params = []
                , motive = Lam QMany "_" (Global "Choice") result
                , minors = [ available, impossible ]
                , indices = []
                , major = Var 1
                }

        definition =
            { name = "get"
            , ty = Pi QMany "c" (Global "Choice") (Pi QOne "x" bool result)
            , body = Lam QMany "c" (Global "Choice") (Lam QOne "x" bool branches)
            , transparent = True
            }
    in
    K.checkInductive K.emptyEnv choice
        |> Result.andThen (\env -> K.checkDef env definition)
        |> Result.map (always ())

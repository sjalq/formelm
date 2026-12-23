module FormElm.PositivityTest exposing (suite)

import Expect
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Level(..), Quantity(..), Term(..))
import Test exposing (Test, describe, test)


suite : Test
suite =
    describe "Nested occurrences in production kernel declarations"
        [ test "a uniform family can occur in a positive List parameter" <|
            \_ ->
                rose QMany (Var 0)
                    |> K.checkInductive K.emptyEnv
                    |> Result.map (K.parameterPositivity "Rose")
                    |> Expect.equal (Ok (Just [ True ]))
        , test "putting the same family in an index is rejected" <|
            \_ ->
                let
                    indexed =
                        { name = "Indexed"
                        , params = []
                        , indices = [ ( QZero, "i", Sort (LType 0) ) ]
                        , resultLevel = LType 0
                        , ctors = []
                        }

                    bad =
                        recursive (App (Global "Indexed") (Global "Bad"))
                in
                K.checkInductive K.emptyEnv indexed
                    |> Result.andThen (\env -> K.checkInductive env bad)
                    |> Expect.equal (Err (NonPositiveOccurrence "Bad" "MkBad"))
        , test "nested recursive arguments still require the original parameter" <|
            \_ ->
                rose QMany (Global "Bool")
                    |> K.checkInductive K.emptyEnv
                    |> Expect.equal (Err (NonUniformRecursiveParam "Rose" "Branch"))
        , test "a linear field cannot contain nested recursion" <|
            \_ ->
                rose QOne (Var 0)
                    |> K.checkInductive K.emptyEnv
                    |> Expect.equal (Err (LinearRecursiveField "Rose" "Branch"))
        , test "two function domains still block a recursive occurrence" <|
            \_ ->
                let
                    negate t =
                        Pi QMany "x" t (Global "Bool")
                in
                recursive (negate (negate (Global "Bad")))
                    |> K.checkInductive K.emptyEnv
                    |> Expect.equal (Err (NonPositiveOccurrence "Bad" "MkBad"))
        , test "a binder in the codomain increases the parameter depth" <|
            \_ ->
                let
                    base =
                        rose QMany (Var 0)

                    function =
                        Pi QMany "b" (Global "Bool") (App (Global "Rose") (Var 1))

                    declaration =
                        { base | ctors = [ { name = "Branch", args = [ ( QMany, "f", function ) ], indexArgs = [] } ] }
                in
                K.checkInductive K.emptyEnv declaration
                    |> Result.map (always ())
                    |> Expect.equal (Ok ())
        ]


recursive : Term -> K.IndDecl
recursive field =
    { name = "Bad"
    , params = []
    , indices = []
    , resultLevel = LType 0
    , ctors = [ { name = "MkBad", args = [ ( QMany, "child", field ) ], indexArgs = [] } ]
    }


rose : Quantity -> Term -> K.IndDecl
rose qty param =
    { name = "Rose"
    , params = [ ( QZero, "a", Sort (LType 0) ) ]
    , indices = []
    , resultLevel = LType 0
    , ctors =
        [ { name = "Leaf", args = [ ( QMany, "item", Var 0 ) ], indexArgs = [] }
        , { name = "Branch"
          , args = [ ( qty, "children", App (Global "List") (App (Global "Rose") param) ) ]
          , indexArgs = []
          }
        ]
    }

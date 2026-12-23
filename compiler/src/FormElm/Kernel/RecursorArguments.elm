module FormElm.Kernel.RecursorArguments exposing (Reducer, evaluate)

{-| The caller has already paid for the recursor. Evaluate its fields
from left to right, passing the remaining fuel to each child and finally
to the reduction rule.
-}

import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Error exposing (KernelError)
import FormElm.Kernel.EvaluationList as EvaluationList exposing (Evaluator)
import FormElm.Kernel.Recursor exposing (Call)
import FormElm.Kernel.Term exposing (RecApp)


type alias Reducer =
    Int -> Call -> Result KernelError ( Value, Int )


evaluate : Evaluator -> Reducer -> Int -> List Value -> RecApp -> Result KernelError ( Value, Int )
evaluate step reduce fuel env rec =
    let
        finish params motive minors indices ( major, remaining ) =
            reduce remaining (Call rec.indName rec.motiveLevel params motive minors indices major)
    in
    EvaluationList.evaluate step fuel env rec.params
        |> Result.andThen
            (\( params, afterParams ) ->
                step afterParams env rec.motive
                    |> Result.andThen
                        (\( motive, afterMotive ) ->
                            EvaluationList.evaluate step afterMotive env rec.minors
                                |> Result.andThen
                                    (\( minors, afterMinors ) ->
                                        EvaluationList.evaluate step afterMinors env rec.indices
                                            |> Result.andThen
                                                (\( indices, afterIndices ) ->
                                                    step afterIndices env rec.major
                                                        |> Result.andThen (finish params motive minors indices)
                                                )
                                    )
                        )
            )

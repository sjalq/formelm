module FormElm.Kernel.ExecutionLoop exposing (run, step)

{-| Evaluate terms and reduce recursors on explicit work stacks. Calls
from one stack into another use the preceding layer of the executor.
-}

import FormElm.Kernel.EvaluationWork as EvaluationWork
import FormElm.Kernel.Executor as Executor exposing (Job(..), Run)
import FormElm.Kernel.Iteration as Iteration
import FormElm.Kernel.RecursorWork as RecursorWork
import FormElm.Kernel.WorkLoop as WorkLoop


{-| Run one stack with callbacks supplied by the previous layer.
-}
step : Run -> Run
step next global resolve fuel job =
    let
        evaluate =
            Executor.term next global resolve
    in
    case job of
        Evaluate values syntax ->
            WorkLoop.execute
                (EvaluationWork.issue global evaluate (Executor.call next global resolve))
                fuel
                (Tuple.pair values syntax)

        Reduce request ->
            WorkLoop.execute (RecursorWork.begin resolve evaluate) fuel request


{-| Reject a callback that would exceed the available layers.
-}
run : Run
run =
    Iteration.close step Executor.stop

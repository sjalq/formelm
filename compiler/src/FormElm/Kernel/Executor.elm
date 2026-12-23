module FormElm.Kernel.Executor exposing (Global, Job(..), Resolve, Run, call, run, step, stop, term)

{-| Evaluation and recursor reduction are two requests to the same
machine. Both enter a checked instruction. A successful instruction can
use earlier answers from either kind of request.
-}

import FormElm.Kernel.Constructor as Constructor exposing (Metadata)
import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Evaluation as Evaluation
import FormElm.Kernel.EvaluationList exposing (Evaluator)
import FormElm.Kernel.Iteration as Iteration
import FormElm.Kernel.Recursor exposing (Call)
import FormElm.Kernel.RecursorArguments exposing (Reducer)
import FormElm.Kernel.Term exposing (Term)


type alias Global =
    String -> Value


type alias Resolve =
    String -> String -> Maybe Metadata


type Job
    = Evaluate (List Value) Term
    | Reduce Call


type alias Run =
    Global -> Resolve -> Int -> Job -> Result KernelError ( Value, Int )


term : Run -> Global -> Resolve -> Evaluator
term execute global resolve fuel env syntax =
    execute global resolve fuel (Evaluate env syntax)


call : Run -> Global -> Resolve -> Reducer
call execute global resolve fuel request =
    execute global resolve fuel (Reduce request)


step : Run -> Run
step next global resolve fuel job =
    let
        evaluate =
            term next global resolve

        reduce =
            call next global resolve
    in
    case job of
        Evaluate env syntax ->
            Evaluation.step global evaluate reduce fuel env syntax

        Reduce request ->
            Constructor.reduce resolve evaluate reduce fuel request


stop : Run
stop _ _ _ _ =
    Err OutOfFuel


run : Run
run =
    Iteration.close step stop

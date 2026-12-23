module FormElm.Kernel.EvaluationWork exposing (Job, begin, issue, run)

{-| Supply the same dispatch with operations for the explicit stack.
A job carries the local environment saved at the call site.
-}

import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Evaluation as Evaluation
import FormElm.Kernel.EvaluationList exposing (Evaluator)
import FormElm.Kernel.RecursorArguments exposing (Reducer)
import FormElm.Kernel.Term exposing (Term)
import FormElm.Kernel.Work exposing (Instruction(..), Run)


type alias Job =
    ( List Value, Term )


begin : (String -> Value) -> Evaluator -> Reducer -> Int -> List Value -> Term -> Instruction Job Value
begin global evaluate reduce fuel scope syntax =
    Evaluation.dispatch
        (\env remaining term resume -> Child remaining ( env, term ) resume)
        (\remaining env term -> Enter remaining ( env, term ))
        Return
        global
        evaluate
        reduce
        fuel
        scope
        syntax


issue : (String -> Value) -> Evaluator -> Reducer -> Int -> Job -> Instruction Job Value
issue global evaluate reduce fuel ( env, term ) =
    begin global evaluate reduce fuel env term


run : Evaluator -> Run Job Value
run evaluate fuel ( env, term ) =
    evaluate fuel env term

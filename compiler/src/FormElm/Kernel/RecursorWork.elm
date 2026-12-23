module FormElm.Kernel.RecursorWork exposing (after, begin, step)

{-| Suspend a demand for a recursive hypothesis on the work stack.
Even a minor that skips many hypotheses returns control to the loop
between fields. No continuation is run after an error.
-}

import FormElm.Kernel.Constructor as Constructor exposing (Metadata)
import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Error exposing (KernelError)
import FormElm.Kernel.EvaluationList exposing (Evaluator)
import FormElm.Kernel.Fields as Fields
import FormElm.Kernel.Hypothesis as Hypothesis
import FormElm.Kernel.Occurrence as Occurrence
import FormElm.Kernel.Recursor as Recursor exposing (Call)
import FormElm.Kernel.Selected as Selected
import FormElm.Kernel.Work exposing (Instruction(..))


after : (( Value, Int ) -> Instruction Call Value) -> Result KernelError ( Value, Int ) -> Instruction Call Value
after resume result =
    case result of
        Err reason ->
            Return (Err reason)

        Ok current ->
            Continue (\_ -> resume current)


step : Evaluator -> Call -> Fields.Step (Instruction Call Value)
step evaluate call resume =
    Hypothesis.applyWith (after resume) Child evaluate (Occurrence.occurs 0) call


begin : (String -> String -> Maybe Metadata) -> Evaluator -> Int -> Call -> Instruction Call Value
begin resolve evaluate =
    Recursor.dispatch Return
        (Constructor.computeWith Return (Selected.computeWith Return evaluate (step evaluate)) resolve)

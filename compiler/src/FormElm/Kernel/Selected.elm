module FormElm.Kernel.Selected exposing (compute, computeWith)

{-| The constructor lookup supplies the branch ordinal and owner.
The checked declaration supplies the recursive family and field types.
First apply the minor to the fields, then to the recursive hypotheses.
-}

import FormElm.Kernel.Application as Application
import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Direct as Direct
import FormElm.Kernel.Error exposing (KernelError)
import FormElm.Kernel.EvaluationList exposing (Evaluator)
import FormElm.Kernel.Fields as Fields
import FormElm.Kernel.Hypothesis as Hypothesis
import FormElm.Kernel.Minor as Minor exposing (Branch)
import FormElm.Kernel.Occurrence as Occurrence
import FormElm.Kernel.Recursor exposing (Call, Compute, ComputeMinor)
import FormElm.Kernel.Spine as Spine
import FormElm.Kernel.Term exposing (Quantity, Term)


compute :
    Evaluator
    -> (Int -> Call -> Result KernelError ( Value, Int ))
    -> Branch
    -> String
    -> List ( Quantity, String, Term )
    -> ComputeMinor
compute evaluate reduce =
    computeWith identity evaluate
        (\call -> Fields.advance (Hypothesis.apply evaluate reduce (Occurrence.occurs 0) call))


computeWith :
    (Result KernelError ( Value, Int ) -> answer)
    -> Evaluator
    -> (Call -> Fields.Step answer)
    -> Branch
    -> String
    -> List ( Quantity, String, Term )
    -> Compute answer
computeWith finish evaluate step branch family arguments fuel call name args =
    Minor.computeWith finish
        (Spine.applyMany (Application.apply evaluate))
        (\fields ->
            Fields.applyWith finish
                (Direct.classify family branch.parameters)
                (step call)
                family
                arguments
                fields
                (List.reverse call.params)
        )
        branch
        fuel
        call
        name
        args

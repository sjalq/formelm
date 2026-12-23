module FormElm.Kernel.Constructor exposing (Metadata, compute, computeWith, reduce)

{-| A constructor lookup supplies both declarations needed by its
recursor. A neutral major suspends before any lookup is attempted.
-}

import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.EvaluationList exposing (Evaluator)
import FormElm.Kernel.Minor exposing (Branch)
import FormElm.Kernel.Recursor as Recursor exposing (Call, Compute, ComputeMinor)
import FormElm.Kernel.Selected as Selected
import FormElm.Kernel.Term exposing (Quantity, Term)


type alias Metadata =
    { branch : Branch
    , family : String
    , arguments : List ( Quantity, String, Term )
    }


reduce :
    (String -> String -> Maybe Metadata)
    -> Evaluator
    -> (Int -> Call -> Result KernelError ( Value, Int ))
    -> Int
    -> Call
    -> Result KernelError ( Value, Int )
reduce resolve evaluate recurse =
    Recursor.reduce (compute resolve evaluate recurse)


compute :
    (String -> String -> Maybe Metadata)
    -> Evaluator
    -> (Int -> Call -> Result KernelError ( Value, Int ))
    -> ComputeMinor
compute resolve evaluate recurse =
    computeWith identity (Selected.compute evaluate recurse) resolve


computeWith :
    (Result KernelError ( Value, Int ) -> answer)
    -> (Branch -> String -> List ( Quantity, String, Term ) -> Compute answer)
    -> (String -> String -> Maybe Metadata)
    -> Compute answer
computeWith finish select resolve fuel call name args =
    case resolve call.indName name of
        Nothing ->
            finish (Err (UnknownGlobal name))

        Just metadata ->
            select metadata.branch metadata.family metadata.arguments
                fuel
                call
                name
                args

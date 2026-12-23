module FormElm.Kernel.EvaluationList exposing (Evaluator, collect, evaluate)

{-| Evaluate the parameters, minors or indices of a recursor in source
order. Each term receives the fuel left by its predecessor. Only the
empty case reverses the accumulator, so errors return immediately.
-}

import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Error exposing (KernelError)
import FormElm.Kernel.Term exposing (Term)


type alias Evaluator =
    Int -> List Value -> Term -> Result KernelError ( Value, Int )


evaluate : Evaluator -> Int -> List Value -> List Term -> Result KernelError ( List Value, Int )
evaluate step fuel env terms =
    collect step env terms fuel []


collect : Evaluator -> List Value -> List Term -> Int -> List Value -> Result KernelError ( List Value, Int )
collect step env terms fuel reversed =
    case terms of
        [] ->
            Ok ( List.reverse reversed, fuel )

        term :: rest ->
            case step fuel env term of
                Err error ->
                    Err error

                Ok ( value, left ) ->
                    collect step env rest left (value :: reversed)

module FormElm.Kernel.Hypothesis exposing (Request, advance, apply, applyWith, use, useWith)

{-| A plain case analysis can discard the recursive result. Remove the
unused binder and evaluate in the closure's original environment.
All other cases recurse on the field at its evaluated indices.
-}

import FormElm.Kernel.Application as Application
import FormElm.Kernel.Context exposing (Closure(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.EvaluationList as EvaluationList exposing (Evaluator)
import FormElm.Kernel.Recursor exposing (Call)
import FormElm.Kernel.Term exposing (Term, shiftAbove)


type alias Request answer =
    Int -> Call -> (Value -> Int -> answer) -> answer


advance :
    (Int -> Call -> Result KernelError ( Value, Int ))
    -> Request (Result KernelError ( Value, Int ))
advance reduce fuel call resume =
    case reduce fuel call of
        Err reason ->
            Err reason

        Ok ( value, left ) ->
            resume value left


apply :
    Evaluator
    -> (Int -> Call -> Result KernelError ( Value, Int ))
    -> (Term -> Bool)
    -> Call
    -> List Value
    -> Value
    -> List Term
    -> ( Value, Int )
    -> Result KernelError ( Value, Int )
apply evaluate reduce =
    applyWith identity (advance reduce) evaluate


applyWith :
    (Result KernelError ( Value, Int ) -> answer)
    -> Request answer
    -> Evaluator
    -> (Term -> Bool)
    -> Call
    -> List Value
    -> Value
    -> List Term
    -> ( Value, Int )
    -> answer
applyWith finish request evaluate occurs call scope field indices ( fn, fuel ) =
    case fn of
        VLam _ _ _ (Closure outer body) ->
            if occurs body then
                useWith finish request evaluate call scope field indices fn fuel

            else if fuel <= 0 then
                finish (Err OutOfFuel)

            else
                finish (evaluate (fuel - 1) outer (shiftAbove 1 -1 body))

        _ ->
            useWith finish request evaluate call scope field indices fn fuel


use :
    Evaluator
    -> (Int -> Call -> Result KernelError ( Value, Int ))
    -> Call
    -> List Value
    -> Value
    -> List Term
    -> Value
    -> Int
    -> Result KernelError ( Value, Int )
use evaluate reduce =
    useWith identity (advance reduce) evaluate


useWith :
    (Result KernelError ( Value, Int ) -> answer)
    -> Request answer
    -> Evaluator
    -> Call
    -> List Value
    -> Value
    -> List Term
    -> Value
    -> Int
    -> answer
useWith finish request evaluate call scope field indices fn fuel =
    case EvaluationList.evaluate evaluate fuel scope indices of
        Err reason ->
            finish (Err reason)

        Ok ( values, left ) ->
            request left { call | indices = values, major = field }
                (\hypothesis remaining -> finish (Application.apply evaluate remaining fn hypothesis))

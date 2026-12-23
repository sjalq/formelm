module FormElm.Kernel.Spine exposing (Apply, applyMany)

{-| Apply arguments from left to right. Each step receives the fuel left
by the preceding step. An empty argument list performs no application.
-}

import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Error exposing (KernelError)


type alias Apply =
    Int -> Value -> Value -> Result KernelError ( Value, Int )


applyMany : Apply -> Int -> Value -> List Value -> Result KernelError ( Value, Int )
applyMany step fuel fn args =
    case args of
        [] ->
            Ok ( fn, fuel )

        arg :: rest ->
            case step fuel fn arg of
                Err error ->
                    Err error

                Ok ( next, left ) ->
                    applyMany step left next rest

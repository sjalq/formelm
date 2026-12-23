module FormElm.Kernel.Unfold exposing (Expose, ready)

{-| A recursive definition may unfold only when every selected argument
exposes a constructor. Stop at the first missing argument, blocked head
or error. Each inspected argument receives its predecessor's remaining
fuel. Positions may repeat.
-}

import FormElm.Kernel.Context exposing (Value(..))
import FormElm.Kernel.Error exposing (KernelError)
import FormElm.Kernel.Term exposing (listGet)


type alias Expose =
    Int -> Value -> Result KernelError ( Value, Int )


ready : Expose -> List Value -> List Int -> Int -> Result KernelError ( Bool, Int )
ready expose args positions fuel =
    case positions of
        [] ->
            Ok ( True, fuel )

        index :: rest ->
            case listGet index args of
                Nothing ->
                    Ok ( False, fuel )

                Just arg ->
                    case expose fuel arg of
                        Err reason ->
                            Err reason

                        Ok ( value, remaining ) ->
                            case value of
                                VCtor _ _ ->
                                    ready expose args rest remaining

                                _ ->
                                    Ok ( False, remaining )

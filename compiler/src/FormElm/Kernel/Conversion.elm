module FormElm.Kernel.Conversion exposing (CompareNeutral, CompareValue, compare, fast, slow)

{-| Compare without proof irrelevance. Two neutrals can agree before
either head is exposed. Retry a type or quantity mismatch with the
same budget. Other failures must reach the caller unchanged.
-}

import FormElm.Kernel.Context exposing (Neutral, Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.RecursorHead exposing (mismatch)
import FormElm.Kernel.Unfold exposing (Expose)


type alias CompareNeutral =
    Int -> Neutral -> Neutral -> Result KernelError ()


type alias CompareValue =
    Int -> Value -> Value -> Result KernelError ()


compare : CompareNeutral -> Expose -> CompareValue -> Int -> Value -> Value -> Result KernelError ()
compare neutral expose heads fuel left right =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case ( left, right ) of
            ( VNeutral x, VNeutral y ) ->
                fast neutral expose heads (fuel - 1) x y

            _ ->
                slow expose heads (fuel - 1) left right


fast : CompareNeutral -> Expose -> CompareValue -> Int -> Neutral -> Neutral -> Result KernelError ()
fast neutral expose heads available x y =
    case neutral available x y of
        Ok () ->
            Ok ()

        Err reason ->
            if mismatch reason then
                slow expose heads available (VNeutral x) (VNeutral y)

            else
                Err reason


slow : Expose -> CompareValue -> Int -> Value -> Value -> Result KernelError ()
slow expose heads available left right =
    expose available left
        |> Result.andThen
            (\( first, remaining ) ->
                expose remaining right
                    |> Result.andThen (\( second, final ) -> heads final first second)
            )

module FormElm.Kernel.ConversionSpine exposing (Compare, Convert, Infer, Open, advance, compareOne, list, spine, walk)

{-| A plain list compares corresponding values. A typed spine first
infers its head, then instantiates each codomain with the left argument.
Both the comparison and the opening use the budget returned by exposure.
-}

import FormElm.Kernel.Context exposing (Closure, Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Unfold exposing (Expose)


type alias Compare =
    Int -> Value -> Value -> Result KernelError ()


type alias Infer =
    Int -> String -> Result KernelError ( Value, Int )


type alias Convert =
    Int -> Value -> Value -> Value -> Result KernelError ()


type alias Open =
    Int -> Closure -> Value -> Result KernelError ( Value, Int )


list : Compare -> Int -> List Value -> List Value -> Result KernelError ()
list compare fuel xs ys =
    walk (compareOne compare) xs ys fuel


compareOne : Compare -> Int -> Value -> Value -> Result KernelError Int
compareOne compare fuel x y =
    case compare fuel x y of
        Err reason ->
            Err reason

        Ok () ->
            -- Successful kernel comparisons already require positive fuel.
            if fuel <= 0 then
                Err OutOfFuel

            else
                Ok (fuel - 1)


spine : Infer -> Expose -> Convert -> Open -> Int -> String -> List Value -> List Value -> Result KernelError ()
spine infer expose convert open fuel global xs ys =
    infer fuel global |> Result.andThen (walk (advance expose convert open global) xs ys)


advance : Expose -> Convert -> Open -> String -> ( Value, Int ) -> Value -> Value -> Result KernelError ( Value, Int )
advance expose convert open global ( ty, fuel ) x y =
    expose fuel ty
        |> Result.andThen
            (\( fn, remaining ) ->
                case fn of
                    VPi _ _ domain codomain ->
                        convert remaining domain x y
                            |> Result.andThen (\() -> open remaining codomain x)

                    _ ->
                        Err (ExpectedPi ("too many arguments to " ++ global))
            )


walk : (state -> Value -> Value -> Result KernelError state) -> List Value -> List Value -> state -> Result KernelError ()
walk step xs ys current =
    case xs of
        [] ->
            case ys of
                [] ->
                    Ok ()

                _ ->
                    Err (TypeMismatch "argument list length mismatch")

        x :: xr ->
            case ys of
                [] ->
                    Err (TypeMismatch "argument list length mismatch")

                y :: yr ->
                    case step current x y of
                        Err reason ->
                            Err reason

                        Ok next ->
                            walk step xr yr next

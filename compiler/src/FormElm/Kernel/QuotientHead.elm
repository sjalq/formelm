module FormElm.Kernel.QuotientHead exposing (Apply, Inspect, head)

{-| Revisit a suspended quotient lift. If the scrutinee now exposes a
constructor, apply the function to its representative and resume under
the pending arguments. A neutral scrutinee only updates the suspension.
-}

import FormElm.Kernel.Context exposing (Neutral(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.QuotientEvaluation exposing (LiftFields)
import FormElm.Kernel.Unfold exposing (Expose)


type alias Inspect =
    Int -> Neutral -> Result KernelError ( Value, Int )


type alias Apply =
    Int -> Value -> Value -> Result KernelError ( Value, Int )


head : Inspect -> Apply -> Expose -> Int -> LiftFields -> Result KernelError ( Value, Int )
head inspect apply resume fuel lift =
    if fuel <= 0 then
        Err OutOfFuel

    else
        inspect (fuel - 1) lift.q
            |> Result.andThen
                (\( target, remaining ) ->
                    case target of
                        VQuotMk _ _ representative ->
                            apply remaining lift.f representative
                                |> Result.andThen (\( result, left ) -> resume left result)

                        VNeutral neutral ->
                            Ok ( VNeutral (NQuotLift { lift | q = neutral }), remaining )

                        _ ->
                            Err (TypeMismatch "Quot.lift target is not a Quot value")
                )

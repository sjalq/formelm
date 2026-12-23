module FormElm.Kernel.Readback exposing (Expose, QuoteMode(..), quote, stuck)

{-| Preserving globals bounds each path separately. Unfolding can
duplicate the branches of an open definition, so it charges every
child to a single budget for the entire result.
-}

import FormElm.Kernel.Context exposing (Neutral, Value)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Quotation exposing (Quote)


type QuoteMode
    = PreserveGlobals
    | UnfoldDefinitions


type alias Expose =
    Int -> Value -> Result KernelError ( Value, Int )


quote : QuoteMode -> Expose -> Quote Value -> Quote Value
quote mode expose head fuel value =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case mode of
            PreserveGlobals ->
                head (fuel - 1) value
                    |> Result.map (\( term, _ ) -> ( term, fuel ))

            UnfoldDefinitions ->
                case expose fuel value of
                    Err reason ->
                        Err reason

                    Ok ( result, remaining ) ->
                        if remaining <= 0 then
                            Err OutOfFuel

                        else
                            head (remaining - 1) result


stuck : QuoteMode -> Quote Neutral -> Quote Neutral
stuck mode neutral fuel neu =
    case mode of
        PreserveGlobals ->
            neutral fuel neu
                |> Result.map (\( term, _ ) -> ( term, fuel ))

        UnfoldDefinitions ->
            neutral fuel neu

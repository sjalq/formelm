module FormElm.Kernel.NeutralQuotation exposing (quote, withArgument)

{-| Pay once for the neutral itself. Each child starts with the
remaining budget from the previous one. The caller decides whether
a stuck head consumes fuel or returns its original budget.
-}

import FormElm.Kernel.Context exposing (Neutral(..), Value)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Quotation as Quotation exposing (Quote)
import FormElm.Kernel.Term exposing (Term(..))
import FormElm.Kernel.Variable as Variable


quote : Quote Value -> Quote Neutral -> Int -> Quote Neutral
quote read stuck depth fuel neu =
    if fuel <= 0 then
        Err OutOfFuel

    else
        let
            left =
                fuel - 1
        in
        case neu of
            NVar level ->
                Variable.quote fuel depth level
                    |> Result.map (\term -> ( term, left ))

            NGlobal name ->
                Ok ( Global name, left )

            NApp fn arg ->
                Ok ( App, left )
                    |> withArgument stuck fn
                    |> withArgument read arg

            NRec r ->
                Quotation.quoteRec read stuck left r

            NQuotLift ql ->
                Ok ( QuotLift, left )
                    |> withArgument read ql.a
                    |> withArgument read ql.r
                    |> withArgument read ql.b
                    |> withArgument read ql.f
                    |> withArgument read ql.h
                    |> withArgument stuck ql.q

            NQuotSound qs ->
                Ok ( QuotSound, left )
                    |> withArgument read qs.a
                    |> withArgument read qs.r
                    |> withArgument read qs.x
                    |> withArgument read qs.y
                    |> withArgument read qs.rxy


withArgument :
    Quote value
    -> value
    -> Result KernelError ( Term -> a, Int )
    -> Result KernelError ( a, Int )
withArgument read value prior =
    prior
        |> Result.andThen
            (\( build, available ) ->
                read available value
                    |> Result.map (\( term, left ) -> ( build term, left ))
            )

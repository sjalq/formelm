module FormElm.Kernel.Reader exposing (Job(..), Run, neutral, run, step, stop, value)

{-| Read back values and neutral heads in the same bounded traversal.
A binder opens its body at the current depth, then reads it in the
extended context. Each recursive call uses the next layer.
-}

import FormElm.Kernel.Context exposing (Ctx, Neutral, Value, extendCtx)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Iteration as Iteration
import FormElm.Kernel.NeutralQuotation as NeutralQuotation
import FormElm.Kernel.Quotation exposing (Quote)
import FormElm.Kernel.Readback as Readback exposing (Expose, QuoteMode)
import FormElm.Kernel.Term exposing (Term)
import FormElm.Kernel.ValueQuotation as ValueQuotation exposing (Open)


type Job
    = ReadValue Value
    | ReadNeutral Neutral


type alias Run =
    QuoteMode -> (Ctx -> Expose) -> Open -> Ctx -> Int -> Job -> Result KernelError ( Term, Int )


value : Run -> QuoteMode -> (Ctx -> Expose) -> Open -> Ctx -> Quote Value
value read mode expose open ctx fuel v =
    read mode expose open ctx fuel (ReadValue v)


neutral : Run -> QuoteMode -> (Ctx -> Expose) -> Open -> Ctx -> Quote Neutral
neutral read mode expose open ctx fuel n =
    read mode expose open ctx fuel (ReadNeutral n)


step : Run -> Run
step next mode expose open ctx fuel job =
    let
        read =
            value next mode expose open

        head =
            neutral next mode expose open ctx
    in
    case job of
        ReadValue v ->
            Readback.quote mode
                (expose ctx)
                (ValueQuotation.quote (read ctx)
                    open
                    (\name q domain -> read (extendCtx name q domain Nothing ctx))
                    head
                    ctx.depth
                )
                fuel
                v

        ReadNeutral n ->
            NeutralQuotation.quote (read ctx) (Readback.stuck mode head) ctx.depth fuel n


stop : Run
stop _ _ _ _ _ _ =
    Err OutOfFuel


run : Run
run =
    Iteration.close step stop

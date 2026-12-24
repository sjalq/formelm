module FormElm.Kernel.ReadLoop exposing (neutral, quote, value)

import FormElm.Kernel.Context exposing (Ctx, Neutral, Value)
import FormElm.Kernel.Error exposing (KernelError)
import FormElm.Kernel.ReadWork exposing (issue)
import FormElm.Kernel.Readback exposing (Expose, QuoteMode)
import FormElm.Kernel.Reader exposing (Job(..))
import FormElm.Kernel.Term exposing (Term)
import FormElm.Kernel.ValueQuotation exposing (Open)
import FormElm.Kernel.WorkLoop exposing (execute)


request : Ctx -> Job -> ( Ctx, Job )
request ctx job =
    ( ctx, job )


value : QuoteMode -> (Ctx -> Expose) -> Open -> Ctx -> Int -> Value -> Result KernelError ( Term, Int )
value mode expose open ctx fuel v =
    execute (issue mode expose open) fuel (request ctx (ReadValue v))


neutral : QuoteMode -> (Ctx -> Expose) -> Open -> Ctx -> Int -> Neutral -> Result KernelError ( Term, Int )
neutral mode expose open ctx fuel n =
    execute (issue mode expose open) fuel (request ctx (ReadNeutral n))


quote : QuoteMode -> (Ctx -> Expose) -> Open -> Ctx -> Int -> Value -> Result KernelError Term
quote mode expose open ctx fuel v =
    case value mode expose open ctx fuel v of
        Err reason ->
            Err reason

        Ok ( term, _ ) ->
            Ok term

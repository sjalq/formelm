module FormElm.Kernel.Exposure exposing (Engine, Run, Services, expose, layer, neutral, run, step, stop)

{-| Weak head reduction keeps the pending arguments of the caller when
resuming a body. A guard, an argument or a major premise starts its own
spine. The application head handles the whole left spine in one layer.
-}

import FormElm.Kernel.AliasLoop as AliasLoop
import FormElm.Kernel.ApplicationHead as Application
import FormElm.Kernel.Context exposing (Closure, Neutral(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.EvaluationList exposing (Evaluator)
import FormElm.Kernel.GlobalHead as Global
import FormElm.Kernel.Iteration as Iteration
import FormElm.Kernel.QuotientHead as Quotient
import FormElm.Kernel.Recursor exposing (Call)
import FormElm.Kernel.RecursorHead as Recursor
import FormElm.Kernel.Term exposing (Term)
import FormElm.Kernel.Unfold exposing (Expose)


type alias Services =
    { definition : String -> Maybe ( Bool, Term )
    , guards : String -> Maybe (List Int)
    , equality : String -> Bool
    , evaluate : Evaluator
    , open : Int -> Closure -> Value -> Result KernelError ( Value, Int )
    , apply : Quotient.Apply
    , reduce : Recursor.Run Call
    , compare : Recursor.Convert
    }


type alias Run =
    List Value -> Expose


neutral : Run -> List Value -> Int -> Neutral -> Result KernelError ( Value, Int )
neutral next pending fuel neu =
    next pending fuel (VNeutral neu)


step : Services -> Run -> Run
step svc next pending fuel value =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case value of
            VNeutral neu ->
                case neu of
                    NGlobal name ->
                        Global.head (next []) svc.evaluate (next pending)
                            pending fuel name (svc.definition name) svc.guards

                    NApp fn arg ->
                        Application.spine (neutral next) (next []) svc.open next
                            pending fuel fn arg []

                    NRec r ->
                        Recursor.head (neutral next []) svc.reduce (next pending) svc.compare
                            (svc.equality r.indName) fuel r

                    NQuotLift lift ->
                        Quotient.head (neutral next []) svc.apply (next pending) fuel lift

                    NQuotSound _ ->
                        Ok ( value, fuel )

                    NVar _ ->
                        Ok ( value, fuel )

            _ ->
                Ok ( value, fuel )


type alias Engine =
    Services -> Run


layer : Engine -> Engine
layer next svc pending =
    AliasLoop.forward svc.definition svc.guards svc.evaluate (step svc (next svc) pending)


stop : Engine
stop _ _ _ _ =
    Err OutOfFuel


run : Engine
run =
    Iteration.close layer stop


expose : Services -> Expose
expose svc =
    run svc []

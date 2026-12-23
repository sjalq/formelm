module FormElm.Kernel.NeutralType exposing (Callbacks, infer)

{-| Infer a stuck term's type. Each application first infers the
function's type, then uses its remaining fuel to open the codomain.
-}

import FormElm.Kernel.Context exposing (Ctx, Neutral(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Variable as Variable


type alias Callbacks =
    { global : Int -> String -> Result KernelError ( Value, Int )
    , applyType : Value -> ( Value, Int ) -> Result KernelError ( Value, Int )
    , applyMany : Int -> Value -> List Value -> Result KernelError ( Value, Int )
    }


infer : Callbacks -> Ctx -> Int -> Neutral -> Result KernelError ( Value, Int )
infer callbacks ctx fuel neu =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case neu of
            NVar level ->
                Variable.inferNeutral fuel ctx level

            NGlobal name ->
                callbacks.global fuel name

            NApp fn arg ->
                infer callbacks ctx (fuel - 1) fn
                    |> Result.andThen (callbacks.applyType arg)

            NRec rec ->
                callbacks.applyMany (fuel - 1) rec.motive (rec.indices ++ [ VNeutral rec.major ])

            NQuotLift lift ->
                Ok ( lift.b, fuel )

            NQuotSound proof ->
                Ok
                    ( VInd "Eq"
                        [ VQuotType proof.a proof.r
                        , VQuotMk proof.a proof.r proof.x
                        , VQuotMk proof.a proof.r proof.y
                        ]
                    , fuel
                    )

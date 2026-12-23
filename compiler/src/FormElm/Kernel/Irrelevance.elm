module FormElm.Kernel.Irrelevance exposing (Callbacks, classify, convert, inspect, propSort)

{-| Only the expected type can justify ignoring both terms. A function
type is a proposition when its codomain is one in the extended context,
regardless of the quantity of its argument.
-}

import FormElm.Kernel.Context exposing (Closure, Neutral(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Level(..), Quantity)


type alias Callbacks =
    { depth : Int
    , expose : Int -> Value -> Result KernelError ( Value, Int )
    , isProp : String -> Bool
    , open : Int -> Closure -> Value -> Result KernelError ( Value, Int )
    , under : String -> Quantity -> Value -> Int -> Value -> Result KernelError Bool
    , inferNeutral : Int -> Neutral -> Result KernelError ( Value, Int )
    }


propSort : Value -> Bool
propSort sort =
    case sort of
        VSort level ->
            level == LProp

        _ ->
            False


classify : Callbacks -> Int -> Value -> Result KernelError Bool
classify callbacks fuel ty =
    if fuel <= 0 then
        Err OutOfFuel

    else
        callbacks.expose fuel ty
            |> Result.andThen (inspect callbacks)


inspect : Callbacks -> ( Value, Int ) -> Result KernelError Bool
inspect callbacks ( head, remaining ) =
    case head of
        VInd name _ ->
            Ok (callbacks.isProp name)

        VPi qty name dom cod ->
            callbacks.open remaining cod (VNeutral (NVar callbacks.depth))
                |> Result.andThen (\( body, left ) -> callbacks.under name qty dom left body)

        VNeutral neu ->
            callbacks.inferNeutral remaining neu
                |> Result.andThen (\( inferred, left ) -> callbacks.expose left inferred)
                |> Result.map (\( sort, _ ) -> propSort sort)

        _ ->
            Ok False


convert :
    (Int -> Value -> Result KernelError Bool)
    -> (Int -> Value -> Value -> Result KernelError ())
    -> Int
    -> Value
    -> Value
    -> Value
    -> Result KernelError ()
convert decide compare fuel expected left right =
    if fuel <= 0 then
        Err OutOfFuel

    else
        decide fuel expected
            |> Result.andThen
                (\proof ->
                    if proof then
                        Ok ()

                    else
                        compare fuel left right
                )

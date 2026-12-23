module FormElm.Kernel.BinderConversion exposing
    ( Callbacks
    , applyType
    , argument
    , atFunction
    , compareBodies
    , fromGlobal
    , function
    , lambda
    , pi
    , withPi
    )

{-| Compare both sides at the same fresh level. Eta also checks the
other function's quantity and domain, even for an unapplied constructor.

`pi` charges for the product. The caller has already charged for a
lambda. Both open the left closure at the current depth and compare
the results under the left binder.

-}

import FormElm.Kernel.Context exposing (Closure, Neutral(..), Value(..))
import FormElm.Kernel.ConversionSpine exposing (Compare, Infer, Open)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Quantity)
import FormElm.Kernel.Unfold exposing (Expose)


type alias Callbacks =
    { compare : Compare
    , under : String -> Quantity -> Value -> Compare
    , open : Open
    , apply : Int -> Value -> Value -> Result KernelError ( Value, Int )
    , inferNeutral : Int -> Neutral -> Result KernelError ( Value, Int )
    , expose : Expose
    , inferGlobal : Infer
    , depth : Int
    }


pi : Callbacks -> Int -> Quantity -> String -> Value -> Closure -> Quantity -> Value -> Closure -> Result KernelError ()
pi callbacks fuel quantity name domain codomain otherQty otherDomain otherCodomain =
    if fuel <= 0 then
        Err OutOfFuel

    else if quantity /= otherQty then
        Err (QuantityMismatch ("Pi binder quantity mismatch on '" ++ name ++ "'"))

    else
        compareBodies callbacks
            (fuel - 1)
            quantity
            name
            domain
            codomain
            otherDomain
            (\remaining fresh -> callbacks.open remaining otherCodomain fresh)


lambda : Callbacks -> Int -> Quantity -> String -> Value -> Closure -> Value -> Result KernelError ()
lambda callbacks fuel quantity name domain body other =
    function callbacks fuel other
        |> Result.andThen
            (\( otherQty, otherDomain, available ) ->
                if otherQty /= quantity then
                    Err (QuantityMismatch ("Lambda binder quantity mismatch on '" ++ name ++ "'"))

                else
                    compareBodies callbacks
                        available
                        quantity
                        name
                        domain
                        body
                        otherDomain
                        (\remaining fresh -> callbacks.apply remaining other fresh)
            )


compareBodies : Callbacks -> Int -> Quantity -> String -> Value -> Closure -> Value -> Expose -> Result KernelError ()
compareBodies callbacks fuel quantity name domain body otherDomain right =
    let
        fresh =
            VNeutral (NVar callbacks.depth)
    in
    callbacks.compare fuel domain otherDomain
        |> Result.andThen (\() -> callbacks.open fuel body fresh)
        |> Result.andThen
            (\( first, remaining ) ->
                right remaining fresh
                    |> Result.andThen (\( second, left ) -> callbacks.under name quantity domain left first second)
            )


function : Callbacks -> Int -> Value -> Result KernelError ( Quantity, Value, Int )
function callbacks fuel other =
    case other of
        VLam q _ ty _ ->
            Ok ( q, ty, fuel )

        VNeutral neutral ->
            callbacks.inferNeutral fuel neutral |> Result.andThen (atFunction callbacks.expose)

        VInd global args ->
            fromGlobal callbacks fuel global args

        VCtor global args ->
            fromGlobal callbacks fuel global args

        _ ->
            Err (TypeMismatch "eta requires a function")


fromGlobal : Callbacks -> Int -> String -> List Value -> Result KernelError ( Quantity, Value, Int )
fromGlobal callbacks fuel global args =
    callbacks.inferGlobal fuel global
        |> Result.andThen (applyType callbacks.expose callbacks.open args)
        |> Result.andThen (atFunction callbacks.expose)


atFunction : Expose -> ( Value, Int ) -> Result KernelError ( Quantity, Value, Int )
atFunction expose current =
    withPi expose
        (TypeMismatch "eta requires a function")
        current
        (\q domain _ remaining -> Ok ( q, domain, remaining ))


applyType : Expose -> Open -> List Value -> ( Value, Int ) -> Result KernelError ( Value, Int )
applyType expose open args current =
    case args of
        [] ->
            Ok current

        x :: rest ->
            case argument expose open current x of
                Err reason ->
                    Err reason

                Ok next ->
                    applyType expose open rest next


argument : Expose -> Open -> ( Value, Int ) -> Value -> Result KernelError ( Value, Int )
argument expose open current x =
    withPi expose
        (ExpectedPi "application on non-Pi")
        current
        (\_ _ codomain remaining -> open remaining codomain x)


withPi : Expose -> KernelError -> ( Value, Int ) -> (Quantity -> Value -> Closure -> Int -> Result KernelError a) -> Result KernelError a
withPi expose error ( ty, fuel ) next =
    expose fuel ty
        |> Result.andThen
            (\( fn, remaining ) ->
                case fn of
                    VPi q _ domain codomain ->
                        next q domain codomain remaining

                    _ ->
                        Err error
            )

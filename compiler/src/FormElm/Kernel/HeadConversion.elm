module FormElm.Kernel.HeadConversion exposing
    ( Callbacks
    , convert
    , named
    , quotient
    , route
    , sorts
    )

{-| Compare heads already in weak head normal form. Products charge for
their own binder. Every other child receives the budget after one step.
-}

import FormElm.Kernel.BinderConversion as Binder
import FormElm.Kernel.Context exposing (Neutral, Value(..))
import FormElm.Kernel.ConversionSpine exposing (Compare, Convert)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Level)


type alias Callbacks =
    { binder : Binder.Callbacks
    , typed : Convert
    , spine : Int -> String -> List Value -> List Value -> Result KernelError ()
    , neutral : Int -> Neutral -> Neutral -> Result KernelError ()
    , describe : Level -> String
    }


convert : Callbacks -> Int -> Value -> Value -> Result KernelError ()
convert callbacks fuel left right =
    if fuel <= 0 then
        Err OutOfFuel

    else
        route callbacks fuel (fuel - 1) left right


route : Callbacks -> Int -> Int -> Value -> Value -> Result KernelError ()
route callbacks fuel paid left right =
    case ( left, right ) of
        ( VSort x, VSort y ) ->
            sorts callbacks.describe x y

        ( VPi q name domain codomain, VPi otherQ _ target otherCodomain ) ->
            Binder.pi callbacks.binder fuel q name domain codomain otherQ target otherCodomain

        ( VLam q name domain body, other ) ->
            Binder.lambda callbacks.binder paid q name domain body other

        ( other, VLam q name domain body ) ->
            Binder.lambda callbacks.binder paid q name domain body other

        ( VInd name xs, VInd other ys ) ->
            named callbacks "inductive" paid name xs other ys

        ( VCtor name xs, VCtor other ys ) ->
            named callbacks "constructor" paid name xs other ys

        ( VQuotType a r, VQuotType b s ) ->
            quotient callbacks.binder.compare paid a r b s

        ( VQuotMk a r x, VQuotMk b s y ) ->
            quotient callbacks.binder.compare paid a r b s
                |> Result.andThen (\() -> callbacks.typed paid a x y)

        ( VNeutral x, VNeutral y ) ->
            callbacks.neutral paid x y

        _ ->
            mismatch


mismatch : Result KernelError ()
mismatch =
    Err (TypeMismatch "values are not definitionally equal")


sorts : (Level -> String) -> Level -> Level -> Result KernelError ()
sorts describe x y =
    if x == y then
        Ok ()

    else
        Err (TypeMismatch ("universe mismatch: " ++ describe x ++ " vs " ++ describe y))


named : Callbacks -> String -> Int -> String -> List Value -> String -> List Value -> Result KernelError ()
named callbacks kind paid name xs other ys =
    if name == other && List.length xs == List.length ys then
        callbacks.spine paid name xs ys

    else
        Err (TypeMismatch (kind ++ " mismatch: " ++ name ++ " vs " ++ other))


quotient : Compare -> Int -> Value -> Value -> Value -> Value -> Result KernelError ()
quotient compare paid a r b s =
    compare paid a b |> Result.andThen (\() -> compare paid r s)

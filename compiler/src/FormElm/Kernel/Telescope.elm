module FormElm.Kernel.Telescope exposing (argument, argumentMode, check)

{-| A dependent binder sees the parameters already supplied. Each
argument is checked and evaluated in the caller's original context.
-}

import FormElm.CoreRules exposing (CheckMode(..))
import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Quantity(..), Term)


argumentMode : Quantity -> CheckMode -> CheckMode
argumentMode q mode =
    case q of
        QZero ->
            ErasedMode

        QOne ->
            mode

        QMany ->
            mode


argument :
    (List Value -> Term -> Result KernelError Value)
    -> (CheckMode -> Term -> Value -> Result KernelError usage)
    -> List Value
    -> CheckMode
    -> List Value
    -> Quantity
    -> Term
    -> Term
    -> Result KernelError Value
argument evaluate validate values mode prefix q domain term =
    evaluate prefix domain
        |> Result.andThen (\expected -> validate (argumentMode q mode) term expected)
        |> Result.andThen (\_ -> evaluate values term)


check :
    (List Value -> Term -> Result KernelError Value)
    -> (CheckMode -> Term -> Value -> Result KernelError usage)
    -> List Value
    -> CheckMode
    -> List ( Quantity, String, Term )
    -> List Term
    -> List Value
    -> Result KernelError (List Value)
check evaluate validate values mode binders terms prefix =
    case binders of
        [] ->
            case terms of
                [] ->
                    Ok prefix

                _ :: _ ->
                    Err (InvalidRecursorArity "telescope length mismatch")

        ( q, _, domain ) :: more ->
            case terms of
                [] ->
                    Err (InvalidRecursorArity "telescope length mismatch")

                term :: rest ->
                    case argument evaluate validate values mode prefix q domain term of
                        Err error ->
                            Err error

                        Ok value ->
                            check evaluate validate values mode more rest (value :: prefix)

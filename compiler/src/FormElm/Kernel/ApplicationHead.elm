module FormElm.Kernel.ApplicationHead exposing (apply, finish, needsArgument, spine, unwind, use)

{-| Push the argument onto the head's pending spine. A lambda can
share the constructor of an argument it is about to scrutinize.
The argument reduces on its own spine, then the body resumes on
the caller's original spine.
-}

import FormElm.Kernel.Context exposing (Closure(..), Neutral(..), Value(..))
import FormElm.Kernel.Demand as Demand
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Quantity(..), addIndex)


{-| The enclosing neutral evaluator has already checked for positive
fuel. Use a total decrement here so this helper can also stand alone.
-}
apply :
    (List Value -> Int -> Neutral -> Result KernelError ( Value, Int ))
    -> (Int -> Value -> Result KernelError ( Value, Int ))
    -> (Int -> Closure -> Value -> Result KernelError ( Value, Int ))
    -> (Int -> Value -> Result KernelError ( Value, Int ))
    -> List Value
    -> Int
    -> Neutral
    -> Value
    -> Result KernelError ( Value, Int )
apply head force enter resume pending fuel fn arg =
    head (arg :: pending) (addIndex fuel -1) fn
        |> Result.andThen (finish force enter resume pending arg)


finish :
    (Int -> Value -> Result KernelError ( Value, Int ))
    -> (Int -> Closure -> Value -> Result KernelError ( Value, Int ))
    -> (Int -> Value -> Result KernelError ( Value, Int ))
    -> List Value
    -> Value
    -> ( Value, Int )
    -> Result KernelError ( Value, Int )
finish force enter resume pending arg ( fn, fuel ) =
    case fn of
        VLam q _ domain closure ->
            if needsArgument pending q domain closure arg then
                force fuel arg |> Result.andThen (use enter resume closure)

            else
                use enter resume closure ( arg, fuel )

        VInd name args ->
            Ok ( VInd name (args ++ [ arg ]), fuel )

        VCtor name args ->
            Ok ( VCtor name (args ++ [ arg ]), fuel )

        VNeutral neu ->
            Ok ( VNeutral (NApp neu arg), fuel )

        _ ->
            Err (ExpectedPi "cannot apply non-function in WHNF")


needsArgument : List Value -> Quantity -> Value -> Closure -> Value -> Bool
needsArgument pending q domain (Closure _ body) arg =
    case ( q, domain, arg ) of
        ( QMany, VInd _ _, VNeutral _ ) ->
            Demand.matchesArgument pending [] body

        _ ->
            False


use :
    (Int -> Closure -> Value -> Result KernelError ( Value, Int ))
    -> (Int -> Value -> Result KernelError ( Value, Int ))
    -> Closure
    -> ( Value, Int )
    -> Result KernelError ( Value, Int )
use enter resume closure ( arg, fuel ) =
    enter fuel closure arg
        |> Result.andThen (\( body, left ) -> resume left body)


{-| Descend the left spine before resuming pending applications. Each
frame saves the caller's pending arguments so forcing a scrutinee cannot
accidentally consume them.
-}
spine :
    (List Value -> Int -> Neutral -> Result KernelError ( Value, Int ))
    -> (Int -> Value -> Result KernelError ( Value, Int ))
    -> (Int -> Closure -> Value -> Result KernelError ( Value, Int ))
    -> (List Value -> Int -> Value -> Result KernelError ( Value, Int ))
    -> List Value
    -> Int
    -> Neutral
    -> Value
    -> List ( Value, List Value )
    -> Result KernelError ( Value, Int )
spine head force enter resume pending fuel fn arg frames =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case fn of
            NApp inner earlier ->
                spine head force enter resume (arg :: pending) (fuel - 1) inner earlier (( arg, pending ) :: frames)

            _ ->
                unwind force enter resume frames
                    (apply head force enter (resume pending) pending fuel fn arg)


unwind :
    (Int -> Value -> Result KernelError ( Value, Int ))
    -> (Int -> Closure -> Value -> Result KernelError ( Value, Int ))
    -> (List Value -> Int -> Value -> Result KernelError ( Value, Int ))
    -> List ( Value, List Value )
    -> Result KernelError ( Value, Int )
    -> Result KernelError ( Value, Int )
unwind force enter resume frames result =
    case frames of
        [] ->
            result

        ( arg, pending ) :: more ->
            case result of
                Err _ ->
                    result

                Ok pair ->
                    unwind force enter resume more (finish force enter (resume pending) pending arg pair)

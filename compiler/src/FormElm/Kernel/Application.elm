module FormElm.Kernel.Application exposing (apply, openClosure)

{-| Application uses the captured environment of a lambda. Its argument
occupies index zero. Constructors and neutrals retain their arguments in
application order without evaluating a body.
-}

import FormElm.Kernel.Context exposing (Closure(..), Neutral(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.EvaluationList exposing (Evaluator)


apply : Evaluator -> Int -> Value -> Value -> Result KernelError ( Value, Int )
apply evaluate fuel fn arg =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case fn of
            VLam _ _ _ closure ->
                openClosure evaluate fuel closure arg

            VInd name args ->
                Ok ( VInd name (args ++ [ arg ]), fuel )

            VCtor name args ->
                Ok ( VCtor name (args ++ [ arg ]), fuel )

            VNeutral neu ->
                Ok ( VNeutral (NApp neu arg), fuel )

            _ ->
                Err (ExpectedPi "cannot apply non-function value")


openClosure : Evaluator -> Int -> Closure -> Value -> Result KernelError ( Value, Int )
openClosure evaluate fuel closure arg =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case closure of
            Closure captured body ->
                evaluate (fuel - 1) (arg :: captured) body

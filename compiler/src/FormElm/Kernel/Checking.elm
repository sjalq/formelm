module FormElm.Kernel.Checking exposing (Services, check, compareInferred, decrease, effective, prepare, sort)

{-| Check a term against an expected value. Each lambda uses the
expected domain in the extended context after checking its annotation.
Only the prefix supplied by a recursor counts as already applied.
-}

import FormElm.CoreRules exposing (CheckMode(..))
import FormElm.Kernel.Context exposing (Closure, Ctx, Neutral(..), Value(..), extendCtx)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Level, Quantity, Term(..))


type alias Services usage =
    { fuel : Int
    , infer : Ctx -> CheckMode -> Term -> Result KernelError ( Value, usage )
    , expose : Ctx -> Value -> Result KernelError ( Value, Int )
    , evaluate : List Value -> Term -> Result KernelError Value
    , compare : Int -> Ctx -> Value -> Value -> Result KernelError ()
    , open : Int -> Closure -> Value -> Result KernelError ( Value, Int )
    , classify : Ctx -> Value -> Result KernelError Bool
    , leave : Int -> CheckMode -> Quantity -> String -> Int -> usage -> Result KernelError usage
    }


sort : Services usage -> Ctx -> Term -> Result KernelError Level
sort svc ctx term =
    case svc.infer ctx ErasedMode term of
        Err reason ->
            Err reason

        Ok ( ty, _ ) ->
            case svc.expose ctx ty of
                Err reason ->
                    Err reason

                Ok ( VSort level, _ ) ->
                    Ok level

                Ok _ ->
                    Err (ExpectedSort "type expression does not have a Sort type")


effective : CheckMode -> Bool -> CheckMode
effective mode prop =
    if prop then
        ErasedMode

    else
        mode


decrease : Int -> Int
decrease applied =
    if applied > 0 then
        applied - 1

    else
        0


compareInferred : Services usage -> Ctx -> CheckMode -> Term -> Value -> Result KernelError usage
compareInferred svc ctx mode term expected =
    case svc.infer ctx mode term of
        Err reason ->
            Err reason

        Ok ( actual, usage ) ->
            case svc.compare svc.fuel ctx actual expected of
                Err reason ->
                    Err reason

                Ok () ->
                    Ok usage


prepare : Services usage -> Ctx -> Quantity -> String -> Term -> Value -> Result KernelError ( Ctx, Value )
prepare svc ctx q name ty expected =
    case svc.expose ctx expected of
        Err reason ->
            Err reason

        Ok ( VPi expQ _ dom cod, left ) ->
            if q /= expQ then
                Err (QuantityMismatch ("lambda binder '" ++ name ++ "' quantity does not match Pi"))

            else
                case sort svc ctx ty of
                    Err reason ->
                        Err reason

                    Ok _ ->
                        case svc.evaluate ctx.envVals ty of
                            Err reason ->
                                Err reason

                            Ok annotation ->
                                case svc.compare left ctx annotation dom of
                                    Err reason ->
                                        Err reason

                                    Ok () ->
                                        case svc.open left cod (VNeutral (NVar ctx.depth)) of
                                            Err reason ->
                                                Err reason

                                            Ok ( bodyType, _ ) ->
                                                Ok ( extendCtx name q dom Nothing ctx, bodyType )

        Ok _ ->
            Err (ExpectedPi "checking lambda against non-Pi type")


check : Services usage -> Int -> Ctx -> CheckMode -> Term -> Value -> Result KernelError usage
check svc applied ctx mode term expected =
    case svc.classify ctx expected of
        Err reason ->
            Err reason

        Ok prop ->
            let
                checking =
                    effective mode prop
            in
            case term of
                Lam q name ty body ->
                    case prepare svc ctx q name ty expected of
                        Err reason ->
                            Err reason

                        Ok ( extended, bodyType ) ->
                            case check svc (decrease applied) extended checking body bodyType of
                                Err reason ->
                                    Err reason

                                Ok usage ->
                                    svc.leave applied checking q name ctx.depth usage

                _ ->
                    compareInferred svc ctx checking term expected

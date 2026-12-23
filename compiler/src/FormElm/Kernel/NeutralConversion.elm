module FormElm.Kernel.NeutralConversion exposing (Callbacks, convert)

{-| Compare neutral heads without unfolding. The checked family decides
whether to compare a recursor's major. Its motive level independently
decides whether the minor branches are proofs.
-}

import FormElm.Kernel.Context exposing (Neutral(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Level(..))


type alias Callbacks =
    { inferNeutral : Int -> Neutral -> Result KernelError ( Value, Int )
    , expose : Int -> Value -> Result KernelError ( Value, Int )
    , convert : Int -> Value -> Value -> Value -> Result KernelError ()
    , compare : Int -> Value -> Value -> Result KernelError ()
    , spine : Int -> String -> List Value -> List Value -> Result KernelError ()
    , list : Int -> List Value -> List Value -> Result KernelError ()
    , isProp : String -> Bool
    }


convert : Callbacks -> Int -> Neutral -> Neutral -> Result KernelError ()
convert callbacks fuel n1 n2 =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case n1 of
            NVar l1 ->
                case n2 of
                    NVar l2 ->
                        if l1 == l2 then
                            Ok ()

                        else
                            Err (TypeMismatch "neutral variable mismatch")

                    _ ->
                        Err (TypeMismatch "neutral mismatch")

            NGlobal g1 ->
                case n2 of
                    NGlobal g2 ->
                        if g1 == g2 then
                            Ok ()

                        else
                            Err (TypeMismatch ("global mismatch: " ++ g1 ++ " vs " ++ g2))

                    _ ->
                        Err (TypeMismatch "neutral mismatch")

            NApp f1 a1 ->
                case n2 of
                    NApp f2 a2 ->
                        convert callbacks (fuel - 1) f1 f2
                            |> Result.andThen
                                (\() ->
                                    callbacks.inferNeutral (fuel - 1) f1
                                        |> Result.andThen (\( fnTy, remaining ) -> callbacks.expose remaining fnTy)
                                        |> Result.andThen
                                            (\( fnTy, remaining ) ->
                                                case fnTy of
                                                    VPi _ _ dom _ ->
                                                        callbacks.convert remaining dom a1 a2

                                                    _ ->
                                                        Err (ExpectedPi "neutral application on non-Pi")
                                            )
                                )

                    _ ->
                        Err (TypeMismatch "neutral mismatch")

            NRec r1 ->
                case n2 of
                    NRec r2 ->
                        if r1.indName /= r2.indName || r1.motiveLevel /= r2.motiveLevel then
                            Err (TypeMismatch "recursor head mismatch")

                        else
                            let
                                checkMajor =
                                    if callbacks.isProp r1.indName then
                                        Ok ()

                                    else
                                        convert callbacks (fuel - 1) r1.major r2.major
                            in
                            checkMajor
                                |> Result.andThen
                                    (\() ->
                                        callbacks.spine (fuel - 1) r1.indName
                                            (r1.params ++ r1.indices)
                                            (r2.params ++ r2.indices)
                                    )
                                |> Result.andThen (\() -> callbacks.compare (fuel - 1) r1.motive r2.motive)
                                |> Result.andThen
                                    (\() ->
                                        if r1.motiveLevel == LProp then
                                            Ok ()

                                        else
                                            callbacks.list (fuel - 1) r1.minors r2.minors
                                    )

                    _ ->
                        Err (TypeMismatch "neutral mismatch")

            NQuotLift q1 ->
                case n2 of
                    NQuotLift q2 ->
                        -- Respectfulness is a proof. Compare the data and the target.
                        callbacks.compare (fuel - 1) q1.a q2.a
                            |> Result.andThen (\() -> callbacks.compare (fuel - 1) q1.r q2.r)
                            |> Result.andThen (\() -> callbacks.compare (fuel - 1) q1.b q2.b)
                            |> Result.andThen (\() -> callbacks.compare (fuel - 1) q1.f q2.f)
                            |> Result.andThen (\() -> convert callbacks (fuel - 1) q1.q q2.q)

                    _ ->
                        Err (TypeMismatch "neutral mismatch")

            NQuotSound s1 ->
                case n2 of
                    NQuotSound s2 ->
                        callbacks.compare (fuel - 1) s1.a s2.a
                            |> Result.andThen (\() -> callbacks.compare (fuel - 1) s1.r s2.r)
                            |> Result.andThen (\() -> callbacks.compare (fuel - 1) s1.x s2.x)
                            |> Result.andThen (\() -> callbacks.compare (fuel - 1) s1.y s2.y)

                    _ ->
                        Err (TypeMismatch "neutral mismatch")

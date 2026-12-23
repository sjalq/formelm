module FormElm.Kernel.GlobalHead exposing (head, unfold)

{-| Keep a global neutral until its definition is transparent and all
structural arguments expose constructors. The caller has checked the
entry fuel. Only a transparent definition needs a guard lookup.
-}

import FormElm.Kernel.Context exposing (Neutral(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.EvaluationList exposing (Evaluator)
import FormElm.Kernel.Term exposing (Term)
import FormElm.Kernel.Unfold as Unfold exposing (Expose)


head :
    Expose
    -> Evaluator
    -> Expose
    -> List Value
    -> Int
    -> String
    -> Maybe ( Bool, Term )
    -> (String -> Maybe (List Int))
    -> Result KernelError ( Value, Int )
head expose evaluate resume pending fuel name definition guards =
    let
        neutral remaining =
            Ok ( VNeutral (NGlobal name), remaining )
    in
    case definition of
        Nothing ->
            neutral fuel

        Just ( transparent, body ) ->
            if not transparent then
                neutral fuel

            else
                case guards name of
                    Nothing ->
                        unfold evaluate resume fuel body

                    Just positions ->
                        Unfold.ready expose pending positions fuel
                            |> Result.andThen
                                (\( allowed, remaining ) ->
                                    if allowed then
                                        unfold evaluate resume remaining body

                                    else
                                        neutral remaining
                                )


{-| Check the guard's remaining budget before subtracting one. This
preserves the evaluator's OutOfFuel result at nonpositive budgets.
-}
unfold : Evaluator -> Expose -> Int -> Term -> Result KernelError ( Value, Int )
unfold evaluate resume budget body =
    if budget <= 0 then
        Err OutOfFuel

    else
        evaluate (budget - 1) [] body
            |> Result.andThen (\( value, left ) -> resume left value)

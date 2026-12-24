module FormElm.Kernel.AliasLoop exposing (State(..), advance, finish, forward, step)

{-| Follow bare, unguarded aliases before ordinary weak-head dispatch.
Evaluate each global in the empty environment just as GlobalHead.unfold
does. A name may resolve to a constructor or an inductive, and the
evaluator determines the remaining fuel.
-}

import FormElm.Kernel.Context exposing (Neutral(..), Value(..))
import FormElm.Kernel.Driver exposing (drive)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.EvaluationList exposing (Evaluator)
import FormElm.Kernel.Term exposing (Term(..))
import FormElm.Kernel.Unfold exposing (Expose)


type State
    = Seeking (Result KernelError ( Value, Int ))
    | Done Int Value


step : (String -> Maybe ( Bool, Term )) -> (String -> Maybe (List Int)) -> Evaluator -> Int -> Value -> State
step definition guards evaluate fuel input =
    case input of
        VNeutral (NGlobal name) ->
            if fuel <= 0 then
                Done fuel input

            else
                case definition name of
                    Just ( True, Global target ) ->
                        case guards name of
                            Nothing ->
                                Seeking (evaluate (fuel - 1) [] (Global target))

                            Just _ ->
                                Done fuel input

                    _ ->
                        Done fuel input

        _ ->
            Done fuel input


advance : (String -> Maybe ( Bool, Term )) -> (String -> Maybe (List Int)) -> Evaluator -> State -> Maybe State
advance definition guards evaluate state =
    case state of
        Seeking (Ok ( value, left )) ->
            Just (step definition guards evaluate left value)

        _ ->
            Nothing


{-| Resume outside the driver so the suffix runs with a clear stack.
A pending evaluation at the physical transition limit fails closed.
-}
finish : Expose -> State -> Result KernelError ( Value, Int )
finish resume state =
    case state of
        Done fuel input ->
            resume fuel input

        Seeking (Err reason) ->
            Err reason

        Seeking (Ok _) ->
            Err OutOfFuel


forward : (String -> Maybe ( Bool, Term )) -> (String -> Maybe (List Int)) -> Evaluator -> Expose -> Expose
forward definition guards evaluate resume fuel input =
    case step definition guards evaluate fuel input of
        Done remaining value ->
            resume remaining value

        Seeking result ->
            finish resume (drive (advance definition guards evaluate) (Seeking result))

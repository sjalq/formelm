module FormElm.Kernel.QuotientEvaluation exposing
    ( Child
    , LiftFields
    , SoundFields
    , advance
    , construct
    , constructWith
    , lift
    , liftWith
    , quotient
    , quotientWith
    , resolve
    , sound
    , soundWith
    )

{-| The caller pays for the enclosing term. Each field receives the
fuel left by its predecessor. Only a lift of a constructed quotient
runs the function on the representative.
-}

import FormElm.Kernel.Application as Application
import FormElm.Kernel.Context exposing (Neutral(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.EvaluationList exposing (Evaluator)
import FormElm.Kernel.Term exposing (Term)


type alias LiftFields =
    { a : Value, r : Value, b : Value, f : Value, h : Value, q : Neutral }


type alias SoundFields =
    { a : Value, r : Value, x : Value, y : Value, rxy : Value }


{-| One instruction can ask for a child, pass control to a tail call,
or finish with a result. The kernel can suspend a request on its work
list. The direct interpretation consumes a supplied evaluator instead.
-}
type alias Child answer =
    List Value -> Int -> Term -> (Value -> Int -> answer) -> answer


advance : Evaluator -> List Value -> Int -> Term -> (Value -> Int -> Result KernelError ( Value, Int )) -> Result KernelError ( Value, Int )
advance step env fuel term next =
    case step fuel env term of
        Err reason ->
            Err reason

        Ok ( value, left ) ->
            next value left


quotient : Evaluator -> Int -> List Value -> Term -> Term -> Result KernelError ( Value, Int )
quotient step =
    quotientWith (advance step) (\result -> result)


quotientWith : Child answer -> (Result KernelError ( Value, Int ) -> answer) -> Int -> List Value -> Term -> Term -> answer
quotientWith child finish fuel env a r =
    child env fuel a <|
        \domain f1 ->
            child env f1 r <|
                \relation f2 ->
                    finish (Ok ( VQuotType domain relation, f2 ))


construct : Evaluator -> Int -> List Value -> Term -> Term -> Term -> Result KernelError ( Value, Int )
construct step =
    constructWith (advance step) (\result -> result)


constructWith : Child answer -> (Result KernelError ( Value, Int ) -> answer) -> Int -> List Value -> Term -> Term -> Term -> answer
constructWith child finish fuel env a r x =
    child env fuel a <|
        \domain f1 ->
            child env f1 r <|
                \relation f2 ->
                    child env f2 x <|
                        \representative f3 ->
                            finish (Ok ( VQuotMk domain relation representative, f3 ))


lift : Evaluator -> Int -> List Value -> Term -> Term -> Term -> Term -> Term -> Term -> Result KernelError ( Value, Int )
lift step =
    liftWith (advance step) (\result -> result) step


liftWith : Child answer -> (Result KernelError ( Value, Int ) -> answer) -> Evaluator -> Int -> List Value -> Term -> Term -> Term -> Term -> Term -> Term -> answer
liftWith child finish step fuel env a r b f h q =
    child env fuel a <|
        \domain f1 ->
            child env f1 r <|
                \relation f2 ->
                    child env f2 b <|
                        \target f3 ->
                            child env f3 f <|
                                \fn f4 ->
                                    child env f4 h <|
                                        \proof f5 ->
                                            child env f5 q <|
                                                \value f6 ->
                                                    finish (resolve step f6 domain relation target fn proof value)


resolve : Evaluator -> Int -> Value -> Value -> Value -> Value -> Value -> Value -> Result KernelError ( Value, Int )
resolve step fuel domain relation target fn proof value =
    case value of
        VQuotMk _ _ representative ->
            Application.apply step fuel fn representative

        VNeutral neutral ->
            Ok ( VNeutral (NQuotLift (LiftFields domain relation target fn proof neutral)), fuel )

        _ ->
            Err (TypeMismatch "Quot.lift target is not a Quot value")


sound : Evaluator -> Int -> List Value -> Term -> Term -> Term -> Term -> Term -> Result KernelError ( Value, Int )
sound step =
    soundWith (advance step) (\result -> result)


soundWith : Child answer -> (Result KernelError ( Value, Int ) -> answer) -> Int -> List Value -> Term -> Term -> Term -> Term -> Term -> answer
soundWith child finish fuel env a r x y rxy =
    child env fuel a <|
        \domain f1 ->
            child env f1 r <|
                \relation f2 ->
                    child env f2 x <|
                        \first f3 ->
                            child env f3 y <|
                                \second f4 ->
                                    child env f4 rxy <|
                                        \proof f5 ->
                                            finish (Ok ( VNeutral (NQuotSound (SoundFields domain relation first second proof)), f5 ))

module FormElm.Kernel.Evaluation exposing (dispatch, lookup, step)

{-| Evaluate one term. The recursive calls are supplied by the kernel.
Leaves keep their budget. Each composite term spends one unit, then
threads the remaining fuel through its children from left to right.
-}

import FormElm.Kernel.Application as Application
import FormElm.Kernel.Context exposing (Closure(..), Neutral(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.EvaluationList exposing (Evaluator)
import FormElm.Kernel.QuotientEvaluation as Quotient exposing (Child, advance)
import FormElm.Kernel.RecursorArguments as RecursorArguments exposing (Reducer)
import FormElm.Kernel.Term exposing (Term(..))
import FormElm.Kernel.Variable as Variable


{-| Registered inductives take priority. Preserve ordinary globals as
neutrals for weak head reduction, including transparent definitions.
-}
lookup : (String -> Maybe a) -> (String -> Maybe b) -> String -> Value
lookup family constructor name =
    case family name of
        Just _ ->
            VInd name []

        Nothing ->
            case constructor name of
                Just _ ->
                    VCtor name []

                Nothing ->
                    VNeutral (NGlobal name)


step : (String -> Value) -> Evaluator -> Reducer -> Int -> List Value -> Term -> Result KernelError ( Value, Int )
step global evaluate reduce =
    dispatch (advance evaluate) evaluate (\result -> result) global evaluate reduce


dispatch :
    Child answer
    -> (Int -> List Value -> Term -> answer)
    -> (Result KernelError ( Value, Int ) -> answer)
    -> (String -> Value) -> Evaluator -> Reducer -> Int -> List Value -> Term -> answer
dispatch child tail finish global evaluate reduce fuel env term =
    if fuel <= 0 then
        finish (Err OutOfFuel)

    else
        case term of
            Var index ->
                finish (Variable.eval fuel env index)

            Global name ->
                finish (Ok ( global name, fuel ))

            Sort level ->
                finish (Ok ( VSort level, fuel ))

            Pi qty name domain codomain ->
                child env (fuel - 1) domain <|
                    \value left ->
                        finish (Ok ( VPi qty name value (Closure env codomain), left ))

            Lam qty name ty body ->
                child env (fuel - 1) ty <|
                    \value left ->
                        finish (Ok ( VLam qty name value (Closure env body), left ))

            App fn arg ->
                child env (fuel - 1) fn <|
                    \function afterFn ->
                        child env afterFn arg <|
                            \argument afterArg ->
                                finish (Application.apply evaluate afterArg function argument)

            Let _ _ binding body ->
                child env (fuel - 1) binding <|
                    \value left ->
                        tail left (value :: env) body

            Rec rec ->
                finish (RecursorArguments.evaluate evaluate reduce (fuel - 1) env rec)

            QuotType a r ->
                Quotient.quotientWith child finish (fuel - 1) env a r

            QuotMk a r x ->
                Quotient.constructWith child finish (fuel - 1) env a r x

            QuotLift a r b f h q ->
                Quotient.liftWith child finish evaluate (fuel - 1) env a r b f h q

            QuotSound a r x y rxy ->
                Quotient.soundWith child finish (fuel - 1) env a r x y rxy

module FormElm.Kernel.Variable exposing
    ( eval
    , infer
    , inferEntry
    , inferNeutral
    , quote
    , toRuleQty
    )

{-| The variable cases of evaluation, inference and quotation. Only
inference depends on the representation of linear uses. An occurrence
contributes the empty set or the singleton at the binder's level.
-}

import FormElm.CoreRules as Rules exposing (CheckMode(..), Usage(..))
import FormElm.Kernel.Context exposing (Ctx, CtxEntry, Value, reverseIndex)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Quantity(..), Term(..), listGet)


toRuleQty : Quantity -> Rules.Qty
toRuleQty q =
    case q of
        QZero ->
            Rules.Q0

        QOne ->
            Rules.Q1

        QMany ->
            Rules.QOmega


infer : set -> (Int -> set) -> Ctx -> CheckMode -> Int -> Result KernelError ( Value, Usage set )
infer empty singleton ctx mode index =
    case listGet index ctx.entries of
        Nothing ->
            Err (UnboundVar index)

        Just entry ->
            inferEntry empty singleton mode (reverseIndex ctx.depth index) entry


inferEntry : set -> (Int -> set) -> CheckMode -> Int -> CtxEntry -> Result KernelError ( Value, Usage set )
inferEntry empty singleton mode level entry =
    if Rules.canUseVar mode (toRuleQty entry.qty) then
        case ( mode, entry.qty ) of
            ( CompMode, QOne ) ->
                Ok ( entry.ty, ExactUsage (singleton level) )

            _ ->
                Ok ( entry.ty, ExactUsage empty )

    else
        Err (ErasedVarUsedInComputational entry.name)


eval : Int -> List Value -> Int -> Result KernelError ( Value, Int )
eval fuel envVals index =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case listGet index envVals of
            Just value ->
                Ok ( value, fuel )

            Nothing ->
                Err (UnboundVar index)


inferNeutral : Int -> Ctx -> Int -> Result KernelError ( Value, Int )
inferNeutral fuel ctx level =
    if fuel <= 0 then
        Err OutOfFuel

    else
        let
            index =
                reverseIndex ctx.depth level
        in
        case listGet index ctx.entries of
            Just entry ->
                Ok ( entry.ty, fuel )

            Nothing ->
                Err (UnboundVar index)


quote : Int -> Int -> Int -> Result KernelError Term
quote fuel depth level =
    if fuel <= 0 then
        Err OutOfFuel

    else
        let
            index =
                reverseIndex depth level
        in
        if index < 0 then
            Err (UnboundVar index)

        else
            Ok (Var index)

module FormElm.Kernel.Minor exposing (Branch, compute, computeWith)

{-| A constructor identifies a minor by its family and ordinal.
Only its fields become arguments. The recursive hypotheses then use
the same fields and whatever fuel the first application left.
-}

import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Recursor exposing (Call, Compute)
import FormElm.Kernel.Term exposing (listGet)


type alias Branch =
    { family : String
    , index : Int
    , parameters : Int
    }


compute :
    (Int -> Value -> List Value -> Result KernelError ( Value, Int ))
    -> (List Value -> ( Value, Int ) -> Result KernelError ( Value, Int ))
    -> Branch
    -> Int
    -> Call
    -> String
    -> List Value
    -> Result KernelError ( Value, Int )
compute =
    computeWith identity


computeWith :
    (Result KernelError ( Value, Int ) -> answer)
    -> (Int -> Value -> List Value -> Result KernelError ( Value, Int ))
    -> (List Value -> ( Value, Int ) -> answer)
    -> Branch
    -> Compute answer
computeWith finish applyMany hypotheses branch fuel call name args =
    if branch.family /= call.indName then
        finish (Err (InvalidRecursorArity ("constructor '" ++ name ++ "' does not belong to '" ++ call.indName ++ "'")))

    else
        case listGet branch.index call.minors of
            Nothing ->
                finish (Err (InvalidRecursorArity ("missing minor branch for '" ++ name ++ "'")))

            Just minor ->
                let
                    fields =
                        List.drop branch.parameters args
                in
                case applyMany fuel minor fields of
                    Err reason ->
                        finish (Err reason)

                    Ok current ->
                        hypotheses fields current

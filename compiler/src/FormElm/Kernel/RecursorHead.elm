module FormElm.Kernel.RecursorHead exposing (Convert, Run, candidate, head, mismatch, resume)

{-| The caller has checked the initial fuel. A constructor can now
compute a minor. A neutral major keeps the recursor suspended unless
the equality rule applies and both endpoints convert. Checked subtraction
preserves the conversion budget of -1 when inspection leaves zero.
-}

import FormElm.Kernel.Context exposing (Neutral(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Quotation exposing (Stuck)
import FormElm.Kernel.Recursor exposing (Call)
import FormElm.Kernel.Term exposing (addIndex)


type alias Run a =
    Int -> a -> Result KernelError ( Value, Int )


type alias Convert =
    Int -> Value -> Value -> Result KernelError ()


head :
    Run Neutral
    -> Run Call
    -> Run Value
    -> Convert
    -> Bool
    -> Int
    -> Stuck
    -> Result KernelError ( Value, Int )
head inspect reduce finish convert isEquality fuel r =
    case inspect (addIndex fuel -1) r.major of
        Err reason ->
            Err reason

        Ok ( major, available ) ->
            resume reduce finish convert isEquality r major available


resume : Run Call -> Run Value -> Convert -> Bool -> Stuck -> Value -> Int -> Result KernelError ( Value, Int )
resume reduce finish convert isEquality r major available =
    case major of
        VCtor _ _ ->
            case reduce available (Call r.indName r.motiveLevel r.params r.motive r.minors r.indices major) of
                Err reason ->
                    Err reason

                Ok ( result, left ) ->
                    finish left result

        VNeutral neu ->
            let
                stuck =
                    Ok
                        ( VNeutral
                            (NRec
                                (Stuck r.indName r.motiveLevel r.params r.motive r.minors r.indices neu)
                            )
                        , available
                        )
            in
            case candidate isEquality r of
                Just ( x, y, minor ) ->
                    let
                        budget =
                            addIndex available -1
                    in
                    case convert budget x y of
                        Ok () ->
                            finish budget minor

                        Err reason ->
                            if mismatch reason then
                                stuck

                            else
                                Err reason

                Nothing ->
                    stuck

        _ ->
            Err (invalidMajor r.indName)


candidate : Bool -> Stuck -> Maybe ( Value, Value, Value )
candidate isEquality r =
    if isEquality then
        case ( r.params, r.indices, r.minors ) of
            ( [ _, x ], [ y ], [ minor ] ) ->
                Just ( x, y, minor )

            _ ->
                Nothing

    else
        Nothing


mismatch : KernelError -> Bool
mismatch reason =
    case reason of
        TypeMismatch _ ->
            True

        QuantityMismatch _ ->
            True

        _ ->
            False


invalidMajor : String -> KernelError
invalidMajor name =
    InvalidRecursorArity ("major premise of '" ++ name ++ ".rec' is not a constructor or neutral")

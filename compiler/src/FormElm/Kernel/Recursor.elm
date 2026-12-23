module FormElm.Kernel.Recursor exposing (Call, ComputeMinor, reduce)

{-| A constructor can select a minor branch. A neutral major keeps the
whole recursor suspended until the scrutinee becomes known.
-}

import FormElm.Kernel.Context exposing (Neutral(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Level)


type alias Call =
    { indName : String
    , motiveLevel : Level
    , params : List Value
    , motive : Value
    , minors : List Value
    , indices : List Value
    , major : Value
    }


type alias ComputeMinor =
    Int -> Call -> String -> List Value -> Result KernelError ( Value, Int )


reduce : ComputeMinor -> Int -> Call -> Result KernelError ( Value, Int )
reduce compute fuel call =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case call.major of
            VCtor name args ->
                compute (fuel - 1) call name args

            VNeutral neu ->
                Ok
                    ( VNeutral
                        (NRec
                            { indName = call.indName
                            , motiveLevel = call.motiveLevel
                            , params = call.params
                            , motive = call.motive
                            , minors = call.minors
                            , indices = call.indices
                            , major = neu
                            }
                        )
                    , fuel
                    )

            _ ->
                Err (invalidMajor call.indName)


invalidMajor : String -> KernelError
invalidMajor name =
    InvalidRecursorArity ("major premise of '" ++ name ++ ".rec' is not a constructor or neutral")

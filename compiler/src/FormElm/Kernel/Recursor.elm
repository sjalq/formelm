module FormElm.Kernel.Recursor exposing (Call, Compute, ComputeMinor, dispatch, reduce)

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


type alias Compute answer =
    Int -> Call -> String -> List Value -> answer


type alias ComputeMinor =
    Compute (Result KernelError ( Value, Int ))


reduce : ComputeMinor -> Int -> Call -> Result KernelError ( Value, Int )
reduce =
    dispatch identity


dispatch : (Result KernelError ( Value, Int ) -> answer) -> Compute answer -> Int -> Call -> answer
dispatch finish compute fuel call =
    if fuel <= 0 then
        finish (Err OutOfFuel)

    else
        case call.major of
            VCtor name args ->
                compute (fuel - 1) call name args

            VNeutral neu ->
                finish
                    (Ok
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
                    )

            _ ->
                finish (Err (invalidMajor call.indName))


invalidMajor : String -> KernelError
invalidMajor name =
    InvalidRecursorArity ("major premise of '" ++ name ++ ".rec' is not a constructor or neutral")

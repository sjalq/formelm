module FormElm.Kernel.GlobalType exposing (Lookup, infer, select)

{-| Resolve declarations in kernel order, then evaluate the chosen type
in the empty environment. A known constructor whose owner is missing
reports the owner's name.
-}

import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.EvaluationList exposing (Evaluator)
import FormElm.Kernel.Term exposing (Term)


type alias Lookup =
    { definition : String -> Maybe Term
    , theoremType : String -> Maybe Term
    , family : String -> Maybe Term
    , opaque : String -> Maybe Term
    , constructor : String -> Maybe ( String, Maybe Term )
    }


infer : Lookup -> Evaluator -> Int -> String -> Result KernelError ( Value, Int )
infer lookup evaluate fuel name =
    select lookup name
        |> Result.andThen (evaluate fuel [])


select : Lookup -> String -> Result KernelError Term
select lookup name =
    case lookup.definition name of
        Just ty ->
            Ok ty

        Nothing ->
            case lookup.theoremType name of
                Just ty ->
                    Ok ty

                Nothing ->
                    case lookup.family name of
                        Just ty ->
                            Ok ty

                        Nothing ->
                            case lookup.opaque name of
                                Just ty ->
                                    Ok ty

                                Nothing ->
                                    case lookup.constructor name of
                                        Nothing ->
                                            Err (UnknownGlobal name)

                                        Just ( owner, result ) ->
                                            case result of
                                                Just ty ->
                                                    Ok ty

                                                Nothing ->
                                                    Err (UnknownGlobal owner)

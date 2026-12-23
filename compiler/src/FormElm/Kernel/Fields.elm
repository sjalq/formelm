module FormElm.Kernel.Fields exposing (Step, advance, apply, applyWith)

{-| Walk the constructor fields in declaration order. A recursive field
uses the parameters and earlier fields as its scope. Every field enters
the scope for the remaining fields, including nonrecursive ones.
-}

import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Quantity, Term)


type alias Step answer =
    (( Value, Int ) -> answer) -> List Value -> Value -> List Term -> ( Value, Int ) -> answer


apply :
    (Term -> Maybe (List Term))
    -> (List Value -> Value -> List Term -> ( Value, Int ) -> Result KernelError ( Value, Int ))
    -> String
    -> List ( Quantity, String, Term )
    -> List Value
    -> List Value
    -> ( Value, Int )
    -> Result KernelError ( Value, Int )
apply classify applyOne =
    applyWith identity classify (advance applyOne)


advance :
    (List Value -> Value -> List Term -> ( Value, Int ) -> Result KernelError ( Value, Int ))
    -> Step (Result KernelError ( Value, Int ))
advance applyOne continue scope field indices current =
    case applyOne scope field indices current of
        Err reason ->
            Err reason

        Ok next ->
            continue next


applyWith :
    (Result KernelError ( Value, Int ) -> answer)
    -> (Term -> Maybe (List Term))
    -> Step answer
    -> String
    -> List ( Quantity, String, Term )
    -> List Value
    -> List Value
    -> ( Value, Int )
    -> answer
applyWith finish classify applyOne name args fields scope current =
    case args of
        [] ->
            case fields of
                [] ->
                    finish (Ok current)

                _ :: _ ->
                    finish (Err (wrongArity name))

        ( _, _, domain ) :: more ->
            case fields of
                [] ->
                    finish (Err (wrongArity name))

                field :: rest ->
                    case classify domain of
                        Nothing ->
                            applyWith finish classify applyOne name more rest (field :: scope) current

                        Just indices ->
                            applyOne
                                (\next -> applyWith finish classify applyOne name more rest (field :: scope) next)
                                scope field indices current


wrongArity : String -> KernelError
wrongArity name =
    InvalidRecursorArity ("wrong number of fields for '" ++ name ++ ".rec'")

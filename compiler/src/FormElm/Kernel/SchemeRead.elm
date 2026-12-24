module FormElm.Kernel.SchemeRead exposing (Services, collect, lookup, resolve, zeros)

{-| The theorem table stores the original statement. A reference selects
a member and a substitution before reading that member's declaration.
The name decoder and the per-level operations are supplied by Scheme.
-}

import FormElm.Integer exposing (Digits(..))
import FormElm.Kernel.Term exposing (Level, Term)
import FormElm.Universe exposing (Normal(..))


type alias Services =
    { specialization : String -> Maybe ( String, List Level )
    , normal : Level -> Maybe Normal
    , enough : Int -> Normal -> Bool
    , instantiate : List Normal -> Term -> Term
    }


zeros : List Int -> List Normal
zeros costs =
    List.map (\_ -> Form One []) costs


{-| Consume one level per bound. Fail on either arity mismatch, a failed
conversion or a level without room for its corresponding offset.
-}
collect : Services -> List Int -> List Level -> List Normal -> Maybe (List Normal)
collect svc costs arguments reversed =
    case costs of
        [] ->
            case arguments of
                [] ->
                    Just (List.reverse reversed)

                _ :: _ ->
                    Nothing

        cost :: more ->
            case arguments of
                [] ->
                    Nothing

                level :: rest ->
                    case svc.normal level of
                        Nothing ->
                            Nothing

                        Just value ->
                            if svc.enough cost value then
                                collect svc more rest (value :: reversed)

                            else
                                Nothing


resolve :
    Services
    -> (String -> bounds -> Maybe (List Int))
    -> bounds
    -> String
    -> Maybe ( String, Term -> Term )
resolve svc bound bounds name =
    case svc.specialization name of
        Nothing ->
            case bound name bounds of
                Nothing ->
                    Just ( name, identity )

                Just costs ->
                    Just ( name, svc.instantiate (zeros costs) )

        Just ( member, arguments ) ->
            case bound member bounds of
                Nothing ->
                    Nothing

                Just costs ->
                    case collect svc costs arguments [] of
                        Nothing ->
                            Nothing

                        Just values ->
                            Just ( member, svc.instantiate values )


lookup :
    Services
    -> (String -> bounds -> Maybe (List Int))
    -> (String -> table -> Maybe Term)
    -> bounds
    -> table
    -> String
    -> Maybe Term
lookup svc bound raw bounds table name =
    case resolve svc bound bounds name of
        Just ( key, specialize ) ->
            Maybe.map specialize (raw key table)

        Nothing ->
            Nothing

module FormElm.Kernel.Direct exposing (classify, gather, unroll)

{-| Arguments are collected in application order. The caller checks
arity separately, so even a short application of the named family
counts as a recursive field and has no indices.
-}

import FormElm.Kernel.Term exposing (Term(..))


classify : String -> Int -> Term -> Maybe (List Term)
classify family parameters ty =
    let
        ( head, args ) =
            unroll ty
    in
    case head of
        Global name ->
            if name == family then
                Just (List.drop parameters args)

            else
                Nothing

        _ ->
            Nothing


unroll : Term -> ( Term, List Term )
unroll term =
    gather term []


gather : Term -> List Term -> ( Term, List Term )
gather term args =
    case term of
        App fn arg ->
            gather fn (arg :: args)

        _ ->
            ( term, args )

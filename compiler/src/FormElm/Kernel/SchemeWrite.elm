module FormElm.Kernel.SchemeWrite exposing (Services, declare, offsets)

{-| Keep the declaration checks and the bounds update together. The kernel
supplies the concrete dictionaries and the traversal of universe uses.
-}

import FormElm.Kernel.Term exposing (Term)


type alias Services b uses =
    { empty : uses
    , collect : b -> Term -> uses -> uses
    , size : uses -> Int
    , dense : uses -> Int -> Bool
    , excessive : List Int -> Bool
    , values : uses -> List Int
    , insert : String -> List Int -> b -> b
    }


declare : Services b uses -> b -> String -> Term -> Term -> Result String b
declare svc bounds name ty body =
    let
        signature =
            svc.collect bounds ty svc.empty

        all =
            svc.collect bounds body signature

        arity =
            svc.size signature
    in
    if not (svc.dense signature arity) then
        Err ("Unused universe parameter in the signature of " ++ name ++ ".")

    else if svc.size all /= arity then
        Err ("A universe variable escapes the signature of " ++ name ++ ".")

    else if arity == 0 then
        Ok bounds

    else
        let
            costs =
                svc.values all
        in
        if svc.excessive costs then
            Err ("The universe parameters of " ++ name ++ " have no legal instance.")

        else
            Ok (svc.insert name costs bounds)


{-| Describe the offsets independently of whether the declaration succeeds.
Only the signature binds parameters. The body may raise their costs.
-}
offsets : Services b uses -> b -> Term -> Term -> Maybe (List Int)
offsets svc bounds ty body =
    let
        signature =
            svc.collect bounds ty svc.empty
    in
    if svc.size signature == 0 then
        Nothing

    else
        Just (svc.values (svc.collect bounds body signature))

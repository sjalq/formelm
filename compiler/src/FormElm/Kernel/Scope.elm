module FormElm.Kernel.Scope exposing (outside)

{-| Reject free indices and binders that would exceed the exact depth limit.
Only bodies see the new binder. Each domain (and each let value) still
sees the old depth. Recursor fields introduce no implicit binders.

Keep the calls on binder bodies and the application spine in tail
position. Even a name or a sort rejects an invalid starting depth.

-}

import FormElm.Kernel.Term exposing (Term(..), depthUnder)


outside : Int -> Term -> Bool
outside d term =
    case term of
        Var i ->
            not (0 <= i) || not (i < d) || not (d <= 9007199254740991)

        Global _ ->
            d < 0 || 9007199254740991 < d

        Sort _ ->
            d < 0 || 9007199254740991 < d

        Pi _ _ domain body ->
            if not (d < 9007199254740991) || outside d domain then
                True

            else
                outside (depthUnder d) body

        Lam _ _ ty body ->
            if not (d < 9007199254740991) || outside d ty then
                True

            else
                outside (depthUnder d) body

        App fn arg ->
            if outside d arg then
                True

            else
                outside d fn

        Let _ ty value body ->
            if not (d < 9007199254740991) || outside d ty || outside d value then
                True

            else
                outside (depthUnder d) body

        Rec r ->
            if
                List.any (outside d) r.params
                    || outside d r.motive
                    || List.any (outside d) r.minors
                    || List.any (outside d) r.indices
            then
                True

            else
                outside d r.major

        QuotType a r ->
            if outside d a then
                True

            else
                outside d r

        QuotMk a r x ->
            if outside d a || outside d r then
                True

            else
                outside d x

        QuotLift a r b f h q ->
            if outside d a || outside d r || outside d b || outside d f || outside d h then
                True

            else
                outside d q

        QuotSound a r x y proof ->
            if outside d a || outside d r || outside d x || outside d y then
                True

            else
                outside d proof

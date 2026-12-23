module FormElm.Kernel.Occurrence exposing (occurs, occursWith)

{-| Match a de Bruijn index at the current depth. Domains are outside
their binder. A recursor introduces no additional scope.
-}

import FormElm.Kernel.Term exposing (Term(..), depthUnder)


occurs : Int -> Term -> Bool
occurs =
    occursWith depthUnder


occursWith : (Int -> Int) -> Int -> Term -> Bool
occursWith under target term =
    case term of
        Var i ->
            i == target

        Global _ ->
            False

        Sort _ ->
            False

        Pi _ _ dom cod ->
            occursWith under target dom || occursWith under (under target) cod

        Lam _ _ ty body ->
            occursWith under target ty || occursWith under (under target) body

        App f a ->
            occursWith under target f || occursWith under target a

        Let _ ty val body ->
            occursWith under target ty || occursWith under target val || occursWith under (under target) body

        Rec r ->
            List.any (occursWith under target) r.params
                || occursWith under target r.motive
                || List.any (occursWith under target) r.minors
                || List.any (occursWith under target) r.indices
                || occursWith under target r.major

        QuotType a r ->
            occursWith under target a || occursWith under target r

        QuotMk a r x ->
            occursWith under target a || occursWith under target r || occursWith under target x

        QuotLift a r b f h q ->
            occursWith under target a
                || occursWith under target r
                || occursWith under target b
                || occursWith under target f
                || occursWith under target h
                || occursWith under target q

        QuotSound a r x y rxy ->
            occursWith under target a
                || occursWith under target r
                || occursWith under target x
                || occursWith under target y
                || occursWith under target rxy

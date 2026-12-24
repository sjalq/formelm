module FormElm.Kernel.Primitive exposing
    ( CtorDecl
    , IndDecl
    , ctorTypeTerm
    , equality
    , inductiveTypeTerm
    , specialize
    , wrapPis
    )

{-| Shared declaration syntax for specialization and lookup. Kernel
keeps the checked tables private and rechecks each specialization before
using the resulting local environment.
-}

import FormElm.Kernel.Term exposing (Level(..), Quantity(..), Term(..), addIndex, listGet, mapChildren)


type alias CtorDecl =
    { name : String
    , args : List ( Quantity, String, Term )
    , indexArgs : List Term
    }


type alias IndDecl =
    { name : String
    , params : List ( Quantity, String, Term )
    , indices : List ( Quantity, String, Term )
    , resultLevel : Level
    , ctors : List CtorDecl
    }


equality : IndDecl
equality =
    { name = "Eq"
    , params =
        [ ( QZero, "a", Sort (LType 0) )
        , ( QZero, "x", Var 0 )
        ]
    , indices =
        [ ( QZero, "y", Var 1 ) ]
    , resultLevel = LProp
    , ctors =
        [ { name = "Refl"
          , args = []
          , indexArgs = [ Var 0 ]
          }
        ]
    }


parameter : List Level -> Int -> ( Quantity, String, Term ) -> ( Quantity, String, Term )
parameter levels i ( q, name, ty ) =
    case ( ty, listGet i levels ) of
        ( Sort (LType 0), Just level ) ->
            ( q, name, Sort level )

        _ ->
            ( q, name, ty )


rename : String -> (String -> String) -> Term -> Term
rename family at term =
    case term of
        Global name ->
            if name == family then
                Global (at name)

            else
                term

        _ ->
            mapChildren (rename family at) (rename family at) term


constructor : String -> (String -> String) -> CtorDecl -> CtorDecl
constructor family at ctor =
    { name = at ctor.name
    , args = List.map (\( q, n, ty ) -> ( q, n, rename family at ty )) ctor.args
    , indexArgs = List.map (rename family at) ctor.indexArgs
    }


specialize : (Level -> Level -> Level) -> (String -> String) -> String -> List Level -> IndDecl -> IndDecl
specialize imax at family levels base =
    let
        resultLevel =
            if base.resultLevel == LProp then
                LProp

            else
                List.foldl imax (LType 0) levels
    in
    { name = at family
    , params = List.indexedMap (parameter levels) base.params
    , indices = base.indices
    , ctors = List.map (constructor family at) base.ctors
    , resultLevel = resultLevel
    }


inductiveTypeTerm : IndDecl -> Term
inductiveTypeTerm ind =
    wrapPis ind.params (wrapPis ind.indices (Sort ind.resultLevel))


ctorTypeTerm : IndDecl -> CtorDecl -> Term
ctorTypeTerm ind ctor =
    let
        numArgs =
            List.length ctor.args

        -- The newest parameter is just outside the constructor fields.
        -- Supply the parameters from oldest to newest and reject overflow
        -- through the same invalid index as a shift under a binder.
        paramVars =
            ind.params
                |> List.indexedMap (\k _ -> Var (addIndex numArgs k))
                |> List.reverse

        ret =
            List.foldl (\a f -> App f a) (Global ind.name) (paramVars ++ ctor.indexArgs)
    in
    wrapPis ind.params (wrapPis ctor.args ret)


wrapPis : List ( Quantity, String, Term ) -> Term -> Term
wrapPis binders body =
    List.foldr (\( q, name, ty ) acc -> Pi q name ty acc) body binders

module FormElm.Elab exposing
    ( ElabCtx
    , emptyElabCtx
    , extendElabCtx
    , elabTerm
    , elabTermWithExpected
    , elabIndexedType
    , inferCoreInElabCtx
    , shiftCore
    , substCore0
    )

{-| Bidirectional surface-to-Core elaborator (`Surface.STerm` -> `Kernel.Term`).

Handles:
  - Name resolution to de Bruijn indices / verified globals
  - Automatic insertion of omitted leading `(0 a : Type 0)` implicit type
    arguments on polymorphic globals and constructors
  - Surface sugars: `[]` -> `Nil`, `h :: t` -> `Cons h t`, `(x, y)` -> `MkPair x y`,
    `lhs == rhs` -> `Eq <inferredTy> lhs rhs`
  - Indexed GADT declaration elaboration (`IndexedTypeDecl` -> `Kernel.IndDecl`)

All elaborated terms are untrusted until independently verified by `FormElm.Kernel`.

-}

import FormElm.Kernel as K exposing (Level(..), Quantity(..), Term(..))
import FormElm.Surface as S exposing (STerm(..))


type alias ElabCtx =
    List ( String, Quantity, Term )


emptyElabCtx : ElabCtx
emptyElabCtx =
    []


extendElabCtx : String -> Quantity -> Term -> ElabCtx -> ElabCtx
extendElabCtx name qty ty ctx =
    ( name, qty, ty ) :: ctx


elabTerm : K.VerifiedEnv -> ElabCtx -> STerm -> Result String Term
elabTerm env ctx sterm =
    elabTermWithExpected env ctx Nothing sterm


elabTermWithExpected : K.VerifiedEnv -> ElabCtx -> Maybe Term -> STerm -> Result String Term
elabTermWithExpected env ctx maybeExpected sterm =
    case sterm of
        SSort lvl ->
            Ok (Sort lvl)

        SVar name ->
            case findLocal name ctx of
                Just idx ->
                    Ok (Var idx)

                Nothing ->
                    let
                        coreName =
                            mapSurfaceGlobal name
                    in
                    -- Check if it's a nullary polymorphic ctor like `Nil` or `Nothing` that needs an implicit type arg from `maybeExpected`
                    case maybeExpected of
                        Just expTy ->
                            maybeInsertImplicitForNullary env ctx coreName expTy

                        Nothing ->
                            Ok (Global coreName)

        SPi q name dom cod ->
            elabTerm env ctx dom
                |> Result.andThen
                    (\cDom ->
                        elabTerm env (extendElabCtx name q cDom ctx) cod
                            |> Result.map (\cCod -> Pi q name cDom cCod)
                    )

        SLam q name ty body ->
            elabTerm env ctx ty
                |> Result.andThen
                    (\cTy ->
                        elabTerm env (extendElabCtx name q cTy ctx) body
                            |> Result.map (\cBody -> Lam q name cTy cBody)
                    )

        SLet name ty val body ->
            elabTerm env ctx ty
                |> Result.andThen
                    (\cTy ->
                        elabTermWithExpected env ctx (Just cTy) val
                            |> Result.andThen
                                (\cVal ->
                                    elabTermWithExpected env (extendElabCtx name QMany cTy ctx) (Maybe.map (shiftCore 0 1) maybeExpected) body
                                        |> Result.map (\cBody -> Let name cTy cVal cBody)
                                )
                    )

        SList elems ->
            case elems of
                [] ->
                    case maybeExpected of
                        Just expTy ->
                            case extractListElemTy expTy of
                                Just elemTy ->
                                    Ok (App (Global "Nil") elemTy)

                                Nothing ->
                                    Err "Cannot infer element type of empty list '[]'; provide type annotation or use 'Nil a'"

                        Nothing ->
                            Err "Cannot infer element type of empty list '[]'"

                h :: rest ->
                    elabTerm env ctx h
                        |> Result.andThen
                            (\cH ->
                                inferCoreInElabCtx env ctx cH
                                    |> Result.andThen
                                        (\elemTy ->
                                            elabListRest env ctx elemTy rest
                                                |> Result.map (\cRest -> App (App (App (Global "Cons") elemTy) cH) cRest)
                                        )
                            )

        SCons h t ->
            elabTerm env ctx h
                |> Result.andThen
                    (\cH ->
                        inferCoreInElabCtx env ctx cH
                            |> Result.andThen
                                (\elemTy ->
                                    elabTermWithExpected env ctx (Just (App (Global "List") elemTy)) t
                                        |> Result.map (\cT -> App (App (App (Global "Cons") elemTy) cH) cT)
                                )
                    )

        SPair a b ->
            elabTerm env ctx a
                |> Result.andThen
                    (\cA ->
                        elabTerm env ctx b
                            |> Result.andThen
                                (\cB ->
                                    Result.map2
                                        (\ta tb -> App (App (App (App (Global "MkPair") ta) tb) cA) cB)
                                        (inferCoreInElabCtx env ctx cA)
                                        (inferCoreInElabCtx env ctx cB)
                                )
                    )

        SEq lhs rhs ->
            elabTerm env ctx lhs
                |> Result.andThen
                    (\cLhs ->
                        inferCoreInElabCtx env ctx cLhs
                            |> Result.andThen
                                (\lhsTy ->
                                    elabTermWithExpected env ctx (Just lhsTy) rhs
                                        |> Result.map (\cRhs -> App (App (App (Global "Eq") lhsTy) cLhs) cRhs)
                                )
                    )

        SApp _ _ ->
            let
                ( head, args ) =
                    unrollSApp sterm
            in
            case head of
                SVar fnName ->
                    case findLocal fnName ctx of
                        Just idx ->
                            traverseResult (elabTerm env ctx) args
                                |> Result.map (\cArgs -> List.foldl (\a f -> App f a) (Var idx) cArgs)

                        Nothing ->
                            elabGlobalApp env ctx maybeExpected (mapSurfaceGlobal fnName) args

                _ ->
                    elabTerm env ctx head
                        |> Result.andThen
                            (\cHead ->
                                traverseResult (elabTerm env ctx) args
                                    |> Result.map (\cArgs -> List.foldl (\a f -> App f a) cHead cArgs)
                            )


elabListRest : K.VerifiedEnv -> ElabCtx -> Term -> List STerm -> Result String Term
elabListRest env ctx elemTy elems =
    case elems of
        [] ->
            Ok (App (Global "Nil") elemTy)

        h :: rest ->
            elabTermWithExpected env ctx (Just elemTy) h
                |> Result.andThen
                    (\cH ->
                        elabListRest env ctx elemTy rest
                            |> Result.map (\cRest -> App (App (App (Global "Cons") elemTy) cH) cRest)
                    )


{-| Elaborates a global application `g arg1 ... argN`, automatically inserting
omitted leading `(0 a : Type 0)` implicit type arguments when the user wrote
the value arguments directly (e.g. `append xs ys`, `Just x`, `Cons h t`).
-}
elabGlobalApp : K.VerifiedEnv -> ElabCtx -> Maybe Term -> String -> List STerm -> Result String Term
elabGlobalApp env ctx maybeExpected gName sArgs =
    case lookupGlobalCoreType env gName of
        Nothing ->
            -- Fallback: elaborate directly
            traverseResult (elabTerm env ctx) sArgs
                |> Result.map (\cArgs -> List.foldl (\a f -> App f a) (Global gName) cArgs)

        Just gTy ->
            let
                ( leadingImplicits, bodyTy ) =
                    peelLeadingTypeImplicits gTy

                numImplicits =
                    List.length leadingImplicits

                totalPiArgs =
                    countPis bodyTy
            in
            if numImplicits == 0 || List.length sArgs > totalPiArgs then
                -- User supplied explicit type args (or global has none): elaborate directly
                traverseResult (elabTerm env ctx) sArgs
                    |> Result.map (\cArgs -> List.foldl (\a f -> App f a) (Global gName) cArgs)

            else
                -- User omitted the leading `(0 a : Type 0)` args!
                -- First pass: elaborate args that do NOT need expected types (non-empty-list / non-Nothing),
                -- unify their types against `paramDomTys` (plus `maybeExpected` against `retTemplate`),
                -- then elaborate any remaining args (like `[]`) with their instantiated expected type!
                let
                    ( paramDomTys, retTemplate ) =
                        peelPiDomains (List.length sArgs) bodyTy

                    inferredFromExpected =
                        case maybeExpected of
                            Just expTy ->
                                unifyCoreTypeImplicits numImplicits retTemplate expTy []

                            Nothing ->
                                []

                    -- Also collect type vars already in `ctx` (e.g. `(0 a : Type)`) as fallback for `Q [] []`
                    pass1 =
                        List.foldl
                            (\( sArg, domTemplate ) acc ->
                                if isAmbiguousEmpty sArg then
                                    acc

                                else
                                    case elabTerm env ctx sArg |> Result.andThen (inferCoreInElabCtx env ctx) of
                                        Ok argTy ->
                                            unifyCoreTypeImplicits numImplicits domTemplate argTy acc

                                        Err _ ->
                                            acc
                            )
                            inferredFromExpected
                            (List.map2 Tuple.pair sArgs paramDomTys)

                    -- Fallback: if an implicit param is still unresolved, use the first Type var in `ctx` if unique
                    fallbackTypeVar =
                        ctx
                            |> List.indexedMap (\i ( _, _, t ) -> if t == Sort (LType 0) then Just (Var i) else Nothing)
                            |> List.filterMap identity
                            |> List.head

                    resolvedImplicits =
                        List.range 0 (numImplicits - 1)
                            |> List.map
                                (\k ->
                                    case lookupAssoc k pass1 of
                                        Just t ->
                                            Just t

                                        Nothing ->
                                            fallbackTypeVar
                                )
                in
                case sequenceMaybes resolvedImplicits of
                    Just implTerms ->
                        let
                            instDom domTemplate =
                                substImplicits implTerms domTemplate

                            elabOneArg ( sArg, domTemplate ) =
                                elabTermWithExpected env ctx (Just (instDom domTemplate)) sArg
                        in
                        traverseResult elabOneArg (List.map2 Tuple.pair sArgs paramDomTys)
                            |> Result.map (\cValArgs -> List.foldl (\a f -> App f a) (Global gName) (implTerms ++ cValArgs))

                    Nothing ->
                        traverseResult (elabTerm env ctx) sArgs
                            |> Result.map (\cArgs -> List.foldl (\a f -> App f a) (Global gName) cArgs)


maybeInsertImplicitForNullary : K.VerifiedEnv -> ElabCtx -> String -> Term -> Result String Term
maybeInsertImplicitForNullary env _ gName expTy =
    case lookupGlobalCoreType env gName of
        Nothing ->
            Ok (Global gName)

        Just gTy ->
            let
                ( leadingImplicits, retTemplate ) =
                    peelLeadingTypeImplicits gTy

                numImplicits =
                    List.length leadingImplicits
            in
            if numImplicits == 0 then
                Ok (Global gName)

            else
                let
                    inferred =
                        unifyCoreTypeImplicits numImplicits retTemplate expTy []

                    resolved =
                        List.range 0 (numImplicits - 1)
                            |> List.map (\k -> lookupAssoc k inferred)
                in
                case sequenceMaybes resolved of
                    Just implTerms ->
                        Ok (List.foldl (\a f -> App f a) (Global gName) implTerms)

                    Nothing ->
                        Ok (Global gName)


{-| Elaborates an `IndexedTypeDecl` (GADT) into a `Kernel.IndDecl`. -}
elabIndexedType :
    K.VerifiedEnv
    ->
        { name : String
        , params : List ( Quantity, String, STerm )
        , indices : List ( Quantity, String, STerm )
        , resultLevel : Level
        , ctors : List S.SCtor
        }
    -> Result String K.IndDecl
elabIndexedType env decl =
    let
        elabTele binders ctx acc =
            case binders of
                [] ->
                    Ok ( List.reverse acc, ctx )

                ( q, n, st ) :: rest ->
                    elabTerm env ctx st
                        |> Result.andThen
                            (\ct ->
                                elabTele rest (extendElabCtx n q ct ctx) (( q, n, ct ) :: acc)
                            )
    in
    elabTele decl.params emptyElabCtx []
        |> Result.andThen
            (\( cParams, ctxParams ) ->
                elabTele decl.indices ctxParams []
                    |> Result.andThen
                        (\( cIndices, _ ) ->
                            let
                                elabOneCtor c =
                                    elabTele c.args ctxParams []
                                        |> Result.andThen
                                            (\( cArgs, ctxAfterArgs ) ->
                                                traverseResult (elabTerm env ctxAfterArgs) c.indexArgs
                                                    |> Result.map
                                                        (\cIdxArgs ->
                                                            { name = c.name
                                                            , args = cArgs
                                                            , indexArgs = cIdxArgs
                                                            }
                                                        )
                                            )
                            in
                            traverseResult elabOneCtor decl.ctors
                                |> Result.map
                                    (\cCtors ->
                                        { name = decl.name
                                        , params = cParams
                                        , indices = cIndices
                                        , resultLevel = decl.resultLevel
                                        , ctors = cCtors
                                        }
                                    )
                        )
            )



-- ====== CORE TYPE INFERENCE IN ELAB CONTEXT ======


{-| Infers the syntactic Core type of an already-elaborated term inside `ElabCtx`. -}
inferCoreInElabCtx : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
inferCoreInElabCtx env ctx term =
    case term of
        Var idx ->
            case listGet idx ctx of
                Just ( _, _, ty ) ->
                    -- `ty` was stored at depth `len - idx - 1`, so shift it up by `idx + 1`!
                    Ok (shiftCore 0 (idx + 1) ty)

                Nothing ->
                    Err ("Unbound variable index " ++ String.fromInt idx)

        Global name ->
            case lookupGlobalCoreType env name of
                Just ty ->
                    Ok ty

                Nothing ->
                    Err ("Unknown global '" ++ name ++ "'")

        Sort lvl ->
            Ok (Sort (K.levelSucc lvl))

        Pi _ _ _ _ ->
            Ok (Sort (LType 0))

        Lam q name ty body ->
            inferCoreInElabCtx env (extendElabCtx name q ty ctx) body
                |> Result.map (\bTy -> Pi q name ty bTy)

        App fn arg ->
            inferCoreInElabCtx env ctx fn
                |> Result.andThen
                    (\fnTy ->
                        case fnTy of
                            Pi _ _ _ cod ->
                                Ok (substCore0 arg cod)

                            _ ->
                                Err "Application of non-function during elaboration"
                    )

        Let name ty val body ->
            inferCoreInElabCtx env (extendElabCtx name QMany ty ctx) body
                |> Result.map (substCore0 val)

        Rec r ->
            Ok (List.foldl (\a f -> App f a) r.motive (r.indices ++ [ r.major ]))


lookupGlobalCoreType : K.VerifiedEnv -> String -> Maybe Term
lookupGlobalCoreType env name =
    case K.lookupDef name env of
        Just def ->
            Just def.ty

        Nothing ->
            case List.filter (\( n, _ ) -> n == name) (K.listTheorems env) of
                ( _, ty ) :: _ ->
                    Just ty

                [] ->
                    case K.lookupInd name env of
                        Just ind ->
                            Just
                                (List.foldr (\( q, n, t ) acc -> Pi q n t acc)
                                    (List.foldr (\( q, n, t ) acc -> Pi q n t acc) (Sort ind.resultLevel) ind.indices)
                                    ind.params
                                )

                        Nothing ->
                            case K.lookupCtor name env of
                                Just ctorInfo ->
                                    K.lookupInd ctorInfo.indName env
                                        |> Maybe.map
                                            (\ind ->
                                                let
                                                    numParams =
                                                        List.length ind.params

                                                    numArgs =
                                                        List.length ctorInfo.ctor.args

                                                    paramVars =
                                                        List.range 0 (numParams - 1)
                                                            |> List.map (\k -> Var (numArgs + numParams - 1 - k))

                                                    ret =
                                                        List.foldl (\a f -> App f a) (Global ind.name) (paramVars ++ ctorInfo.ctor.indexArgs)
                                                in
                                                List.foldr (\( q, n, t ) acc -> Pi q n t acc)
                                                    (List.foldr (\( q, n, t ) acc -> Pi q n t acc) ret ctorInfo.ctor.args)
                                                    ind.params
                                            )

                                Nothing ->
                                    Nothing



-- ====== IMPLICIT ARGUMENT UNIFICATION ======


peelLeadingTypeImplicits : Term -> ( List String, Term )
peelLeadingTypeImplicits ty =
    let
        go t acc =
            case t of
                Pi QZero name (Sort (LType 0)) cod ->
                    go cod (name :: acc)

                _ ->
                    ( List.reverse acc, t )
    in
    go ty []


countPis : Term -> Int
countPis ty =
    case ty of
        Pi _ _ _ cod ->
            1 + countPis cod

        _ ->
            0


peelPiDomains : Int -> Term -> ( List Term, Term )
peelPiDomains n ty =
    let
        go k depth t acc =
            if k <= 0 then
                ( List.reverse acc, t )

            else
                case t of
                    Pi _ _ dom cod ->
                        go (k - 1) (depth + 1) cod (shiftCore 0 (-depth) dom :: acc)

                    _ ->
                        ( List.reverse acc, t )
    in
    go n 0 ty []


unifyCoreTypeImplicits : Int -> Term -> Term -> List ( Int, Term ) -> List ( Int, Term )
unifyCoreTypeImplicits numImplicits template actual acc =
    case ( template, actual ) of
        ( Var idx, _ ) ->
            if idx >= 0 && idx < numImplicits then
                let
                    -- Param index from left: `(numImplicits - 1) - idx`
                    k =
                        (numImplicits - 1) - idx
                in
                if lookupAssoc k acc /= Nothing then
                    acc

                else
                    ( k, actual ) :: acc

            else
                acc

        ( App f1 a1, App f2 a2 ) ->
            unifyCoreTypeImplicits numImplicits a1 a2 (unifyCoreTypeImplicits numImplicits f1 f2 acc)

        ( Pi _ _ d1 c1, Pi _ _ d2 c2 ) ->
            unifyCoreTypeImplicits numImplicits d1 d2 acc

        _ ->
            acc


extractListElemTy : Term -> Maybe Term
extractListElemTy ty =
    case ty of
        App (Global "List") elemTy ->
            Just elemTy

        _ ->
            Nothing



-- ====== HELPERS ======


isAmbiguousEmpty : STerm -> Bool
isAmbiguousEmpty t =
    case t of
        SList [] ->
            True

        SVar "Nil" ->
            True

        SVar "Nothing" ->
            True

        _ ->
            False


substImplicits : List Term -> Term -> Term
substImplicits implTerms template =
    let
        numImpl =
            List.length implTerms

        go depth t =
            case t of
                Var i ->
                    if i >= depth && i < depth + numImpl then
                        let
                            k =
                                (numImpl - 1) - (i - depth)
                        in
                        listGet k implTerms
                            |> Maybe.map (shiftCore 0 depth)
                            |> Maybe.withDefault (Var i)

                    else
                        Var i

                App f a ->
                    App (go depth f) (go depth a)

                Pi q n d c ->
                    Pi q n (go depth d) (go (depth + 1) c)

                Lam q n ty b ->
                    Lam q n (go depth ty) (go (depth + 1) b)

                _ ->
                    t
    in
    go 0 template


mapSurfaceGlobal : String -> String
mapSurfaceGlobal name =
    case name of
        "Never" ->
            "Empty"

        "()" ->
            "TT"

        other ->
            other


unrollSApp : STerm -> ( STerm, List STerm )
unrollSApp t =
    let
        go curr acc =
            case curr of
                SApp f a ->
                    go f (a :: acc)

                _ ->
                    ( curr, acc )
    in
    go t []


findLocal : String -> ElabCtx -> Maybe Int
findLocal target ctx =
    let
        go rem i =
            case rem of
                [] ->
                    Nothing

                ( n, _, _ ) :: rest ->
                    if n == target then
                        Just i

                    else
                        go rest (i + 1)
    in
    go ctx 0


shiftCore : Int -> Int -> Term -> Term
shiftCore cutoff delta term =
    if delta == 0 then
        term

    else
        case term of
            Var i ->
                if i >= cutoff then
                    Var (i + delta)

                else
                    Var i

            Global g ->
                Global g

            Sort l ->
                Sort l

            Pi q n dom cod ->
                Pi q n (shiftCore cutoff delta dom) (shiftCore (cutoff + 1) delta cod)

            Lam q n ty body ->
                Lam q n (shiftCore cutoff delta ty) (shiftCore (cutoff + 1) delta body)

            App f a ->
                App (shiftCore cutoff delta f) (shiftCore cutoff delta a)

            Let n ty val body ->
                Let n (shiftCore cutoff delta ty) (shiftCore cutoff delta val) (shiftCore (cutoff + 1) delta body)

            Rec r ->
                Rec
                    { indName = r.indName
                    , motiveLevel = r.motiveLevel
                    , params = List.map (shiftCore cutoff delta) r.params
                    , motive = shiftCore cutoff delta r.motive
                    , minors = List.map (shiftCore cutoff delta) r.minors
                    , indices = List.map (shiftCore cutoff delta) r.indices
                    , major = shiftCore cutoff delta r.major
                    }


substCore0 : Term -> Term -> Term
substCore0 replacement body =
    let
        go depth t =
            case t of
                Var i ->
                    if i == depth then
                        shiftCore 0 depth replacement

                    else if i > depth then
                        Var (i - 1)

                    else
                        Var i

                Global g ->
                    Global g

                Sort l ->
                    Sort l

                Pi q n dom cod ->
                    Pi q n (go depth dom) (go (depth + 1) cod)

                Lam q n ty b ->
                    Lam q n (go depth ty) (go (depth + 1) b)

                App f a ->
                    App (go depth f) (go depth a)

                Let n ty val b ->
                    Let n (go depth ty) (go depth val) (go (depth + 1) b)

                Rec r ->
                    Rec
                        { indName = r.indName
                        , motiveLevel = r.motiveLevel
                        , params = List.map (go depth) r.params
                        , motive = go depth r.motive
                        , minors = List.map (go depth) r.minors
                        , indices = List.map (go depth) r.indices
                        , major = go depth r.major
                        }
    in
    go 0 body


lookupAssoc : k -> List ( k, v ) -> Maybe v
lookupAssoc k xs =
    case xs of
        [] ->
            Nothing

        ( key, val ) :: rest ->
            if key == k then
                Just val

            else
                lookupAssoc k rest


listGet : Int -> List a -> Maybe a
listGet idx xs =
    if idx < 0 then
        Nothing

    else
        case ( idx, xs ) of
            ( 0, x :: _ ) ->
                Just x

            ( n, _ :: rest ) ->
                listGet (n - 1) rest

            _ ->
                Nothing


traverseResult : (a -> Result e b) -> List a -> Result e (List b)
traverseResult f xs =
    List.foldr (\x acc -> Result.map2 (::) (f x) acc) (Ok []) xs


sequenceMaybes : List (Maybe a) -> Maybe (List a)
sequenceMaybes xs =
    List.foldr (\x acc -> Maybe.map2 (::) x acc) (Just []) xs

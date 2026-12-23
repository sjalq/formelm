module FormElm.Elab exposing
    ( ElabCtx
    , emptyElabCtx
    , extendElabCtx
    , elabTerm
    , elabTermWithExpected
    , elabIndexedType
    , instantiateTypes
    , inferCoreInElabCtx
    , shiftCore
    , substCore0
    , formatCoreTerm
    , formatGoal
    , recordIndName
    , recordCtorName
    )

{-| Bidirectional surface-to-Core elaborator (`Surface.STerm` -> `Kernel.Term`).

Handles:
  - Name resolution to de Bruijn indices / verified globals
  - Automatic insertion of omitted leading `(0 a : Type 0)` implicit type
    arguments on polymorphic globals and constructors
  - Surface sugars: `[]` -> `Nil`, `h :: t` -> `Cons h t`, `(x, y)` -> `MkPair x y`,
    `lhs == rhs` -> `Eq <inferredTy> lhs rhs`, `P /\ Q` -> `And P Q`,
    `P \/ Q` -> `Or P Q`, `{ f = e }` / `r.f` / `{ r | f = e }` -> interned records
  - `?hole` interactive goal inspection (returns rich formatted context + goal)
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


{-| Injective canonical inductive name for a closed record shape with sorted field names.
Uses length-prefixed segments so `{ a, b_c }` and `{ a_b, c }` can NEVER collide.
-}
recordIndName : List String -> String
recordIndName sortedFields =
    "$Rec:"
        ++ String.fromInt (List.length sortedFields)
        ++ ":"
        ++ String.concat (List.map (\f -> String.fromInt (String.length f) ++ "#" ++ f) sortedFields)


{-| Injective canonical constructor name for a closed record shape with sorted field names. -}
recordCtorName : List String -> String
recordCtorName sortedFields =
    "$MkRec:"
        ++ String.fromInt (List.length sortedFields)
        ++ ":"
        ++ String.concat (List.map (\f -> String.fromInt (String.length f) ++ "#" ++ f) sortedFields)


elabTerm : K.VerifiedEnv -> ElabCtx -> STerm -> Result String Term
elabTerm env ctx sterm =
    elabTermWithExpected env ctx Nothing sterm


elabTermWithExpected : K.VerifiedEnv -> ElabCtx -> Maybe Term -> STerm -> Result String Term
elabTermWithExpected env ctx maybeExpected sterm =
    case sterm of
        SHole holeName ->
            Err
                ("Hole ?"
                    ++ holeName
                    ++ ":\n"
                    ++ formatGoal ctx (Maybe.withDefault (Global "<unknown goal>") maybeExpected)
                )

        SSort lvl ->
            Ok (Sort lvl)

        SVar "_" ->
            Err "An underscore discards its argument. Give it a name to use it here."

        SVar name ->
            case findLocal name ctx of
                Just idx ->
                    Ok (Var idx)

                Nothing ->
                    let
                        coreName =
                            mapSurfaceGlobal env name
                    in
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

        SFunction names body ->
            case maybeExpected of
                Just ty ->
                    elabFunction env ctx names ty body

                Nothing ->
                    Err "A function with untyped arguments needs a signature. Add a type annotation or write a typed lambda."

        SLam q name ty body ->
            elabTerm env ctx ty
                |> Result.andThen
                    (\cTy ->
                        let
                            expectedBody =
                                case maybeExpected of
                                    Just (Pi _ _ _ codomain) ->
                                        Just codomain

                                    _ ->
                                        Nothing
                        in
                        elabTermWithExpected env (extendElabCtx name q cTy ctx) expectedBody body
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

        SAnd p q ->
            Result.map2
                (\cp cq -> App (App (Global "And") cp) cq)
                (elabTerm env ctx p)
                (elabTerm env ctx q)

        SOr p q ->
            Result.map2
                (\cp cq -> App (App (Global "Or") cp) cq)
                (elabTerm env ctx p)
                (elabTerm env ctx q)

        SRecord rawFields ->
            let
                sorted =
                    List.sortBy Tuple.first rawFields

                fieldNames =
                    List.map Tuple.first sorted

                indName =
                    recordIndName fieldNames

                ctorName =
                    recordCtorName fieldNames
            in
            if hasDuplicateStrings fieldNames then
                Err ("Duplicate field name in record literal '{" ++ String.join ", " fieldNames ++ "}'")

            else
                case K.lookupInd indName env of
                    Nothing ->
                        Err ("Unknown record shape '{" ++ String.join ", " fieldNames ++ "}' (not interned in module)")

                    Just _ ->
                        traverseResult (\( _, v ) -> elabTerm env ctx v) sorted
                            |> Result.andThen
                                (\cVals ->
                                    traverseResult (inferCoreInElabCtx env ctx) cVals
                                        |> Result.map
                                            (\cTys ->
                                                List.foldl (\a f -> App f a) (Global ctorName) (cTys ++ cVals)
                                            )
                                )

        SFieldAccess recExpr fieldName ->
            elabTerm env ctx recExpr
                |> Result.andThen
                    (\cRec ->
                        inferCoreInElabCtx env ctx cRec
                            |> Result.andThen
                                (\rawRecTy ->
                                    let
                                        recTy =
                                            unfoldTypeAlias env rawRecTy

                                        ( head, paramTys ) =
                                            unrollCoreApp recTy
                                    in
                                    case head of
                                        Global indName ->
                                            case K.lookupInd indName env of
                                                Just indDecl ->
                                                    case indDecl.ctors of
                                                        [ ctor ] ->
                                                            case findFieldIndex fieldName ctor.args of
                                                                Nothing ->
                                                                    Err ("Record '" ++ indName ++ "' has no field '" ++ fieldName ++ "'")

                                                                Just fIdx ->
                                                                    case listGet fIdx paramTys of
                                                                        Nothing ->
                                                                            Err ("Missing type argument for field '" ++ fieldName ++ "'")

                                                                        Just fieldTy ->
                                                                            let
                                                                                numF =
                                                                                    List.length ctor.args

                                                                                minor =
                                                                                    List.indexedMap
                                                                                        (\i ( _, fn, _ ) ->
                                                                                            let
                                                                                                ft =
                                                                                                    listGet i paramTys |> Maybe.withDefault (Sort (LType 0))
                                                                                            in
                                                                                            ( QMany, fn, shiftCore 0 i ft )
                                                                                        )
                                                                                        ctor.args
                                                                                        |> List.foldr
                                                                                            (\( q, n, t ) acc -> Lam q n t acc)
                                                                                            (Var (numF - 1 - fIdx))
                                                                            in
                                                                            Ok
                                                                                (Rec
                                                                                    { indName = indName
                                                                                    , motiveLevel = LType 0
                                                                                    , params = paramTys
                                                                                    , motive = Lam QMany "_r" recTy (shiftCore 0 1 fieldTy)
                                                                                    , minors = [ minor ]
                                                                                    , indices = []
                                                                                    , major = cRec
                                                                                    }
                                                                                )

                                                        _ ->
                                                            Err ("Type '" ++ indName ++ "' is not a record")

                                                Nothing ->
                                                    Err ("Field access '." ++ fieldName ++ "' on non-record type '" ++ indName ++ "'")

                                        _ ->
                                            Err ("Field access '." ++ fieldName ++ "' on non-record expression")
                                )
                    )

        SRecordUpdate recExpr updates ->
            elabTerm env ctx recExpr
                |> Result.andThen
                    (\cRec ->
                        inferCoreInElabCtx env ctx cRec
                            |> Result.andThen
                                (\rawRecTy ->
                                    let
                                        recTy =
                                            unfoldTypeAlias env rawRecTy

                                        ( head, paramTys ) =
                                            unrollCoreApp recTy
                                    in
                                    case head of
                                        Global indName ->
                                            case K.lookupInd indName env of
                                                Just indDecl ->
                                                    case indDecl.ctors of
                                                        [ ctor ] ->
                                                            let
                                                                updateNames =
                                                                    List.map Tuple.first updates

                                                                validFieldNames =
                                                                    List.map (\( _, fn, _ ) -> fn) ctor.args

                                                                unknownField =
                                                                    List.filter (\u -> not (List.member u validFieldNames)) updateNames
                                                                        |> List.head
                                                            in
                                                            if hasDuplicateStrings updateNames then
                                                                Err "Duplicate field name in record update"

                                                            else
                                                                case unknownField of
                                                                    Just badField ->
                                                                        Err ("Record '" ++ indName ++ "' has no field '" ++ badField ++ "'")

                                                                    Nothing ->
                                                                        traverseResult (\( fn, sv ) -> elabTerm env ctx sv |> Result.map (\cv -> ( fn, cv ))) updates
                                                                            |> Result.map
                                                                                (\cUpdates ->
                                                                                    let
                                                                                        numF =
                                                                                            List.length ctor.args

                                                                                        rebuiltArgs =
                                                                                            List.indexedMap
                                                                                                (\i ( _, fn, _ ) ->
                                                                                                    case lookupAssoc fn cUpdates of
                                                                                                        Just newVal ->
                                                                                                            shiftCore 0 numF newVal

                                                                                                        Nothing ->
                                                                                                            Var (numF - 1 - i)
                                                                                                )
                                                                                                ctor.args

                                                                                        shiftedParams =
                                                                                            List.map (shiftCore 0 numF) paramTys

                                                                                        rebuilt =
                                                                                            List.foldl (\a f -> App f a) (Global ctor.name) (shiftedParams ++ rebuiltArgs)

                                                                                        minor =
                                                                                            List.indexedMap
                                                                                                (\i ( _, fn, _ ) ->
                                                                                                    let
                                                                                                        ft =
                                                                                                            listGet i paramTys |> Maybe.withDefault (Sort (LType 0))
                                                                                                    in
                                                                                                    ( QMany, fn, shiftCore 0 i ft )
                                                                                                )
                                                                                                ctor.args
                                                                                                |> List.foldr
                                                                                                    (\( q, n, t ) acc -> Lam q n t acc)
                                                                                                    rebuilt
                                                                                    in
                                                                                    Rec
                                                                                        { indName = indName
                                                                                        , motiveLevel = LType 0
                                                                                        , params = paramTys
                                                                                        , motive = Lam QMany "_r" recTy (shiftCore 0 1 recTy)
                                                                                        , minors = [ minor ]
                                                                                        , indices = []
                                                                                        , major = cRec
                                                                                        }
                                                                                )

                                                        _ ->
                                                            Err ("Type '" ++ indName ++ "' is not a record")

                                                Nothing ->
                                                    Err ("Record update on unknown type '" ++ indName ++ "'")

                                        _ ->
                                            Err "Record update on non-record expression"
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
                            inferCoreInElabCtx env ctx (Var idx)
                                |> Result.andThen (\ty -> elabArguments env ctx (Var idx) ty args)

                        Nothing ->
                            elabGlobalApp env ctx maybeExpected (mapSurfaceGlobal env fnName) args

                _ ->
                    elabTerm env ctx head
                        |> Result.andThen
                            (\cHead ->
                                traverseResult (elabTerm env ctx) args
                                    |> Result.map (\cArgs -> List.foldl (\a f -> App f a) cHead cArgs)
                            )


{-| A signature has already bound its dependencies to de Bruijn indices.
Read domains and quantities from it in order, so equation names are free to
differ from the names in the signature without capturing a type variable.
-}
elabFunction : K.VerifiedEnv -> ElabCtx -> List String -> Term -> STerm -> Result String Term
elabFunction env ctx names ty body =
    case names of
        [] ->
            elabTermWithExpected env ctx (Just ty) body

        name :: rest ->
            case ty of
                Pi q _ domain codomain ->
                    elabFunction env (extendElabCtx name q domain ctx) rest codomain body
                        |> Result.map (Lam q name domain)

                _ ->
                    Err ("Unexpected argument '" ++ name ++ "'. The signature has no more arrows.")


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


elabGlobalApp : K.VerifiedEnv -> ElabCtx -> Maybe Term -> String -> List STerm -> Result String Term
elabGlobalApp env ctx maybeExpected gName sArgs =
    case ( gName, sArgs ) of
        ( "Quot", [ sA, sR ] ) ->
            Result.map2 QuotType (elabTerm env ctx sA) (elabTerm env ctx sR)

        ( "QuotMk", [ sA, sR, sX ] ) ->
            Result.map3 QuotMk (elabTerm env ctx sA) (elabTerm env ctx sR) (elabTerm env ctx sX)

        ( "QuotLift", [ sA, sR, sB, sF, sH, sQ ] ) ->
            elabTerm env ctx sA
                |> Result.andThen
                    (\cA ->
                        elabTerm env ctx sR
                            |> Result.andThen
                                (\cR ->
                                    elabTerm env ctx sB
                                        |> Result.andThen
                                            (\cB ->
                                                elabTerm env ctx sF
                                                    |> Result.andThen
                                                        (\cF ->
                                                            elabTerm env ctx sH
                                                                |> Result.andThen
                                                                    (\cH ->
                                                                        elabTerm env ctx sQ
                                                                            |> Result.map (\cQ -> QuotLift cA cR cB cF cH cQ)
                                                                    )
                                                        )
                                            )
                                )
                    )

        ( "QuotSound", [ sA, sR, sX, sY, sRxy ] ) ->
            elabTerm env ctx sA
                |> Result.andThen
                    (\cA ->
                        elabTerm env ctx sR
                            |> Result.andThen
                                (\cR ->
                                    elabTerm env ctx sX
                                        |> Result.andThen
                                            (\cX ->
                                                elabTerm env ctx sY
                                                    |> Result.andThen
                                                        (\cY ->
                                                            elabTerm env ctx sRxy
                                                                |> Result.map (\cRxy -> QuotSound cA cR cX cY cRxy)
                                                        )
                                            )
                                )
                    )

        _ ->
            elabNormalGlobalApp env ctx maybeExpected gName sArgs


elabNormalGlobalApp : K.VerifiedEnv -> ElabCtx -> Maybe Term -> String -> List STerm -> Result String Term
elabNormalGlobalApp env ctx maybeExpected gName sArgs =
    case lookupGlobalCoreType env gName of
        Nothing ->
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
                elabArguments env ctx (Global gName) gTy sArgs

            else
                let
                    ( paramDomTys, retTemplate ) =
                        peelPiDomains (List.length sArgs) bodyTy

                    inferredFromExpected =
                        case maybeExpected of
                            Just expTy ->
                                unifyTypeArgs numImplicits (List.length sArgs) retTemplate expTy []

                            Nothing ->
                                []

                    pass1 =
                        List.foldl
                            (\( sArg, ( prior, domTemplate ) ) acc ->
                                if isAmbiguousEmpty sArg then
                                    acc

                                else
                                    case elabTerm env ctx sArg |> Result.andThen (inferCoreInElabCtx env ctx) of
                                        Ok argTy ->
                                            unifyTypeArgs numImplicits prior domTemplate argTy acc

                                        Err _ ->
                                            acc
                            )
                            inferredFromExpected
                            (List.map2 Tuple.pair sArgs paramDomTys)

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
                            applyImplicit arg fnTy =
                                case fnTy of
                                    Pi _ _ _ cod ->
                                        substCore0 arg cod

                                    _ ->
                                        fnTy

                            fn =
                                List.foldl (\arg acc -> App acc arg) (Global gName) implTerms
                        in
                        elabArguments env ctx fn (List.foldl applyImplicit gTy implTerms) sArgs

                    Nothing ->
                        traverseResult (elabTerm env ctx) sArgs
                            |> Result.map (\cArgs -> List.foldl (\a f -> App f a) (Global gName) cArgs)


{-| Use each checked argument to specialize the remaining signature. This
also gives a lambda, [] or Nothing its expected type at the call site.
-}
elabArguments : K.VerifiedEnv -> ElabCtx -> Term -> Term -> List STerm -> Result String Term
elabArguments env ctx fn ty args =
    case args of
        [] ->
            Ok fn

        arg :: rest ->
            case ty of
                Pi _ _ dom cod ->
                    elabTermWithExpected env ctx (Just dom) arg
                        |> Result.andThen
                            (\value ->
                                elabArguments env ctx (App fn value) (substCore0 value cod) rest
                            )

                _ ->
                    traverseResult (elabTerm env ctx) args
                        |> Result.map (\values -> List.foldl (\a f -> App f a) fn values)


maybeInsertImplicitForNullary : K.VerifiedEnv -> ElabCtx -> String -> Term -> Result String Term
maybeInsertImplicitForNullary env _ gName expTy =
    case lookupGlobalCoreType env gName of
        Nothing ->
            Ok (Global gName)

        Just gTy ->
            Ok (instantiateTypes gName gTy expTy |> Maybe.withDefault (Global gName))


{-| Match the actual function type against the checked declaration. This
also handles imported definitions whose Elm interface renamed its type
variables, and functions passed as values.
-}
instantiateTypes : String -> Term -> Term -> Maybe Term
instantiateTypes name signature actual =
    let
        ( parameters, template ) =
            peelLeadingTypeImplicits signature

        count =
            List.length parameters

        inferred =
            unifyTypeArgs count 0 template actual []
    in
    List.range 0 (count - 1)
        |> List.map (\k -> lookupAssoc k inferred)
        |> sequenceMaybes
        |> Maybe.map (List.foldl (\arg fn -> App fn arg) (Global name))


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


inferCoreInElabCtx : K.VerifiedEnv -> ElabCtx -> Term -> Result String Term
inferCoreInElabCtx env ctx term =
    case term of
        Var idx ->
            case listGet idx ctx of
                Just ( _, _, ty ) ->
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
            let
                applied =
                    List.foldl (\a f -> App f a) r.motive (r.indices ++ [ r.major ])
            in
            Ok (betaReduceHead applied)

        QuotType _ _ ->
            Ok (Sort (LType 0))

        QuotMk a r _ ->
            Ok (QuotType a r)

        QuotLift _ _ b _ _ _ ->
            Ok b

        QuotSound a r x y _ ->
            Ok (App (App (App (Global "Eq") (QuotType a r)) (QuotMk a r x)) (QuotMk a r y))


betaReduceHead : Term -> Term
betaReduceHead term =
    case term of
        App fn arg ->
            case betaReduceHead fn of
                Lam _ _ _ body ->
                    betaReduceHead (substCore0 arg body)

                other ->
                    App other arg

        _ ->
            term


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



-- ====== GOAL & TERM PRETTY-PRINTER (FOR ?HOLE) ======


formatGoal : ElabCtx -> Term -> String
formatGoal ctx goalTy =
    let
        ctxRev =
            List.reverse ctx

        hypLines =
            List.indexedMap
                (\i ( name, q, ty ) ->
                    let
                        prefix =
                            if q == QZero then
                                "  (0 " ++ name ++ " : "

                            else
                                "  " ++ name ++ " : "

                        suffix =
                            if q == QZero then
                                ")"

                            else
                                ""

                        subCtx =
                            List.drop (List.length ctx - i) ctx
                    in
                    prefix ++ formatCoreTerm subCtx ty ++ suffix
                )
                ctxRev

        sep =
            "  ----------------------------------------"

        goalLine =
            "  |- " ++ formatCoreTerm ctx goalTy
    in
    String.join "\n" (hypLines ++ [ sep, goalLine ])


formatCoreTerm : ElabCtx -> Term -> String
formatCoreTerm ctx term =
    case term of
        Var idx ->
            case listGet idx ctx of
                Just ( n, _, _ ) ->
                    n

                Nothing ->
                    "#" ++ String.fromInt idx

        Global g ->
            g

        Sort LProp ->
            "Prop"

        Sort (LType 0) ->
            "Type"

        Sort (LType n) ->
            "Type " ++ String.fromInt n

        Pi q n dom cod ->
            let
                domStr =
                    formatCoreTerm ctx dom

                codStr =
                    formatCoreTerm (extendElabCtx n q dom ctx) cod
            in
            if n == "_" then
                "(" ++ domStr ++ " -> " ++ codStr ++ ")"

            else if q == QZero then
                "(0 " ++ n ++ " : " ++ domStr ++ ") -> " ++ codStr

            else if q == QOne then
                "(1 " ++ n ++ " : " ++ domStr ++ ") -> " ++ codStr

            else
                "(" ++ n ++ " : " ++ domStr ++ ") -> " ++ codStr

        Lam q n ty body ->
            let
                tyStr =
                    formatCoreTerm ctx ty

                bodyStr =
                    formatCoreTerm (extendElabCtx n q ty ctx) body
            in
            "\\(" ++ n ++ " : " ++ tyStr ++ ") -> " ++ bodyStr

        App (App (App (Global "Eq") _) lhs) rhs ->
            "(" ++ formatCoreTerm ctx lhs ++ " == " ++ formatCoreTerm ctx rhs ++ ")"

        App (App (Global "And") p) q ->
            "(" ++ formatCoreTerm ctx p ++ " /\\ " ++ formatCoreTerm ctx q ++ ")"

        App (App (Global "Or") p) q ->
            "(" ++ formatCoreTerm ctx p ++ " \\/ " ++ formatCoreTerm ctx q ++ ")"

        App f a ->
            "(" ++ formatCoreTerm ctx f ++ " " ++ formatCoreTerm ctx a ++ ")"

        Let n _ val body ->
            "let " ++ n ++ " = " ++ formatCoreTerm ctx val ++ " in " ++ formatCoreTerm (extendElabCtx n QMany (Sort (LType 0)) ctx) body

        Rec r ->
            r.indName ++ ".rec(" ++ formatCoreTerm ctx r.major ++ ")"

        QuotType a r ->
            "(Quot " ++ formatCoreTerm ctx a ++ " " ++ formatCoreTerm ctx r ++ ")"

        QuotMk _ _ x ->
            "(QuotMk " ++ formatCoreTerm ctx x ++ ")"

        QuotLift _ _ _ f _ q ->
            "(QuotLift " ++ formatCoreTerm ctx f ++ " " ++ formatCoreTerm ctx q ++ ")"

        QuotSound _ _ x y _ ->
            "(QuotSound " ++ formatCoreTerm ctx x ++ " " ++ formatCoreTerm ctx y ++ ")"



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


peelPiDomains : Int -> Term -> ( List ( Int, Term ), Term )
peelPiDomains n ty =
    let
        go k depth t acc =
            if k <= 0 then
                ( List.reverse acc, t )

            else
                case t of
                    Pi _ _ dom cod ->
                        go (k - 1) (depth + 1) cod (( depth, dom ) :: acc)

                    _ ->
                        ( List.reverse acc, t )
    in
    go n 0 ty []


{-| The template may mention earlier arguments of a partially applied
function. Only variables in its initial type telescope are implicit. When
matching under further binders a solution cannot depend on those binders.
-}
unifyTypeArgs : Int -> Int -> Term -> Term -> List ( Int, Term ) -> List ( Int, Term )
unifyTypeArgs count prior =
    let
        match depth template actual acc =
            case ( template, actual ) of
                ( Var idx, _ ) ->
                    let
                        pos =
                            count - 1 - (idx - prior - depth)
                    in
                    if pos < 0 || pos >= count || lookupAssoc pos acc /= Nothing then
                        acc

                    else if List.any (\i -> K.occursVar i actual) (List.range 0 (depth - 1)) then
                        acc

                    else
                        ( pos, shiftCore 0 -depth actual ) :: acc

                ( App f1 a1, App f2 a2 ) ->
                    match depth a1 a2 (match depth f1 f2 acc)

                ( Pi q1 _ d1 c1, Pi q2 _ d2 c2 ) ->
                    if q1 == q2 then
                        match (depth + 1) c1 c2 (match depth d1 d2 acc)

                    else
                        acc

                _ ->
                    acc
    in
    match 0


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


mapSurfaceGlobal : K.VerifiedEnv -> String -> String
mapSurfaceGlobal env name =
    case name of
        "Never" ->
            "Empty"

        "()" ->
            "TT"

        "not" ->
            "notBool"

        "identity" ->
            defaultImport env name

        "always" ->
            defaultImport env name

        other ->
            other


defaultImport : K.VerifiedEnv -> String -> String
defaultImport env name =
    case K.lookupDef name env of
        Just _ ->
            name

        Nothing ->
            "Basics." ++ name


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


unrollCoreApp : Term -> ( Term, List Term )
unrollCoreApp t =
    let
        go curr acc =
            case curr of
                App f a ->
                    go f (a :: acc)

                _ ->
                    ( curr, acc )
    in
    go t []


unfoldTypeAlias : K.VerifiedEnv -> Term -> Term
unfoldTypeAlias env ty =
    let
        ( head, args ) =
            unrollCoreApp ty
    in
    case head of
        Global name ->
            case K.lookupDef name env of
                Just def ->
                    if def.transparent then
                        betaReduceHead (List.foldl (\a f -> App f a) def.body args)

                    else
                        ty

                Nothing ->
                    ty

        _ ->
            ty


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


findFieldIndex : String -> List ( Quantity, String, Term ) -> Maybe Int
findFieldIndex target args =
    let
        go rem i =
            case rem of
                [] ->
                    Nothing

                ( _, n, _ ) :: rest ->
                    if n == target then
                        Just i

                    else
                        go rest (i + 1)
    in
    go args 0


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

            QuotType a r ->
                QuotType (shiftCore cutoff delta a) (shiftCore cutoff delta r)

            QuotMk a r x ->
                QuotMk (shiftCore cutoff delta a) (shiftCore cutoff delta r) (shiftCore cutoff delta x)

            QuotLift a r b f h q ->
                QuotLift
                    (shiftCore cutoff delta a)
                    (shiftCore cutoff delta r)
                    (shiftCore cutoff delta b)
                    (shiftCore cutoff delta f)
                    (shiftCore cutoff delta h)
                    (shiftCore cutoff delta q)

            QuotSound a r x y rxy ->
                QuotSound
                    (shiftCore cutoff delta a)
                    (shiftCore cutoff delta r)
                    (shiftCore cutoff delta x)
                    (shiftCore cutoff delta y)
                    (shiftCore cutoff delta rxy)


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

                QuotType a r ->
                    QuotType (go depth a) (go depth r)

                QuotMk a r x ->
                    QuotMk (go depth a) (go depth r) (go depth x)

                QuotLift a r b f h q ->
                    QuotLift (go depth a) (go depth r) (go depth b) (go depth f) (go depth h) (go depth q)

                QuotSound a r x y rxy ->
                    QuotSound (go depth a) (go depth r) (go depth x) (go depth y) (go depth rxy)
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
    List.foldr (\m acc -> Maybe.map2 (::) m acc) (Just []) xs


hasDuplicateStrings : List String -> Bool
hasDuplicateStrings xs =
    let
        go rem seen =
            case rem of
                [] ->
                    False

                s :: rest ->
                    if List.member s seen then
                        True

                    else
                        go rest (s :: seen)
    in
    go xs []

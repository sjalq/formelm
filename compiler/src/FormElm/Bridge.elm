module FormElm.Bridge exposing
    ( Certification(..)
    , UncertifiedReason(..)
    , BridgeResult
    , liftModule
    , liftWithIndexed
    , liftCanType
    , certificationToString
    )

{-| Checked lifting from Eco's typed canonical Elm AST (`Can.Module` +
`annotations` + `nodeTypes`) into `FormElm.Kernel` declarations.

Phase 2 upgrades:
  - Closed record interning (`$Rec_<n>_<f1>_...` inductives), `Can.Record`,
    `Can.Access`, `Can.Accessor`, simultaneous `Can.Update`, `Can.PRecord`
  - Total ordered pattern-matrix compiler (`compileMatrix`) with exact Elm
    left-to-right, top-to-bottom semantics and ZERO silent fallthrough on
    unsupported patterns (handles multi-column tuple `case (a, b) of ...`)
  - `Basics.and` (`&&`), `Basics.or` (`||`), `Basics.not` (`not`) lifting
  - `scrutName` shadowing in self-recursive minors & preserved IH quantities

-}

import Compiler.Core.Annotation as A
import Compiler.Core.Name exposing (Name)
import Compiler.Elm.ModuleName as ModuleName
import Compiler.IR.Canonical as Can
import Data.Map
import Dict exposing (Dict)
import FormElm.Elab as Elab
import FormElm.Kernel as K exposing (Level(..), Quantity(..), Term(..))
import Set exposing (Set)


type UncertifiedReason
    = NonPositiveType String
    | MutualRecursion
    | NonStructuralRecursion
    | UsesDebug String
    | UsesUncertified String
    | UnsupportedConstruct String
    | KernelRejected K.KernelError


type Certification
    = CertifiedTotal
    | Uncertified UncertifiedReason


type alias BridgeResult =
    { env : K.VerifiedEnv
    , certifications : Dict String Certification
    , defParamVars : Dict String (List String)
    }


certificationToString : Certification -> String
certificationToString cert =
    case cert of
        CertifiedTotal ->
            "CertifiedTotal"

        Uncertified reason ->
            "Uncertified (" ++ reasonToString reason ++ ")"


reasonToString : UncertifiedReason -> String
reasonToString reason =
    case reason of
        NonPositiveType msg ->
            "non-positive datatype: " ++ msg

        MutualRecursion ->
            "mutual recursion"

        NonStructuralRecursion ->
            "non-structural recursion"

        UsesDebug name ->
            "uses Debug." ++ name

        UsesUncertified name ->
            "references uncertified '" ++ name ++ "'"

        UnsupportedConstruct msg ->
            "unsupported construct: " ++ msg

        KernelRejected err ->
            K.errorToString err


{-| Lifts all closed record shapes, custom types, and top-level definitions of
`canMod` into `env0`. Every accepted declaration is independently verified by
`FormElm.Kernel`.
-}
liftModule :
    K.VerifiedEnv
    -> Can.Module
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> BridgeResult
liftModule =
    liftWithIndexed []


liftWithIndexed :
    List Name
    -> K.VerifiedEnv
    -> Can.Module
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> BridgeResult
liftWithIndexed indexed env0 (Can.Module modData) annotations nodeTypes =
    let
        -- 0. Intern every closed record shape referenced in the module
        envWithRecords =
            internModuleRecords env0 modData.unions modData.aliases annotations nodeTypes

        -- 1. Lift custom types in dependency order
        unionNames =
            topoSortUnions modData.unions

        ( envAfterUnions, unionCerts ) =
            List.foldl
                (\uName ( accEnv, accCerts ) ->
                    case Dict.get uName modData.unions of
                        Nothing ->
                            ( accEnv, accCerts )

                        Just union ->
                            case K.lookupInd uName accEnv of
                                Just existingInd ->
                                    if List.member uName indexed && unionMatchesErasure union existingInd then
                                        ( accEnv, accCerts )

                                    else if uName == "Nat" && matchesBuiltinNat modData.name union then
                                        ( accEnv, Dict.insert uName CertifiedTotal accCerts )

                                    else
                                        ( accEnv, Dict.insert uName (Uncertified (UnsupportedConstruct ("type '" ++ uName ++ "' collides with FormElm builtin"))) accCerts )

                                Nothing ->
                                    case liftUnion accEnv uName union of
                                        Err reason ->
                                            ( accEnv, Dict.insert uName (Uncertified reason) accCerts )

                                        Ok indDecl ->
                                            case K.checkInductive accEnv indDecl of
                                                Ok nextEnv ->
                                                    ( nextEnv, Dict.insert uName CertifiedTotal accCerts )

                                                Err err ->
                                                    ( accEnv, Dict.insert uName (Uncertified (NonPositiveType (K.errorToString err))) accCerts )
                )
                ( envWithRecords, Dict.empty )
                unionNames

        -- 1.5. Register closed `type alias` definitions as transparent Core type defs
        ( envAfterAliases, typeCerts ) =
            liftAliases envAfterUnions unionCerts modData.aliases

        -- 2. Lift top-level decls in source/canonical order
        ( finalEnv, finalCerts, paramVarsMap ) =
            liftDecls modData.decls annotations nodeTypes envAfterAliases typeCerts Dict.empty
    in
    { env = finalEnv
    , certifications = finalCerts
    , defParamVars = paramVarsMap
    }



-- ====== CLOSED RECORD INTERNING ======


internModuleRecords :
    K.VerifiedEnv
    -> Dict Name Can.Union
    -> Dict Name Can.Alias
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> K.VerifiedEnv
internModuleRecords env0 unions aliases annotations nodeTypes =
    let
        unionTypes =
            Dict.values unions
                |> List.concatMap (\(Can.Union u) -> List.concatMap (\(Can.Ctor c) -> c.args) u.alts)

        aliasTypes =
            Dict.values aliases
                |> List.map (\(Can.Alias _ t) -> t)

        annTypes =
            Dict.values annotations
                |> List.map (\(Can.Forall _ t) -> t)

        allTypes =
            unionTypes ++ aliasTypes ++ annTypes ++ Dict.values nodeTypes

        shapes =
            List.foldl collectRecordShapes Dict.empty allTypes
    in
    Dict.foldl
        (\indName sortedFields accEnv ->
            if K.lookupInd indName accEnv /= Nothing then
                accEnv

            else
                case K.checkInductive accEnv (buildRecordIndDecl sortedFields) of
                    Ok nextEnv ->
                        nextEnv

                    Err _ ->
                        accEnv
        )
        env0
        shapes


collectRecordShapes : Can.Type Name -> Dict String (List String) -> Dict String (List String)
collectRecordShapes ty acc =
    case ty of
        Can.TRecord fields Nothing ->
            let
                sortedFields =
                    Dict.keys fields |> List.sort

                indName =
                    Elab.recordIndName sortedFields

                acc1 =
                    Dict.insert indName sortedFields acc
            in
            Dict.values fields
                |> List.foldl (\(Can.FieldType _ ft) a -> collectRecordShapes ft a) acc1

        Can.TRecord fields (Just _) ->
            Dict.values fields
                |> List.foldl (\(Can.FieldType _ ft) a -> collectRecordShapes ft a) acc

        Can.TLambda _ a b ->
            collectRecordShapes b (collectRecordShapes a acc)

        Can.TType _ _ args ->
            List.foldl collectRecordShapes acc args

        Can.TTuple a b maybeC ->
            let
                acc1 =
                    collectRecordShapes b (collectRecordShapes a acc)
            in
            case maybeC of
                Just c ->
                    collectRecordShapes c acc1

                Nothing ->
                    acc1

        Can.TAlias _ _ args (Can.Filled inner) ->
            let
                acc1 =
                    List.foldl (\( _, t ) a -> collectRecordShapes t a) acc args
            in
            collectRecordShapes inner acc1

        Can.TAlias _ _ args (Can.Holey inner) ->
            let
                acc1 =
                    List.foldl (\( _, t ) a -> collectRecordShapes t a) acc args
            in
            collectRecordShapes inner acc1

        _ ->
            acc


buildRecordIndDecl : List String -> K.IndDecl
buildRecordIndDecl sortedFields =
    let
        n =
            List.length sortedFields

        params =
            List.indexedMap (\i f -> ( QZero, "t_" ++ f ++ "_" ++ String.fromInt i, Sort (LType 0) )) sortedFields

        ctorArgs =
            List.indexedMap
                (\i f ->
                    -- Inside ctor args, param `i` (0-based from left) is at de Bruijn index `i + (n - 1 - i) = n - 1`!
                    ( QMany, f, Var (n - 1) )
                )
                sortedFields
    in
    { name = Elab.recordIndName sortedFields
    , params = params
    , indices = []
    , resultLevel = LType 0
    , ctors =
        [ { name = Elab.recordCtorName sortedFields
          , args = ctorArgs
          , indexArgs = []
          }
        ]
    }



-- ====== UNION LIFTING ======


topoSortUnions : Dict Name Can.Union -> List Name
topoSortUnions unions =
    let
        names =
            Dict.keys unions

        depsOf uName =
            case Dict.get uName unions of
                Nothing ->
                    []

                Just (Can.Union u) ->
                    List.concatMap (\(Can.Ctor c) -> List.concatMap typeRefs c.args) u.alts
                        |> List.filter (\n -> n /= uName && Dict.member n unions)

        visit name ( visited, acc ) =
            if Set.member name visited then
                ( visited, acc )

            else
                let
                    ( v1, a1 ) =
                        List.foldl visit ( Set.insert name visited, acc ) (depsOf name)
                in
                ( v1, name :: a1 )

        ( _, revOrder ) =
            List.foldl visit ( Set.empty, [] ) names
    in
    List.reverse revOrder


typeRefs : Can.Type Name -> List Name
typeRefs ty =
    case ty of
        Can.TLambda _ a b ->
            typeRefs a ++ typeRefs b

        Can.TVar _ ->
            []

        Can.TType _ name args ->
            name :: List.concatMap typeRefs args

        Can.TTuple a b maybeC ->
            typeRefs a ++ typeRefs b ++ (maybeC |> Maybe.map typeRefs |> Maybe.withDefault [])

        Can.TRecord fields _ ->
            Dict.values fields |> List.concatMap (\(Can.FieldType _ ft) -> typeRefs ft)

        Can.TAlias _ _ _ (Can.Filled t) ->
            typeRefs t

        Can.TAlias _ _ _ (Can.Holey t) ->
            typeRefs t

        _ ->
            []


liftUnion : K.VerifiedEnv -> Name -> Can.Union -> Result UncertifiedReason K.IndDecl
liftUnion env uName (Can.Union u) =
    let
        params =
            List.map (\v -> ( QZero, v, Sort (LType 0) )) u.vars

        liftCtor (Can.Ctor c) =
            let
                liftArgs args idx acc =
                    case args of
                        [] ->
                            Ok (List.reverse acc)

                        argTy :: rest ->
                            let
                                varEnv =
                                    List.repeat idx "_" ++ List.map (\v -> "$tv_" ++ v) (List.reverse u.vars)
                            in
                            liftCanTypeWithSelf env uName varEnv argTy
                                |> Result.andThen
                                    (\coreTy ->
                                        liftArgs rest (idx + 1) (( QMany, "x" ++ String.fromInt idx, coreTy ) :: acc)
                                    )
            in
            liftArgs c.args 0 []
                |> Result.map (\coreArgs -> { name = c.name, args = coreArgs, indexArgs = [] })
    in
    traverseResult liftCtor u.alts
        |> Result.map
            (\coreCtors ->
                { name = uName
                , params = params
                , indices = []
                , resultLevel = LType 0
                , ctors = coreCtors
                }
            )



liftAliases : K.VerifiedEnv -> Dict Name Certification -> Dict Name Can.Alias -> ( K.VerifiedEnv, Dict Name Certification )
liftAliases env0 certs0 aliases =
    Dict.foldl
        (\aName (Can.Alias tvars bodyCanTy) ( accEnv, certs ) ->
            let
                varEnv =
                    List.map (\v -> "$tv_" ++ v) (List.reverse tvars)
            in
            case liftCanType accEnv varEnv bodyCanTy of
                Ok coreBody ->
                    let
                        aliasTy =
                            List.foldr (\tv acc -> Pi QMany tv (Sort (LType 0)) acc) (Sort (LType 0)) tvars

                        aliasBody =
                            List.foldr (\tv acc -> Lam QMany tv (Sort (LType 0)) acc) coreBody tvars
                    in
                    case K.checkDef accEnv { name = aName, ty = aliasTy, body = aliasBody, transparent = True } of
                        Ok nextEnv ->
                            ( nextEnv, Dict.insert aName CertifiedTotal certs )

                        Err err ->
                            ( accEnv, Dict.insert aName (Uncertified (KernelRejected err)) certs )

                Err reason ->
                    ( accEnv, Dict.insert aName (Uncertified reason) certs )
        )
        ( env0, certs0 )
        aliases


-- ====== CANONICAL TYPE LIFTING ======


liftCanType : K.VerifiedEnv -> List String -> Can.Type Name -> Result UncertifiedReason Term
liftCanType env varEnv ty =
    liftCanTypeWithSelf env "" varEnv ty


liftCanTypeWithSelf : K.VerifiedEnv -> String -> List String -> Can.Type Name -> Result UncertifiedReason Term
liftCanTypeWithSelf env selfInd varEnv ty =
    case ty of
        Can.TVar v ->
            case findIndex ("$tv_" ++ v) varEnv of
                Just idx ->
                    Ok (Var idx)

                Nothing ->
                    case findIndex v varEnv of
                        Just idx ->
                            Ok (Var idx)

                        Nothing ->
                            Err (UnsupportedConstruct ("unbound type variable '" ++ v ++ "'"))

        Can.TLambda _ dom cod ->
            liftCanTypeWithSelf env selfInd varEnv dom
                |> Result.andThen
                    (\cDom ->
                        liftCanTypeWithSelf env selfInd ("_" :: varEnv) cod
                            |> Result.map (\cCod -> Pi QMany "_" cDom cCod)
                    )

        Can.TUnit ->
            Ok (Global "Unit")

        Can.TTuple a b Nothing ->
            liftCanTypeWithSelf env selfInd varEnv a
                |> Result.andThen
                    (\ca ->
                        liftCanTypeWithSelf env selfInd varEnv b
                            |> Result.map (\cb -> App (App (Global "Pair") ca) cb)
                    )

        Can.TTuple a b (Just c) ->
            Result.map3
                (\ca cb cc -> App (App (App (Global "Triple") ca) cb) cc)
                (liftCanTypeWithSelf env selfInd varEnv a)
                (liftCanTypeWithSelf env selfInd varEnv b)
                (liftCanTypeWithSelf env selfInd varEnv c)

        Can.TType home name args ->
            let
                coreName =
                    mapCoreTypeName home name
            in
            if coreName == selfInd || K.lookupInd coreName env /= Nothing || K.lookupOpaque coreName env /= Nothing then
                traverseResult (liftCanTypeWithSelf env selfInd varEnv) args
                    |> Result.map (\cArgs -> List.foldl (\a f -> App f a) (Global coreName) cArgs)

            else
                Err (UsesUncertified name)

        Can.TAlias _ _ _ (Can.Filled inner) ->
            liftCanTypeWithSelf env selfInd varEnv inner

        Can.TAlias _ _ args (Can.Holey inner) ->
            let
                substDict =
                    Dict.fromList args
            in
            liftCanTypeWithSelf env selfInd varEnv (substCanType substDict inner)

        Can.TRecord fields Nothing ->
            let
                sorted =
                    Dict.toList fields |> List.sortBy Tuple.first

                indName =
                    Elab.recordIndName (List.map Tuple.first sorted)
            in
            if K.lookupInd indName env /= Nothing then
                traverseResult (\( _, Can.FieldType _ ft ) -> liftCanTypeWithSelf env selfInd varEnv ft) sorted
                    |> Result.map (\cFieldTys -> List.foldl (\a f -> App f a) (Global indName) cFieldTys)

            else
                Err (UnsupportedConstruct ("record shape '" ++ indName ++ "' not interned"))

        Can.TRecord _ (Just _) ->
            Err (UnsupportedConstruct "extensible records not yet lifted")


mapCoreTypeName : ModuleName.Canonical -> String -> String
mapCoreTypeName home name =
    if home == ModuleName.basics && name == "Never" then
        "Empty"

    else
        name


{-| Only the explicit Peano encoding may reuse the proof kernel's Nat.
Constructor names and arities alone would also admit Succ Bool.
-}
matchesBuiltinNat : ModuleName.Canonical -> Can.Union -> Bool
matchesBuiltinNat home (Can.Union u) =
    case ( u.vars, u.alts ) of
        ( [], [ Can.Ctor zero, Can.Ctor succ ] ) ->
            zero.name == "Zero" && List.isEmpty zero.args && succ.name == "Succ"
                && (case succ.args of
                        [ Can.TType owner "Nat" [] ] ->
                            owner == home

                        _ ->
                            False
                   )

        _ ->
            False


unionMatchesErasure : Can.Union -> K.IndDecl -> Bool
unionMatchesErasure (Can.Union u) ind =
    let
        matches (Can.Ctor c) ctor =
            c.name == ctor.name
                && List.length c.args == List.length (List.filter (\( q, _, _ ) -> q /= QZero) ctor.args)
    in
    List.length u.vars == List.length ind.params
        && List.length u.alts == List.length ind.ctors
        && List.all identity (List.map2 matches u.alts ind.ctors)


substCanType : Dict Name (Can.Type Name) -> Can.Type Name -> Can.Type Name
substCanType subst ty =
    case ty of
        Can.TVar v ->
            Dict.get v subst |> Maybe.withDefault ty

        Can.TLambda s a b ->
            Can.TLambda s (substCanType subst a) (substCanType subst b)

        Can.TType h n args ->
            Can.TType h n (List.map (substCanType subst) args)

        Can.TTuple a b c ->
            Can.TTuple (substCanType subst a) (substCanType subst b) (Maybe.map (substCanType subst) c)

        Can.TRecord fields ext ->
            Can.TRecord
                (Dict.map (\_ (Can.FieldType idx ft) -> Can.FieldType idx (substCanType subst ft)) fields)
                ext

        Can.TAlias h n args (Can.Filled inner) ->
            Can.TAlias h n (List.map (\( k, v ) -> ( k, substCanType subst v )) args) (Can.Filled (substCanType subst inner))

        Can.TAlias h n args (Can.Holey inner) ->
            Can.TAlias h n (List.map (\( k, v ) -> ( k, substCanType subst v )) args) (Can.Holey inner)

        _ ->
            ty



-- ====== TOP-LEVEL DEFINITION LIFTING ======


liftDecls :
    Can.Decls
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> K.VerifiedEnv
    -> Dict String Certification
    -> Dict String (List String)
    -> ( K.VerifiedEnv, Dict String Certification, Dict String (List String) )
liftDecls decls annotations nodeTypes env certs paramVarsMap =
    case decls of
        Can.SaveTheEnvironment ->
            ( env, certs, paramVarsMap )

        Can.Declare def rest ->
            let
                name =
                    defName def
            in
            case liftOneDef False env annotations nodeTypes paramVarsMap def of
                Err reason ->
                    liftDecls rest annotations nodeTypes env (Dict.insert name (Uncertified reason) certs) paramVarsMap

                Ok ( coreDef, tvars ) ->
                    case K.checkDef env coreDef of
                        Ok nextEnv ->
                            liftDecls rest
                                annotations
                                nodeTypes
                                nextEnv
                                (Dict.insert name CertifiedTotal certs)
                                (Dict.insert name tvars paramVarsMap)

                        Err err ->
                            liftDecls rest annotations nodeTypes env (Dict.insert name (Uncertified (KernelRejected err)) certs) paramVarsMap

        Can.DeclareRec def [] rest ->
            let
                name =
                    defName def
            in
            case liftOneDef True env annotations nodeTypes paramVarsMap def of
                Err reason ->
                    liftDecls rest annotations nodeTypes env (Dict.insert name (Uncertified reason) certs) paramVarsMap

                Ok ( coreDef, tvars ) ->
                    case K.checkDef env coreDef of
                        Ok nextEnv ->
                            liftDecls rest
                                annotations
                                nodeTypes
                                nextEnv
                                (Dict.insert name CertifiedTotal certs)
                                (Dict.insert name tvars paramVarsMap)

                        Err err ->
                            liftDecls rest annotations nodeTypes env (Dict.insert name (Uncertified (KernelRejected err)) certs) paramVarsMap

        Can.DeclareRec first others rest ->
            let
                allNames =
                    defName first :: List.map defName others

                nextCerts =
                    List.foldl (\n d -> Dict.insert n (Uncertified MutualRecursion) d) certs allNames
            in
            liftDecls rest annotations nodeTypes env nextCerts paramVarsMap


defName : Can.Def -> Name
defName def =
    case def of
        Can.Def (A.At _ n) _ _ ->
            n

        Can.TypedDef (A.At _ n) _ _ _ _ ->
            n


liftOneDef :
    Bool
    -> K.VerifiedEnv
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> Dict String (List String)
    -> Can.Def
    -> Result UncertifiedReason ( K.DefDecl, List String )
liftOneDef isSelfRec env annotations nodeTypes paramVarsMap def =
    let
        name =
            defName def

        maybeAnn =
            Dict.get name annotations
    in
    case maybeAnn of
        Nothing ->
            Err (UnsupportedConstruct ("missing annotation for '" ++ name ++ "'"))

        Just (Can.Forall freeVars fullCanTy) ->
            let
                tvars =
                    Dict.keys freeVars |> List.sort

                ( rawArgPats, bodyExpr ) =
                    case def of
                        Can.Def _ pats body ->
                            ( pats, body )

                        Can.TypedDef _ _ patTys body _ ->
                            ( List.map Tuple.first patTys, body )

                ( argCanTys, retCanTy ) =
                    peelCanArrows (List.length rawArgPats) fullCanTy

                tvarEnv =
                    List.map (\v -> "$tv_" ++ v) (List.reverse tvars)

                coreTyResult =
                    liftCanType env tvarEnv fullCanTy
                        |> Result.map
                            (\inner ->
                                List.foldr (\tv acc -> Pi QZero tv (Sort (LType 0)) acc) inner tvars
                            )

                ( argNames, desugaredBody, extraNodeTypes ) =
                    desugarArgPatterns rawArgPats argCanTys retCanTy bodyExpr
            in
            coreTyResult
                |> Result.andThen
                    (\coreTy ->
                        let
                            argCoreTysResult =
                                traverseResult (liftCanType env tvarEnv) argCanTys

                            retCoreTyResult =
                                liftCanType env tvarEnv retCanTy
                        in
                        Result.map2 Tuple.pair argCoreTysResult retCoreTyResult
                            |> Result.andThen
                                (\( argCoreTys, retCoreTy ) ->
                                    let
                                        lCtx : LiftCtx
                                        lCtx =
                                            { env = env
                                            , annotations = annotations
                                            , nodeTypes = Dict.union extraNodeTypes nodeTypes
                                            , paramVarsMap = paramVarsMap
                                            , varEnv = tvarEnv
                                            , recInfo = Nothing
                                            }
                                    in
                                    if not isSelfRec then
                                        let
                                            bodyCtx =
                                                List.foldl
                                                    (\aName c -> { c | varEnv = aName :: c.varEnv })
                                                    lCtx
                                                    argNames
                                        in
                                        liftExpr bodyCtx desugaredBody
                                            |> Result.map
                                                (\coreBody ->
                                                    let
                                                        argBinders =
                                                            List.indexedMap
                                                                (\i ( n, t ) -> ( QMany, n, shiftTerm 0 i t ))
                                                                (List.map2 Tuple.pair argNames argCoreTys)

                                                        withArgs =
                                                            wrapLams argBinders coreBody

                                                        withTvars =
                                                            List.foldr (\tv acc -> Lam QZero tv (Sort (LType 0)) acc) withArgs tvars
                                                    in
                                                    ( { name = name, ty = coreTy, body = withTvars, transparent = True }
                                                    , tvars
                                                    )
                                                )

                                    else
                                        liftSelfRecDef lCtx name tvars argNames argCanTys argCoreTys retCoreTy desugaredBody
                                            |> Result.map (\coreBody -> ( { name = name, ty = coreTy, body = coreBody, transparent = True }, tvars ))
                                )
                    )


peelCanArrows : Int -> Can.Type Name -> ( List (Can.Type Name), Can.Type Name )
peelCanArrows n ty =
    if n <= 0 then
        ( [], ty )

    else
        case ty of
            Can.TLambda _ dom cod ->
                let
                    ( restArgs, ret ) =
                        peelCanArrows (n - 1) cod
                in
                ( dom :: restArgs, ret )

            _ ->
                ( [], ty )


desugarArgPatterns : List Can.Pattern -> List (Can.Type Name) -> Can.Type Name -> Can.Expr -> ( List String, Can.Expr, Dict Int (Can.Type Name) )
desugarArgPatterns pats argTys retTy body =
    let
        go ps tys idx namesAcc bodyAcc typesAcc =
            case ps of
                [] ->
                    ( List.reverse namesAcc, bodyAcc, typesAcc )

                (A.At region pInfo) :: rest ->
                    let
                        restTys =
                            List.drop 1 tys
                    in
                    case pInfo.node of
                        Can.PVar v ->
                            go rest restTys (idx + 1) (v :: namesAcc) bodyAcc typesAcc

                        Can.PAnything ->
                            go rest restTys (idx + 1) (("_arg" ++ String.fromInt idx) :: namesAcc) bodyAcc typesAcc

                        _ ->
                            let
                                fresh =
                                    "$arg" ++ String.fromInt idx

                                scrutId =
                                    -1000 - idx

                                caseId =
                                    -2000 - idx

                                scrut =
                                    A.At region { id = scrutId, node = Can.VarLocal fresh }

                                wrappedBody =
                                    A.At region { id = caseId, node = Can.Case scrut [ Can.CaseBranch (A.At region pInfo) bodyAcc ] }

                                nextTypes =
                                    case List.head tys of
                                        Just argTy ->
                                            typesAcc
                                                |> Dict.insert scrutId argTy
                                                |> Dict.insert caseId retTy

                                        Nothing ->
                                            typesAcc
                            in
                            go rest restTys (idx + 1) (fresh :: namesAcc) wrappedBody nextTypes
    in
    go pats argTys 0 [] body Dict.empty



-- ====== SELF-RECURSION -> HIGHER-ORDER MOTIVE T.rec ======


type alias RecInfo =
    { selfName : String
    , recArgIndex : Int
    , recFieldIHs : Dict String String
    }


type alias LiftCtx =
    { env : K.VerifiedEnv
    , annotations : Dict Name (Can.Annotation Name)
    , nodeTypes : Dict Int (Can.Type Name)
    , paramVarsMap : Dict String (List String)
    , varEnv : List String
    , recInfo : Maybe RecInfo
    }


liftSelfRecDef :
    LiftCtx
    -> String
    -> List String
    -> List String
    -> List (Can.Type Name)
    -> List Term
    -> Term
    -> Can.Expr
    -> Result UncertifiedReason Term
liftSelfRecDef baseCtx selfName tvars argNames argCanTys argCoreTys retCoreTy bodyExpr =
    case extractTopCase bodyExpr of
        Just ( scrutName, branches ) ->
            case findIndex scrutName argNames of
                Nothing ->
                    Err NonStructuralRecursion

                Just recArgIdx ->
                    case ( listGet recArgIdx argCanTys, listGet recArgIdx argCoreTys ) of
                        ( Just scrutCanTy, Just scrutCoreTy ) ->
                            case extractInductiveFromCanType baseCtx.env scrutCanTy of
                                Nothing ->
                                    Err NonStructuralRecursion

                                Just ( indName, indDecl, paramCanTys ) ->
                                    traverseResult (liftCanType baseCtx.env (List.map (\v -> "$tv_" ++ v) (List.reverse tvars))) paramCanTys
                                        |> Result.andThen
                                            (\paramCoreTys ->
                                                let
                                                    otherArgs =
                                                        List.indexedMap (\i ( n, t ) -> ( i, n, t )) (List.map2 Tuple.pair argNames argCoreTys)
                                                            |> List.filter (\( i, _, _ ) -> i /= recArgIdx)

                                                    numArgs =
                                                        List.length argNames

                                                    shiftOuter t =
                                                        shiftTerm 0 numArgs t

                                                    motiveInner =
                                                        let
                                                            otherCount =
                                                                List.length otherArgs
                                                        in
                                                        List.indexedMap
                                                            (\k ( _, oName, oTy ) ->
                                                                ( QMany, oName, shiftTerm 0 (numArgs + 1 + k) oTy )
                                                            )
                                                            otherArgs
                                                            |> List.foldr
                                                                (\( q, n, t ) acc -> Pi q n t acc)
                                                                (shiftTerm 0 (numArgs + 1 + otherCount) retCoreTy)

                                                    motiveTerm =
                                                        Lam QMany "_scrut" (shiftOuter scrutCoreTy) motiveInner

                                                    ctxWithOuterArgs =
                                                        List.foldl
                                                            (\aName c -> { c | varEnv = aName :: c.varEnv })
                                                            baseCtx
                                                            argNames

                                                    buildMinor ctor =
                                                        buildSelfRecMinor ctxWithOuterArgs selfName scrutName recArgIdx indDecl scrutCoreTy paramCoreTys otherArgs retCoreTy ctor branches
                                                in
                                                traverseResult buildMinor indDecl.ctors
                                                    |> Result.map
                                                        (\minorTerms ->
                                                            let
                                                                scrutVar =
                                                                    Var (numArgs - 1 - recArgIdx)

                                                                recCall =
                                                                    Rec
                                                                        { indName = indName
                                                                        , motiveLevel = LType 0
                                                                        , params = List.map shiftOuter paramCoreTys
                                                                        , motive = motiveTerm
                                                                        , minors = minorTerms
                                                                        , indices = []
                                                                        , major = scrutVar
                                                                        }

                                                                appliedRec =
                                                                    List.foldl
                                                                        (\( i, _, _ ) acc -> App acc (Var (numArgs - 1 - i)))
                                                                        recCall
                                                                        otherArgs

                                                                argBinders =
                                                                    List.indexedMap
                                                                        (\i ( n, t ) -> ( QMany, n, shiftTerm 0 i t ))
                                                                        (List.map2 Tuple.pair argNames argCoreTys)

                                                                withArgs =
                                                                    wrapLams argBinders appliedRec
                                                            in
                                                            List.foldr (\tv acc -> Lam QZero tv (Sort (LType 0)) acc) withArgs tvars
                                                        )
                                            )

                        _ ->
                            Err NonStructuralRecursion

        Nothing ->
            Err NonStructuralRecursion


extractTopCase : Can.Expr -> Maybe ( String, List Can.CaseBranch )
extractTopCase (A.At _ bodyInfo) =
    case bodyInfo.node of
        Can.Case (A.At _ scrutInfo) branches ->
            case scrutInfo.node of
                Can.VarLocal scrutName ->
                    Just ( scrutName, branches )

                _ ->
                    Nothing

        _ ->
            Nothing


buildSelfRecMinor :
    LiftCtx
    -> String
    -> String
    -> Int
    -> K.IndDecl
    -> Term
    -> List Term
    -> List ( Int, String, Term )
    -> Term
    -> K.CtorDecl
    -> List Can.CaseBranch
    -> Result UncertifiedReason Term
buildSelfRecMinor ctxOuter selfName scrutName recArgIdx indDecl scrutCoreTy paramCoreTys otherArgs retCoreTy ctor branches =
    let
        numOuterArgs =
            List.length otherArgs + 1
    in
    case findMatchingBranchStrict ctor branches of
        Err reason ->
            Err reason

        Ok ( fieldBinders, branchBody ) ->
            let
                numFields =
                    List.length ctor.args

                instFieldTy fIdx ( q, _, rawArgTy ) =
                    let
                        paramSubst =
                            List.map (shiftTerm 0 (numOuterArgs + fIdx)) paramCoreTys
                    in
                    ( q, substParams fIdx paramSubst rawArgTy )

                fieldCoreTys =
                    List.indexedMap instFieldTy ctor.args

                recFieldEntries =
                    List.indexedMap
                        (\fIdx ( fName, ( q, _, rawArgTy ) ) ->
                            if isDirectRecOf indDecl.name rawArgTy then
                                Just ( fName, "$ih_" ++ fName, q )

                            else
                                Nothing
                        )
                        (List.map2 Tuple.pair fieldBinders ctor.args)
                        |> List.filterMap identity

                numIHs =
                    List.length recFieldEntries

                ihCoreTyAt ihIdx =
                    let
                        baseShift =
                            numOuterArgs + numFields + ihIdx
                    in
                    List.indexedMap
                        (\k ( _, oName, oTy ) ->
                            ( QMany, oName, shiftTerm 0 (baseShift + k) oTy )
                        )
                        otherArgs
                        |> List.foldr
                            (\( q, n, t ) acc -> Pi q n t acc)
                            (shiftTerm 0 (baseShift + List.length otherArgs) retCoreTy)

                ihBinders =
                    List.indexedMap
                        (\ihIdx ( _, ihName, q ) -> ( q, ihName, ihCoreTyAt ihIdx ))
                        recFieldEntries

                otherBinders =
                    List.indexedMap
                        (\k ( _, oName, oTy ) ->
                            ( QMany, oName, shiftTerm 0 (numOuterArgs + numFields + numIHs + k) oTy )
                        )
                        otherArgs

                numOthers =
                    List.length otherArgs

                -- Shadow `scrutName` with the reconstructed constructor value so referencing
                -- `scrutName` inside a branch stays sound (not referring to the outer scrutinee)!
                reconstructedCtor =
                    let
                        totalAdded =
                            numOuterArgs + numFields + numIHs + numOthers

                        pHere =
                            List.map (shiftTerm 0 totalAdded) paramCoreTys

                        fVars =
                            List.range 0 (numFields - 1)
                                |> List.map (\j -> Var (numOthers + numIHs + (numFields - 1 - j)))
                    in
                    List.foldl (\a f -> App f a) (Global ctor.name) (pHere ++ fVars)

                scrutTyHere =
                    shiftTerm 0 (numOuterArgs + numFields + numIHs + numOthers) scrutCoreTy

                varEnvAfterFields =
                    List.foldl (::) ctxOuter.varEnv fieldBinders

                varEnvAfterIHs =
                    List.foldl (\( _, ihName, _ ) acc -> ihName :: acc) varEnvAfterFields ihBinders

                varEnvAfterOthers =
                    List.foldl (\( _, oName, _ ) acc -> oName :: acc) varEnvAfterIHs otherBinders

                varEnvShadowed =
                    scrutName :: varEnvAfterOthers

                ihMap =
                    List.map (\( fName, ihName, _ ) -> ( fName, ihName )) recFieldEntries
                        |> Dict.fromList

                branchCtx =
                    { ctxOuter
                        | varEnv = varEnvShadowed
                        , recInfo = Just { selfName = selfName, recArgIndex = recArgIdx, recFieldIHs = ihMap }
                    }
            in
            liftExpr branchCtx branchBody
                |> Result.map
                    (\coreBranchBody ->
                        let
                            withShadow =
                                Let scrutName scrutTyHere reconstructedCtor coreBranchBody

                            fieldLamBinders =
                                List.map2 (\n ( q, t ) -> ( q, n, t )) fieldBinders fieldCoreTys
                        in
                        wrapLams fieldLamBinders (wrapLams ihBinders (wrapLams otherBinders withShadow))
                    )



-- ====== EXPRESSION LIFTING ======


liftExpr : LiftCtx -> Can.Expr -> Result UncertifiedReason Term
liftExpr ctx (A.At _ info) =
    case info.node of
        Can.VarLocal v ->
            case findIndex v ctx.varEnv of
                Just idx ->
                    Ok (Var idx)

                Nothing ->
                    Err (UnsupportedConstruct ("unbound local '" ++ v ++ "'"))

        Can.VarTopLevel _ name ->
            if isSelfRef ctx name then
                Err NonStructuralRecursion

            else if K.lookupDef name ctx.env /= Nothing then
                liftGlobalWithTypeArgs ctx info.id name

            else
                Err (UsesUncertified name)

        Can.VarForeign home name _ ->
            case mapBuiltinGlobal home name of
                Just builtinCore ->
                    Ok (Global builtinCore)

                Nothing ->
                    if K.lookupDef name ctx.env /= Nothing then
                        liftGlobalWithTypeArgs ctx info.id name

                    else
                        Err (UsesUncertified name)

        Can.VarCtor _ _ ctorName _ _ ->
            liftCtorWithTypeArgs ctx info.id ctorName

        Can.VarDebug _ name _ ->
            Err (UsesDebug name)

        Can.Unit ->
            Ok (Global "TT")

        Can.Tuple a b Nothing ->
            liftExpr ctx a
                |> Result.andThen
                    (\ca ->
                        liftExpr ctx b
                            |> Result.andThen
                                (\cb ->
                                    case Dict.get info.id ctx.nodeTypes of
                                        Just (Can.TTuple ta tb Nothing) ->
                                            Result.map2
                                                (\cta ctb -> App (App (App (App (Global "MkPair") cta) ctb) ca) cb)
                                                (liftCanType ctx.env ctx.varEnv ta)
                                                (liftCanType ctx.env ctx.varEnv tb)

                                        _ ->
                                            Err (UnsupportedConstruct "missing nodeType for tuple")
                                )
                    )

        Can.Tuple a b (Just c) ->
            Result.map3 (\ca cb cc -> ( ca, cb, cc )) (liftExpr ctx a) (liftExpr ctx b) (liftExpr ctx c)
                |> Result.andThen
                    (\( ca, cb, cc ) ->
                        case Dict.get info.id ctx.nodeTypes of
                            Just (Can.TTuple ta tb (Just tc)) ->
                                Result.map3
                                    (\cta ctb ctc -> App (App (App (App (App (App (Global "MkTriple") cta) ctb) ctc) ca) cb) cc)
                                    (liftCanType ctx.env ctx.varEnv ta)
                                    (liftCanType ctx.env ctx.varEnv tb)
                                    (liftCanType ctx.env ctx.varEnv tc)

                            _ ->
                                Err (UnsupportedConstruct "missing nodeType for 3-tuple")
                    )

        Can.Lambda rawPats bodyExpr ->
            case Dict.get info.id ctx.nodeTypes of
                Just lamCanTy ->
                    let
                        ( argCanTys, retCanTy ) =
                            peelCanArrows (List.length rawPats) lamCanTy

                        ( argNames, desugaredBody, extraNodeTypes ) =
                            desugarArgPatterns rawPats argCanTys retCanTy bodyExpr
                    in
                    traverseResult (liftCanType ctx.env ctx.varEnv) argCanTys
                        |> Result.andThen
                            (\argCoreTys ->
                                let
                                    bodyCtx =
                                        { ctx
                                            | varEnv = List.foldl (::) ctx.varEnv argNames
                                            , nodeTypes = Dict.union extraNodeTypes ctx.nodeTypes
                                            , recInfo = pruneRecInfo argNames ctx.recInfo
                                        }
                                in
                                liftExpr bodyCtx desugaredBody
                                    |> Result.map
                                        (\coreBody ->
                                            let
                                                argBinders =
                                                    List.indexedMap
                                                        (\i ( n, t ) -> ( QMany, n, shiftTerm 0 i t ))
                                                        (List.map2 Tuple.pair argNames argCoreTys)
                                            in
                                            wrapLams argBinders coreBody
                                        )
                            )

                Nothing ->
                    Err (UnsupportedConstruct "missing nodeType for lambda expression")

        Can.Record fieldsMap ->
            case Dict.get info.id ctx.nodeTypes of
                Just recCanTy ->
                    case extractRecordFields recCanTy of
                        Just sortedFieldTys ->
                            let
                                sortedExprs =
                                    Data.Map.toList fieldsMap
                                        |> List.map (\( A.At _ fn, e ) -> ( fn, e ))
                                        |> List.sortBy Tuple.first

                                ctorName =
                                    Elab.recordCtorName (List.map Tuple.first sortedFieldTys)
                            in
                            Result.map2
                                (\cTys cVals ->
                                    List.foldl (\a f -> App f a) (Global ctorName) (cTys ++ cVals)
                                )
                                (traverseResult (\( _, ft ) -> liftCanType ctx.env ctx.varEnv ft) sortedFieldTys)
                                (traverseResult (\( _, e ) -> liftExpr ctx e) sortedExprs)

                        Nothing ->
                            Err (UnsupportedConstruct "record literal does not have closed record type")

                Nothing ->
                    Err (UnsupportedConstruct "missing nodeType for record literal")

        Can.Access recExpr (A.At _ fieldName) ->
            case Dict.get (exprId recExpr) ctx.nodeTypes of
                Just recCanTy ->
                    liftRecordAccess ctx recExpr recCanTy fieldName

                Nothing ->
                    Err (UnsupportedConstruct ("missing nodeType for record access '." ++ fieldName ++ "'"))

        Can.Accessor fieldName ->
            case Dict.get info.id ctx.nodeTypes of
                Just (Can.TLambda _ recCanTy _) ->
                    case extractRecordFields recCanTy of
                        Just sortedFieldTys ->
                            liftCanType ctx.env ctx.varEnv recCanTy
                                |> Result.andThen
                                    (\cRecTy ->
                                        let
                                            shiftedCtx =
                                                { ctx | varEnv = "_acc_r" :: ctx.varEnv }

                                            dummyRec =
                                                A.At A.zero { id = -9000, node = Can.VarLocal "_acc_r" }

                                            shiftedCtx2 =
                                                { shiftedCtx | nodeTypes = Dict.insert -9000 recCanTy shiftedCtx.nodeTypes }
                                        in
                                        liftRecordAccess shiftedCtx2 dummyRec recCanTy fieldName
                                            |> Result.map (\body -> Lam QMany "_acc_r" cRecTy body)
                                    )

                        Nothing ->
                            Err (UnsupportedConstruct ("record accessor '." ++ fieldName ++ "' on non-closed record"))

                _ ->
                    Err (UnsupportedConstruct ("missing nodeType for record accessor '." ++ fieldName ++ "'"))

        Can.Update recExpr updatesMap ->
            case Dict.get (exprId recExpr) ctx.nodeTypes of
                Just recCanTy ->
                    liftRecordUpdate ctx recExpr recCanTy updatesMap

                Nothing ->
                    Err (UnsupportedConstruct "missing nodeType for record update")

        Can.List elems ->
            case Dict.get info.id ctx.nodeTypes of
                Just (Can.TType _ "List" [ elemCanTy ]) ->
                    liftCanType ctx.env ctx.varEnv elemCanTy
                        |> Result.andThen
                            (\cElemTy ->
                                traverseResult (liftExpr ctx) elems
                                    |> Result.map
                                        (\cElems ->
                                            List.foldr
                                                (\h t -> App (App (App (Global "Cons") cElemTy) h) t)
                                                (App (Global "Nil") cElemTy)
                                                cElems
                                        )
                            )

                _ ->
                    Err (UnsupportedConstruct "missing nodeType for List literal")

        Can.Binop op _ _ _ lExpr rExpr ->
            case op of
                "::" ->
                    case Dict.get info.id ctx.nodeTypes of
                        Just (Can.TType _ "List" [ elemCanTy ]) ->
                            liftCanType ctx.env ctx.varEnv elemCanTy
                                |> Result.andThen
                                    (\cElemTy ->
                                        Result.map2
                                            (\ch ct -> App (App (App (Global "Cons") cElemTy) ch) ct)
                                            (liftExpr ctx lExpr)
                                            (liftExpr ctx rExpr)
                                    )

                        _ ->
                            Err (UnsupportedConstruct "missing nodeType for (::)")

                "&&" ->
                    Result.map2 (\cl cr -> App (App (Global "andBool") cl) cr) (liftExpr ctx lExpr) (liftExpr ctx rExpr)

                "||" ->
                    Result.map2 (\cl cr -> App (App (Global "orBool") cl) cr) (liftExpr ctx lExpr) (liftExpr ctx rExpr)

                "|>" ->
                    Result.map2 (\cl cr -> App cr cl) (liftExpr ctx lExpr) (liftExpr ctx rExpr)

                "<|" ->
                    Result.map2 (\cl cr -> App cl cr) (liftExpr ctx lExpr) (liftExpr ctx rExpr)

                "<<" ->
                    case Dict.get info.id ctx.nodeTypes of
                        Just (Can.TLambda _ domCanTy _) ->
                            Result.map3
                                (\cDom cf cg -> Lam QMany "_cmp" cDom (App (shiftTerm 0 1 cf) (App (shiftTerm 0 1 cg) (Var 0))))
                                (liftCanType ctx.env ctx.varEnv domCanTy)
                                (liftExpr ctx lExpr)
                                (liftExpr ctx rExpr)

                        _ ->
                            Err (UnsupportedConstruct "missing nodeType for (<<)")

                ">>" ->
                    case Dict.get info.id ctx.nodeTypes of
                        Just (Can.TLambda _ domCanTy _) ->
                            Result.map3
                                (\cDom cf cg -> Lam QMany "_cmp" cDom (App (shiftTerm 0 1 cg) (App (shiftTerm 0 1 cf) (Var 0))))
                                (liftCanType ctx.env ctx.varEnv domCanTy)
                                (liftExpr ctx lExpr)
                                (liftExpr ctx rExpr)

                        _ ->
                            Err (UnsupportedConstruct "missing nodeType for (>>)")

                "==" ->
                    liftStructuralEq ctx lExpr rExpr

                "/=" ->
                    liftStructuralEq ctx lExpr rExpr
                        |> Result.map (\eqRes -> App (Global "notBool") eqRes)

                _ ->
                    Err (UnsupportedConstruct ("operator '" ++ op ++ "' not in total fragment"))

        Can.Call (A.At _ fnInfo) args ->
            case ( fnInfo.node, ctx.recInfo ) of
                ( Can.VarTopLevel _ fnName, Just rInfo ) ->
                    if fnName == rInfo.selfName then
                        case listGet rInfo.recArgIndex args of
                            Just (A.At _ argInfo) ->
                                case argInfo.node of
                                    Can.VarLocal argVar ->
                                        case Dict.get argVar rInfo.recFieldIHs of
                                            Just ihName ->
                                                case findIndex ihName ctx.varEnv of
                                                    Just ihIdx ->
                                                        let
                                                            otherCallArgs =
                                                                List.indexedMap Tuple.pair args
                                                                    |> List.filter (\( i, _ ) -> i /= rInfo.recArgIndex)
                                                                    |> List.map Tuple.second
                                                        in
                                                        traverseResult (liftExpr ctx) otherCallArgs
                                                            |> Result.map (\cArgs -> List.foldl (\a f -> App f a) (Var ihIdx) cArgs)

                                                    Nothing ->
                                                        Err NonStructuralRecursion

                                            Nothing ->
                                                Err NonStructuralRecursion

                                    _ ->
                                        Err NonStructuralRecursion

                            _ ->
                                Err NonStructuralRecursion

                    else
                        liftNormalCall ctx (A.At A.zero fnInfo) args

                _ ->
                    liftNormalCall ctx (A.At A.zero fnInfo) args

        Can.Case scrutExpr branches ->
            liftCaseMatrix ctx info.id scrutExpr branches

        Can.If condBranches elseBranch ->
            case condBranches of
                [] ->
                    liftExpr ctx elseBranch

                ( cond, thenExpr ) :: rest ->
                    let
                        elseExpr =
                            if List.isEmpty rest then
                                elseBranch

                            else
                                A.At A.zero { id = info.id, node = Can.If rest elseBranch }
                    in
                    case Dict.get info.id ctx.nodeTypes of
                        Just retCanTy ->
                            liftCanType ctx.env ctx.varEnv retCanTy
                                |> Result.andThen
                                    (\cRetTy ->
                                        Result.map3
                                            (\cCond cThen cElse ->
                                                Rec
                                                    { indName = "Bool"
                                                    , motiveLevel = LType 0
                                                    , params = []
                                                    , motive = Lam QMany "_" (Global "Bool") (shiftTerm 0 1 cRetTy)
                                                    , minors = [ cElse, cThen ]
                                                    , indices = []
                                                    , major = cCond
                                                    }
                                            )
                                            (liftExpr ctx cond)
                                            (liftExpr ctx thenExpr)
                                            (liftExpr ctx elseExpr)
                                    )

                        Nothing ->
                            Err (UnsupportedConstruct "missing nodeType for if expression")

        Can.Let def body ->
            case def of
                Can.Def (A.At _ vName) [] valExpr ->
                    case Dict.get (exprId valExpr) ctx.nodeTypes of
                        Just valCanTy ->
                            liftCanType ctx.env ctx.varEnv valCanTy
                                |> Result.andThen
                                    (\cValTy ->
                                        liftExpr ctx valExpr
                                            |> Result.andThen
                                                (\cVal ->
                                                    liftExpr { ctx | varEnv = vName :: ctx.varEnv, recInfo = pruneRecInfo [ vName ] ctx.recInfo } body
                                                        |> Result.map (\cBody -> Let vName cValTy cVal cBody)
                                                )
                                    )

                        Nothing ->
                            Err (UnsupportedConstruct "missing nodeType for let binding")

                Can.Def (A.At region vName) pats valExpr ->
                    case Dict.get (exprId valExpr) ctx.nodeTypes of
                        Just _ ->
                            let
                                lamId =
                                    -5000 - abs info.id

                                lamExpr =
                                    A.At region { id = lamId, node = Can.Lambda pats valExpr }
                            in
                            case inferLocalFnType ctx pats valExpr of
                                Just fnCanTy ->
                                    let
                                        ctxWithLam =
                                            { ctx | nodeTypes = Dict.insert lamId fnCanTy ctx.nodeTypes }
                                    in
                                    liftCanType ctx.env ctx.varEnv fnCanTy
                                        |> Result.andThen
                                            (\cFnTy ->
                                                liftExpr ctxWithLam lamExpr
                                                    |> Result.andThen
                                                        (\cVal ->
                                                            liftExpr { ctx | varEnv = vName :: ctx.varEnv, recInfo = pruneRecInfo [ vName ] ctx.recInfo } body
                                                                |> Result.map (\cBody -> Let vName cFnTy cVal cBody)
                                                        )
                                            )

                                Nothing ->
                                    Err (UnsupportedConstruct "missing nodeTypes for local let function")

                        Nothing ->
                            Err (UnsupportedConstruct "missing nodeType for local let function")

                _ ->
                    Err (UnsupportedConstruct "complex local let not yet lifted")

        Can.LetRec _ _ ->
            Err MutualRecursion

        _ ->
            Err (UnsupportedConstruct "expression form not in total fragment")


mapBuiltinGlobal : ModuleName.Canonical -> String -> Maybe String
mapBuiltinGlobal home name =
    if home == ModuleName.basics then
        case name of
            "not" ->
                Just "notBool"

            "and" ->
                Just "andBool"

            "or" ->
                Just "orBool"

            "identity" ->
                Just "Basics.identity"

            "always" ->
                Just "Basics.always"

            _ ->
                Nothing

    else if home == ModuleName.tuple then
        case name of
            "first" ->
                Just "tupleFirst"

            "second" ->
                Just "tupleSecond"

            "pair" ->
                Just "tuplePair"

            _ ->
                Nothing

    else
        Nothing


pruneRecInfo : List String -> Maybe RecInfo -> Maybe RecInfo
pruneRecInfo boundNames maybeRec =
    maybeRec
        |> Maybe.map
            (\r ->
                { r | recFieldIHs = List.foldl Dict.remove r.recFieldIHs boundNames }
            )


inferLocalFnType : LiftCtx -> List Can.Pattern -> Can.Expr -> Maybe (Can.Type Name)
inferLocalFnType ctx pats body =
    Dict.get (exprId body) ctx.nodeTypes
        |> Maybe.andThen
            (\retTy ->
                let
                    patTys =
                        List.map (\(A.At _ p) -> Dict.get p.id ctx.nodeTypes) pats
                in
                sequenceMaybes patTys
                    |> Maybe.map (\pts -> List.foldr Can.tLambda retTy pts)
            )


liftStructuralEq : LiftCtx -> Can.Expr -> Can.Expr -> Result UncertifiedReason Term
liftStructuralEq ctx lExpr rExpr =
    case Dict.get (exprId lExpr) ctx.nodeTypes of
        Nothing ->
            Err (UnsupportedConstruct "missing nodeType for (==)")

        Just opCanTy ->
            Result.map2 Tuple.pair (liftExpr ctx lExpr) (liftExpr ctx rExpr)
                |> Result.andThen
                    (\( cl, cr ) ->
                        buildStructuralEqTerm ctx.env ctx.varEnv opCanTy cl cr
                    )


buildStructuralEqTerm : K.VerifiedEnv -> List String -> Can.Type Name -> Term -> Term -> Result UncertifiedReason Term
buildStructuralEqTerm env varEnv canTy lhs rhs =
    case canTy of
        Can.TUnit ->
            Ok (Global "True")

        Can.TType home "Bool" [] ->
            if home == ModuleName.basics then
                Ok
                    (Rec
                        { indName = "Bool"
                        , motiveLevel = LType 0
                        , params = []
                        , motive = Lam QMany "_" (Global "Bool") (Global "Bool")
                        , minors = [ App (Global "notBool") rhs, rhs ]
                        , indices = []
                        , major = lhs
                        }
                    )

            else
                Err (UnsupportedConstruct "structural (==) not supported for custom Bool")

        Can.TType _ "Nat" [] ->
            Ok (App (App (Global "eqNatBool") lhs) rhs)

        Can.TAlias _ _ _ (Can.Filled inner) ->
            buildStructuralEqTerm env varEnv inner lhs rhs

        Can.TAlias _ _ args (Can.Holey inner) ->
            buildStructuralEqTerm env varEnv (substCanType (Dict.fromList args) inner) lhs rhs

        Can.TType home name [] ->
            let
                coreName =
                    mapCoreTypeName home name
            in
            case K.lookupInd coreName env of
                Just indDecl ->
                    if List.isEmpty indDecl.params && List.isEmpty indDecl.indices && List.all (\c -> List.isEmpty c.args) indDecl.ctors then
                        let
                            buildOuterMinor i _ =
                                Rec
                                    { indName = coreName
                                    , motiveLevel = LType 0
                                    , params = []
                                    , motive = Lam QMany "_" (Global coreName) (Global "Bool")
                                    , minors =
                                        List.indexedMap
                                            (\j _ ->
                                                if i == j then
                                                    Global "True"

                                                else
                                                    Global "False"
                                            )
                                            indDecl.ctors
                                    , indices = []
                                    , major = rhs
                                    }
                        in
                        Ok
                            (Rec
                                { indName = coreName
                                , motiveLevel = LType 0
                                , params = []
                                , motive = Lam QMany "_" (Global coreName) (Global "Bool")
                                , minors = List.indexedMap buildOuterMinor indDecl.ctors
                                , indices = []
                                , major = lhs
                                }
                            )

                    else
                        Err (UnsupportedConstruct ("structural (==) not yet supported for parameterized/recursive type '" ++ name ++ "'"))

                Nothing ->
                    Err (UnsupportedConstruct ("structural (==) forbidden on opaque or uncertified type '" ++ name ++ "'"))

        _ ->
            Err (UnsupportedConstruct "structural (==) not supported for this type (Float/function/opaque/polymorphic)")


liftRecordAccess : LiftCtx -> Can.Expr -> Can.Type Name -> String -> Result UncertifiedReason Term
liftRecordAccess ctx recExpr recCanTy fieldName =
    case extractRecordFields recCanTy of
        Nothing ->
            Err (UnsupportedConstruct ("record access '." ++ fieldName ++ "' on non-closed record"))

        Just sortedFieldTys ->
            let
                fieldNames =
                    List.map Tuple.first sortedFieldTys

                indName =
                    Elab.recordIndName fieldNames
            in
            case findIndex fieldName fieldNames of
                Nothing ->
                    Err (UnsupportedConstruct ("record '" ++ indName ++ "' has no field '" ++ fieldName ++ "'"))

                Just fIdx ->
                    Result.map3 (\cRec cRecTy cParamTys -> ( cRec, cRecTy, cParamTys ))
                        (liftExpr ctx recExpr)
                        (liftCanType ctx.env ctx.varEnv recCanTy)
                        (traverseResult (\( _, ft ) -> liftCanType ctx.env ctx.varEnv ft) sortedFieldTys)
                        |> Result.andThen
                            (\( cRec, cRecTy, cParamTys ) ->
                                case listGet fIdx cParamTys of
                                    Nothing ->
                                        Err (UnsupportedConstruct "record field type index out of range")

                                    Just cFieldTy ->
                                        let
                                            numF =
                                                List.length sortedFieldTys

                                            minor =
                                                List.indexedMap
                                                    (\i ( fn, _ ) ->
                                                        let
                                                            ft =
                                                                listGet i cParamTys |> Maybe.withDefault (Sort (LType 0))
                                                        in
                                                        ( QMany, fn, shiftTerm 0 i ft )
                                                    )
                                                    sortedFieldTys
                                                    |> List.foldr (\( q, n, t ) acc -> Lam q n t acc) (Var (numF - 1 - fIdx))
                                        in
                                        Ok
                                            (Rec
                                                { indName = indName
                                                , motiveLevel = LType 0
                                                , params = cParamTys
                                                , motive = Lam QMany "_r" cRecTy (shiftTerm 0 1 cFieldTy)
                                                , minors = [ minor ]
                                                , indices = []
                                                , major = cRec
                                                }
                                            )
                            )


{-| Simultaneous record update `{ r | f1 = e1, f2 = e2 }`:
Evaluates all update expressions in the outer `ctx` (before binding record
fields inside `Rec`) so Elm's simultaneous evaluation semantics are preserved.
-}
liftRecordUpdate : LiftCtx -> Can.Expr -> Can.Type Name -> Data.Map.Dict String (A.Located Name) Can.FieldUpdate -> Result UncertifiedReason Term
liftRecordUpdate ctx recExpr recCanTy updatesMap =
    case extractRecordFields recCanTy of
        Nothing ->
            Err (UnsupportedConstruct "record update on non-closed record")

        Just sortedFieldTys ->
            let
                fieldNames =
                    List.map Tuple.first sortedFieldTys

                indName =
                    Elab.recordIndName fieldNames

                ctorName =
                    Elab.recordCtorName fieldNames

                updatesList =
                    Data.Map.toList updatesMap
                        |> List.map (\( A.At _ fn, Can.FieldUpdate _ e ) -> ( fn, e ))
            in
            Result.map4 (\cRec cRecTy cParamTys cUpdates -> { cRec = cRec, cRecTy = cRecTy, cParamTys = cParamTys, cUpdates = cUpdates })
                (liftExpr ctx recExpr)
                (liftCanType ctx.env ctx.varEnv recCanTy)
                (traverseResult (\( _, ft ) -> liftCanType ctx.env ctx.varEnv ft) sortedFieldTys)
                (traverseResult (\( fn, e ) -> liftExpr ctx e |> Result.map (\ce -> ( fn, ce ))) updatesList)
                |> Result.map
                    (\{ cRec, cRecTy, cParamTys, cUpdates } ->
                        let
                            numF =
                                List.length sortedFieldTys

                            updateDict =
                                Dict.fromList cUpdates

                            rebuiltArgs =
                                List.indexedMap
                                    (\i ( fn, _ ) ->
                                        case Dict.get fn updateDict of
                                            Just newVal ->
                                                shiftTerm 0 numF newVal

                                            Nothing ->
                                                Var (numF - 1 - i)
                                    )
                                    sortedFieldTys

                            shiftedParams =
                                List.map (shiftTerm 0 numF) cParamTys

                            rebuilt =
                                List.foldl (\a f -> App f a) (Global ctorName) (shiftedParams ++ rebuiltArgs)

                            minor =
                                List.indexedMap
                                    (\i ( fn, _ ) ->
                                        let
                                            ft =
                                                listGet i cParamTys |> Maybe.withDefault (Sort (LType 0))
                                        in
                                        ( QMany, fn, shiftTerm 0 i ft )
                                    )
                                    sortedFieldTys
                                    |> List.foldr (\( q, n, t ) acc -> Lam q n t acc) rebuilt
                        in
                        Rec
                            { indName = indName
                            , motiveLevel = LType 0
                            , params = cParamTys
                            , motive = Lam QMany "_r" cRecTy (shiftTerm 0 1 cRecTy)
                            , minors = [ minor ]
                            , indices = []
                            , major = cRec
                            }
                    )


extractRecordFields : Can.Type Name -> Maybe (List ( String, Can.Type Name ))
extractRecordFields ty =
    case ty of
        Can.TRecord fields Nothing ->
            Just
                (Dict.toList fields
                    |> List.sortBy Tuple.first
                    |> List.map (\( fn, Can.FieldType _ ft ) -> ( fn, ft ))
                )

        Can.TAlias _ _ _ (Can.Filled inner) ->
            extractRecordFields inner

        Can.TAlias _ _ args (Can.Holey inner) ->
            extractRecordFields (substCanType (Dict.fromList args) inner)

        _ ->
            Nothing


liftNormalCall : LiftCtx -> Can.Expr -> List Can.Expr -> Result UncertifiedReason Term
liftNormalCall ctx fnExpr args =
    liftExpr ctx fnExpr
        |> Result.andThen
            (\cFn ->
                traverseResult (liftExpr ctx) args
                    |> Result.map (\cArgs -> List.foldl (\a f -> App f a) cFn cArgs)
            )


liftGlobalWithTypeArgs : LiftCtx -> Int -> String -> Result UncertifiedReason Term
liftGlobalWithTypeArgs ctx nodeId name =
    case ( Dict.get name ctx.annotations, Dict.get name ctx.paramVarsMap, Dict.get nodeId ctx.nodeTypes ) of
        ( Just (Can.Forall _ polyTy), Just tvars, Just actualTy ) ->
            if List.isEmpty tvars then
                Ok (Global name)

            else
                let
                    subst =
                        unifyCanTypes polyTy actualTy Dict.empty
                in
                traverseResult
                    (\tv ->
                        case Dict.get tv subst of
                            Just instTy ->
                                liftCanType ctx.env ctx.varEnv instTy

                            Nothing ->
                                Err (UnsupportedConstruct ("could not infer type arg '" ++ tv ++ "' for '" ++ name ++ "'"))
                    )
                    tvars
                    |> Result.map (\cTargs -> List.foldl (\a f -> App f a) (Global name) cTargs)

        _ ->
            Ok (Global name)


liftCtorWithTypeArgs : LiftCtx -> Int -> String -> Result UncertifiedReason Term
liftCtorWithTypeArgs ctx nodeId ctorName =
    case K.lookupCtor ctorName ctx.env of
        Nothing ->
            Err (UsesUncertified ctorName)

        Just ctorInfo ->
            case K.lookupInd ctorInfo.indName ctx.env of
                Nothing ->
                    Err (UsesUncertified ctorInfo.indName)

                Just indDecl ->
                    if List.isEmpty indDecl.params then
                        Ok (Global ctorName)

                    else
                        case Dict.get nodeId ctx.nodeTypes of
                            Just actualTy ->
                                let
                                    ( _, retCanTy ) =
                                        peelCanArrows (List.length ctorInfo.ctor.args) actualTy
                                in
                                case extractInductiveFromCanType ctx.env retCanTy of
                                    Just ( _, _, paramCanTys ) ->
                                        traverseResult (liftCanType ctx.env ctx.varEnv) paramCanTys
                                            |> Result.map (\cParams -> List.foldl (\a f -> App f a) (Global ctorName) cParams)

                                    Nothing ->
                                        Err (UnsupportedConstruct ("could not extract params for ctor '" ++ ctorName ++ "'"))

                            Nothing ->
                                Err (UnsupportedConstruct ("missing nodeType for ctor '" ++ ctorName ++ "'"))



-- ====== TOTAL ORDERED PATTERN-MATRIX COMPILER ======


type alias MatrixCol =
    { varName : String
    , canTy : Can.Type Name
    , coreTy : Term
    }


type alias MatrixRow =
    { pats : List Can.Pattern
    , bindings : List ( String, String, Term )
    , body : Can.Expr
    }


{-| Compiles ANY Elm `case scrut of branches` (including multi-column tuples,
nested constructors, `as` aliases, record patterns, wildcards) via an ordered
pattern-matrix compiler. NEVER silently falls through on unsupported patterns.
-}
liftCaseMatrix : LiftCtx -> Int -> Can.Expr -> List Can.CaseBranch -> Result UncertifiedReason Term
liftCaseMatrix ctx caseNodeId scrutExpr branches =
    case ( Dict.get (exprId scrutExpr) ctx.nodeTypes, Dict.get caseNodeId ctx.nodeTypes ) of
        ( Just scrutCanTy, Just retCanTy ) ->
            Result.map3 (\cScrut cScrutTy cRetTy -> ( cScrut, cScrutTy, cRetTy ))
                (liftExpr ctx scrutExpr)
                (liftCanType ctx.env ctx.varEnv scrutCanTy)
                (liftCanType ctx.env ctx.varEnv retCanTy)
                |> Result.andThen
                    (\( cScrut, cScrutTy, cRetTy ) ->
                        let
                            scrutVar =
                                "$scrut_" ++ String.fromInt (abs caseNodeId)

                            innerCtx =
                                { ctx | varEnv = scrutVar :: ctx.varEnv }

                            col0 =
                                { varName = scrutVar
                                , canTy = scrutCanTy
                                , coreTy = shiftTerm 0 1 cScrutTy
                                }

                            rows =
                                List.map (\(Can.CaseBranch p b) -> { pats = [ p ], bindings = [], body = b }) branches
                        in
                        compileMatrix innerCtx 0 (shiftTerm 0 1 cRetTy) [ col0 ] rows
                            |> Result.map (\compiled -> Let scrutVar cScrutTy cScrut compiled)
                    )

        _ ->
            Err (UnsupportedConstruct "missing nodeType for case expression")


compileMatrix : LiftCtx -> Int -> Term -> List MatrixCol -> List MatrixRow -> Result UncertifiedReason Term
compileMatrix ctx freshCounter retCoreTy cols rows =
    case rows of
        [] ->
            Err (UnsupportedConstruct "non-exhaustive pattern matrix")

        firstRow :: _ ->
            case cols of
                [] ->
                    -- All columns matched! Emit accumulated `Let` bindings for any PVar/PAlias and lift body.
                    let
                        wrapBindings binds curCtx bindDepth =
                            case binds of
                                [] ->
                                    liftExpr curCtx firstRow.body

                                ( userVar, targetVar, varTy ) :: restBinds ->
                                    case findIndex targetVar curCtx.varEnv of
                                        Nothing ->
                                            Err (UnsupportedConstruct ("unbound pattern var '" ++ targetVar ++ "'"))

                                        Just idx ->
                                            wrapBindings restBinds
                                                { curCtx
                                                    | varEnv = userVar :: curCtx.varEnv
                                                    , recInfo = pruneRecInfo [ userVar ] curCtx.recInfo
                                                }
                                                (bindDepth + 1)
                                                |> Result.map (\inner -> Let userVar (shiftTerm 0 bindDepth varTy) (Var idx) inner)
                    in
                    wrapBindings (List.reverse firstRow.bindings) ctx 0

                col0 :: restCols ->
                    -- Validate every pattern in column 0 first (ZERO silent fallthrough!)
                    case validateColPatterns rows of
                        Err reason ->
                            Err reason

                        Ok () ->
                            if List.all isWildcardHead rows then
                                -- Every row is a wildcard/var in col 0: bind any PVar/PAlias and drop col 0
                                let
                                    nextRows =
                                        List.map (consumeWildcardCol col0) rows
                                in
                                compileMatrix ctx freshCounter retCoreTy restCols nextRows

                            else
                                -- Split column 0 on its inductive type's constructors!
                                case extractInductiveFromCanType ctx.env col0.canTy of
                                    Nothing ->
                                        Err (UnsupportedConstruct "pattern match on non-inductive type")

                                    Just ( indName, indDecl, paramCanTys ) ->
                                        traverseResult (liftCanType ctx.env ctx.varEnv) paramCanTys
                                            |> Result.andThen
                                                (\paramCoreTys ->
                                                    case findIndex col0.varName ctx.varEnv of
                                                        Nothing ->
                                                            Err (UnsupportedConstruct ("missing matrix scrutinee '" ++ col0.varName ++ "'"))

                                                        Just scrutIdx ->
                                                            let
                                                                motiveTerm =
                                                                    Lam QMany "_m" col0.coreTy (shiftTerm 0 1 retCoreTy)

                                                                buildCtorMinor ctorIdx ctor =
                                                                    compileMatrixCtorMinor
                                                                        ctx
                                                                        (freshCounter + 100 + ctorIdx * 20)
                                                                        indDecl
                                                                        paramCanTys
                                                                        paramCoreTys
                                                                        retCoreTy
                                                                        col0
                                                                        restCols
                                                                        rows
                                                                        ctor
                                                            in
                                                            traverseResult identity (List.indexedMap buildCtorMinor indDecl.ctors)
                                                                |> Result.map
                                                                    (\minors ->
                                                                        Rec
                                                                            { indName = indName
                                                                            , motiveLevel = LType 0
                                                                            , params = paramCoreTys
                                                                            , motive = motiveTerm
                                                                            , minors = minors
                                                                            , indices = []
                                                                            , major = Var scrutIdx
                                                                            }
                                                                    )
                                                )


compileMatrixCtorMinor :
    LiftCtx
    -> Int
    -> K.IndDecl
    -> List (Can.Type Name)
    -> List Term
    -> Term
    -> MatrixCol
    -> List MatrixCol
    -> List MatrixRow
    -> K.CtorDecl
    -> Result UncertifiedReason Term
compileMatrixCtorMinor ctx freshBase indDecl paramCanTys paramCoreTys retCoreTy col0 restCols rows ctor =
    let
        numFields =
            List.length ctor.args

        fieldVars =
            List.indexedMap (\i _ -> "$mf_" ++ String.fromInt (freshBase + i)) ctor.args

        fieldCoreTys =
            List.indexedMap
                (\fIdx ( q, _, rawArgTy ) ->
                    ( q, substParams fIdx (List.map (shiftTerm 0 fIdx) paramCoreTys) rawArgTy )
                )
                ctor.args

        recQtys =
            List.filterMap
                (\( q, _, rawArgTy ) ->
                    if isDirectRecOf indDecl.name rawArgTy then
                        Just q

                    else
                        Nothing
                )
                ctor.args

        numIHs =
            List.length recQtys

        ihBinders =
            List.indexedMap
                (\ihIdx q ->
                    ( q, "_mih_" ++ String.fromInt (freshBase + ihIdx), shiftTerm 0 (numFields + ihIdx) retCoreTy )
                )
                recQtys

        totalShift =
            numFields + numIHs

        -- Canonical types of each field of `ctor`
        fieldCanTys =
            ctorFieldCanTypes indDecl paramCanTys col0.canTy ctor rows

        newCols =
            List.indexedMap
                (\i ( fv, fCanTy ) ->
                    let
                        fCoreTy =
                            listGet i fieldCoreTys
                                |> Maybe.map Tuple.second
                                |> Maybe.withDefault (Sort (LType 0))
                    in
                    { varName = fv
                    , canTy = fCanTy
                    , coreTy = shiftTerm 0 (totalShift - i) fCoreTy
                    }
                )
                (List.map2 Tuple.pair fieldVars fieldCanTys)

        shiftedRestCols =
            List.map (\c -> { c | coreTy = shiftTerm 0 totalShift c.coreTy }) restCols

        -- Specialize rows for `ctor`
        specializedRowsRes =
            specializeRowsForCtor ctor col0 totalShift rows []

        varEnvAfterFields =
            List.foldl (::) ctx.varEnv fieldVars

        varEnvAfterIHs =
            List.foldl (\( _, ihName, _ ) acc -> ihName :: acc) varEnvAfterFields ihBinders

        innerCtx =
            { ctx | varEnv = varEnvAfterIHs }
    in
    specializedRowsRes
        |> Result.andThen
            (\specRows ->
                compileMatrix innerCtx (freshBase + numFields + 1) (shiftTerm 0 totalShift retCoreTy) (newCols ++ shiftedRestCols) specRows
                    |> Result.map
                        (\body ->
                            let
                                fieldLamBinders =
                                    List.map2 (\n ( q, t ) -> ( q, n, t )) fieldVars fieldCoreTys
                            in
                            wrapLams fieldLamBinders (wrapLams ihBinders body)
                        )
            )


ctorFieldCanTypes : K.IndDecl -> List (Can.Type Name) -> Can.Type Name -> K.CtorDecl -> List MatrixRow -> List (Can.Type Name)
ctorFieldCanTypes indDecl paramCanTys scrutCanTy ctor rows =
    case ( indDecl.name, paramCanTys ) of
        ( "List", [ elemTy ] ) ->
            if ctor.name == "Cons" then
                [ elemTy, scrutCanTy ]

            else
                []

        ( "Pair", [ a, b ] ) ->
            [ a, b ]

        ( "Maybe", [ a ] ) ->
            if ctor.name == "Just" then
                [ a ]

            else
                []

        ( "Result", [ e, a ] ) ->
            if ctor.name == "Err" then
                [ e ]

            else
                [ a ]

        _ ->
            case extractRecordFields scrutCanTy of
                Just sortedFields ->
                    List.map Tuple.second sortedFields

                Nothing ->
                    let
                        paramNames =
                            List.map (\( _, n, _ ) -> n) indDecl.params

                        paramSubst =
                            Dict.fromList (List.map2 Tuple.pair paramNames paramCanTys)

                        fromRow row =
                            case row.pats of
                                (A.At _ pInfo) :: _ ->
                                    case pInfo.node of
                                        Can.PCtor r ->
                                            if r.name == ctor.name then
                                                Just (List.map (\(Can.PatternCtorArg _ argTy _) -> substCanType paramSubst argTy) r.args)

                                            else
                                                Nothing

                                        _ ->
                                            Nothing

                                _ ->
                                    Nothing
                    in
                    rows
                        |> List.filterMap fromRow
                        |> List.head
                        |> Maybe.withDefault (List.map (\_ -> Can.TUnit) ctor.args)


specializeRowsForCtor :
    K.CtorDecl
    -> MatrixCol
    -> Int
    -> List MatrixRow
    -> List MatrixRow
    -> Result UncertifiedReason (List MatrixRow)
specializeRowsForCtor ctor col0 totalShift rows acc =
    case rows of
        [] ->
            Ok (List.reverse acc)

        row :: rest ->
            case row.pats of
                [] ->
                    Err (UnsupportedConstruct "malformed pattern matrix row")

                pat0 :: restPats ->
                    let
                        shiftedBinds =
                            List.map (\( u, t, ty ) -> ( u, t, shiftTerm 0 totalShift ty )) row.bindings
                    in
                    case specializePatForCtor ctor col0 totalShift pat0 of
                        Err reason ->
                            Err reason

                        Ok Nothing ->
                            specializeRowsForCtor ctor col0 totalShift rest acc

                        Ok (Just ( subPats, extraBinds )) ->
                            specializeRowsForCtor ctor
                                col0
                                totalShift
                                rest
                                ({ pats = subPats ++ restPats, bindings = extraBinds ++ shiftedBinds, body = row.body } :: acc)


specializePatForCtor :
    K.CtorDecl
    -> MatrixCol
    -> Int
    -> Can.Pattern
    -> Result UncertifiedReason (Maybe ( List Can.Pattern, List ( String, String, Term ) ))
specializePatForCtor ctor col0 totalShift (A.At region pInfo) =
    let
        wilds =
            List.repeat (List.length ctor.args) (A.At region { id = -1, node = Can.PAnything })
    in
    case pInfo.node of
        Can.PAnything ->
            Ok (Just ( wilds, [] ))

        Can.PVar v ->
            Ok (Just ( wilds, [ ( v, col0.varName, shiftTerm 0 totalShift col0.coreTy ) ] ))

        Can.PAlias inner aliasName ->
            specializePatForCtor ctor col0 totalShift inner
                |> Result.map
                    (Maybe.map
                        (\( subs, bs ) ->
                            ( subs, ( aliasName, col0.varName, shiftTerm 0 totalShift col0.coreTy ) :: bs )
                        )
                    )

        Can.PUnit ->
            if ctor.name == "TT" then
                Ok (Just ( [], [] ))

            else
                Ok Nothing

        Can.PBool _ b ->
            if (b && ctor.name == "True") || (not b && ctor.name == "False") then
                Ok (Just ( [], [] ))

            else
                Ok Nothing

        Can.PList [] ->
            if ctor.name == "Nil" then
                Ok (Just ( [], [] ))

            else
                Ok Nothing

        Can.PList (h :: t) ->
            if ctor.name == "Cons" then
                Ok (Just ( [ h, A.At region { id = -1, node = Can.PList t } ], [] ))

            else
                Ok Nothing

        Can.PCons h t ->
            if ctor.name == "Cons" then
                Ok (Just ( [ h, t ], [] ))

            else
                Ok Nothing

        Can.PTuple a b Nothing ->
            if ctor.name == "MkPair" then
                Ok (Just ( [ a, b ], [] ))

            else
                Ok Nothing

        Can.PTuple _ _ (Just _) ->
            Err (UnsupportedConstruct "3-tuple patterns not yet lifted")

        Can.PRecord fieldNames ->
            -- Match closed record constructor `$MkRec_...`: bind requested fields, wildcard the rest
            let
                reqSet =
                    Set.fromList fieldNames

                subPats =
                    List.map
                        (\( _, fn, _ ) ->
                            if Set.member fn reqSet then
                                A.At region { id = -1, node = Can.PVar fn }

                            else
                                A.At region { id = -1, node = Can.PAnything }
                        )
                        ctor.args
            in
            Ok (Just ( subPats, [] ))

        Can.PCtor r ->
            if r.name == ctor.name then
                Ok (Just ( List.map (\(Can.PatternCtorArg _ _ sub) -> sub) r.args, [] ))

            else
                Ok Nothing

        Can.PInt _ ->
            Err (UnsupportedConstruct "Int literal pattern not in total fragment")

        Can.PStr _ _ ->
            Err (UnsupportedConstruct "String literal pattern not in total fragment")

        Can.PChr _ ->
            Err (UnsupportedConstruct "Char literal pattern not in total fragment")


validateColPatterns : List MatrixRow -> Result UncertifiedReason ()
validateColPatterns rows =
    case rows of
        [] ->
            Ok ()

        row :: rest ->
            case row.pats of
                (A.At _ pInfo) :: _ ->
                    case pInfo.node of
                        Can.PInt _ ->
                            Err (UnsupportedConstruct "Int literal pattern not in total fragment")

                        Can.PStr _ _ ->
                            Err (UnsupportedConstruct "String literal pattern not in total fragment")

                        Can.PChr _ ->
                            Err (UnsupportedConstruct "Char literal pattern not in total fragment")

                        Can.PTuple _ _ (Just _) ->
                            Err (UnsupportedConstruct "3-tuple pattern not in total fragment")

                        _ ->
                            validateColPatterns rest

                [] ->
                    Ok ()


isWildcardHead : MatrixRow -> Bool
isWildcardHead row =
    case row.pats of
        (A.At _ pInfo) :: _ ->
            case pInfo.node of
                Can.PAnything ->
                    True

                Can.PVar _ ->
                    True

                _ ->
                    False

        [] ->
            True


consumeWildcardCol : MatrixCol -> MatrixRow -> MatrixRow
consumeWildcardCol col0 row =
    case row.pats of
        (A.At _ pInfo) :: restPats ->
            case pInfo.node of
                Can.PVar v ->
                    { pats = restPats
                    , bindings = ( v, col0.varName, col0.coreTy ) :: row.bindings
                    , body = row.body
                    }

                _ ->
                    { pats = restPats, bindings = row.bindings, body = row.body }

        [] ->
            row


{-| Strict top-level branch matcher for self-recursive functions.
NEVER silently skips unsupported patterns.
-}
findMatchingBranchStrict : K.CtorDecl -> List Can.CaseBranch -> Result UncertifiedReason ( List String, Can.Expr )
findMatchingBranchStrict ctor branches =
    case branches of
        [] ->
            Err (UnsupportedConstruct ("no matching branch for constructor '" ++ ctor.name ++ "'"))

        (Can.CaseBranch pat body) :: rest ->
            case matchSimpleCtorPatternStrict ctor pat of
                Err reason ->
                    Err reason

                Ok (Just binders) ->
                    Ok ( binders, body )

                Ok Nothing ->
                    findMatchingBranchStrict ctor rest


matchSimpleCtorPatternStrict : K.CtorDecl -> Can.Pattern -> Result UncertifiedReason (Maybe (List String))
matchSimpleCtorPatternStrict ctor (A.At _ pInfo) =
    case pInfo.node of
        Can.PAnything ->
            Ok (Just (List.indexedMap (\i _ -> "_wild" ++ String.fromInt i) ctor.args))

        Can.PVar _ ->
            if List.isEmpty ctor.args then
                Ok (Just [])

            else
                Ok (Just (List.indexedMap (\i _ -> "_wild" ++ String.fromInt i) ctor.args))

        Can.PList [] ->
            if ctor.name == "Nil" then
                Ok (Just [])

            else
                Ok Nothing

        Can.PCons (A.At _ hInfo) (A.At _ tInfo) ->
            if ctor.name == "Cons" then
                case ( patVarName hInfo.node, patVarName tInfo.node ) of
                    ( Just h, Just t ) ->
                        Ok (Just [ h, t ])

                    _ ->
                        Err (UnsupportedConstruct "nested pattern inside self-recursive match not yet supported")

            else
                Ok Nothing

        Can.PTuple (A.At _ aInfo) (A.At _ bInfo) Nothing ->
            if ctor.name == "MkPair" then
                case ( patVarName aInfo.node, patVarName bInfo.node ) of
                    ( Just a, Just b ) ->
                        Ok (Just [ a, b ])

                    _ ->
                        Err (UnsupportedConstruct "nested tuple pattern inside self-recursive match not yet supported")

            else
                Ok Nothing

        Can.PBool _ b ->
            if (b && ctor.name == "True") || (not b && ctor.name == "False") then
                Ok (Just [])

            else
                Ok Nothing

        Can.PUnit ->
            if ctor.name == "TT" then
                Ok (Just [])

            else
                Ok Nothing

        Can.PCtor r ->
            if r.name == ctor.name then
                let
                    names =
                        List.indexedMap
                            (\i (Can.PatternCtorArg _ _ (A.At _ sub)) ->
                                patVarName sub.node |> Maybe.map (\n -> if n == "_" then "_f" ++ String.fromInt i else n)
                            )
                            r.args
                in
                case sequenceMaybes names of
                    Just ns ->
                        Ok (Just ns)

                    Nothing ->
                        Err (UnsupportedConstruct "nested constructor pattern inside self-recursive match not yet supported")

            else
                Ok Nothing

        Can.PInt _ ->
            Err (UnsupportedConstruct "Int literal pattern not in total fragment")

        Can.PStr _ _ ->
            Err (UnsupportedConstruct "String literal pattern not in total fragment")

        Can.PChr _ ->
            Err (UnsupportedConstruct "Char literal pattern not in total fragment")

        _ ->
            Err (UnsupportedConstruct "unsupported pattern in self-recursive match")


patVarName : Can.Pattern_ -> Maybe String
patVarName p =
    case p of
        Can.PVar v ->
            Just v

        Can.PAnything ->
            Just "_"

        _ ->
            Nothing



-- ====== UTILITIES ======


extractInductiveFromCanType : K.VerifiedEnv -> Can.Type Name -> Maybe ( String, K.IndDecl, List (Can.Type Name) )
extractInductiveFromCanType env ty =
    case ty of
        Can.TType home name args ->
            let
                coreName =
                    mapCoreTypeName home name
            in
            K.lookupInd coreName env |> Maybe.map (\ind -> ( coreName, ind, args ))

        Can.TTuple a b Nothing ->
            K.lookupInd "Pair" env |> Maybe.map (\ind -> ( "Pair", ind, [ a, b ] ))

        Can.TTuple a b (Just c) ->
            K.lookupInd "Triple" env |> Maybe.map (\ind -> ( "Triple", ind, [ a, b, c ] ))

        Can.TUnit ->
            K.lookupInd "Unit" env |> Maybe.map (\ind -> ( "Unit", ind, [] ))

        Can.TRecord fields Nothing ->
            let
                sorted =
                    Dict.toList fields |> List.sortBy Tuple.first

                indName =
                    Elab.recordIndName (List.map Tuple.first sorted)

                fieldTys =
                    List.map (\( _, Can.FieldType _ ft ) -> ft) sorted
            in
            K.lookupInd indName env |> Maybe.map (\ind -> ( indName, ind, fieldTys ))

        Can.TAlias _ _ _ (Can.Filled inner) ->
            extractInductiveFromCanType env inner

        Can.TAlias _ _ args (Can.Holey inner) ->
            extractInductiveFromCanType env (substCanType (Dict.fromList args) inner)

        _ ->
            Nothing


unifyCanTypes : Can.Type Name -> Can.Type Name -> Dict Name (Can.Type Name) -> Dict Name (Can.Type Name)
unifyCanTypes poly actual acc =
    case ( poly, actual ) of
        ( Can.TVar v, _ ) ->
            if Dict.member v acc then
                acc

            else
                Dict.insert v actual acc

        ( Can.TLambda _ p1 p2, Can.TLambda _ a1 a2 ) ->
            unifyCanTypes p2 a2 (unifyCanTypes p1 a1 acc)

        ( Can.TType _ _ pArgs, Can.TType _ _ aArgs ) ->
            List.foldl (\( p, a ) d -> unifyCanTypes p a d) acc (List.map2 Tuple.pair pArgs aArgs)

        ( Can.TTuple p1 p2 _, Can.TTuple a1 a2 _ ) ->
            unifyCanTypes p2 a2 (unifyCanTypes p1 a1 acc)

        ( Can.TRecord pf _, Can.TRecord af _ ) ->
            Dict.foldl
                (\fn (Can.FieldType _ pt) d ->
                    case Dict.get fn af of
                        Just (Can.FieldType _ at) ->
                            unifyCanTypes pt at d

                        Nothing ->
                            d
                )
                acc
                pf

        _ ->
            acc


isSelfRef : LiftCtx -> String -> Bool
isSelfRef ctx name =
    case ctx.recInfo of
        Just r ->
            r.selfName == name

        Nothing ->
            False


isDirectRecOf : String -> Term -> Bool
isDirectRecOf indName ty =
    let
        go t =
            case t of
                App f _ ->
                    go f

                Global g ->
                    g == indName

                _ ->
                    False
    in
    go ty


substParams : Int -> List Term -> Term -> Term
substParams fieldDepth paramTerms term =
    let
        numParams =
            List.length paramTerms

        go depth t =
            case t of
                Var i ->
                    if i >= depth && i < depth + numParams then
                        let
                            pIdx =
                                (numParams - 1) - (i - depth)
                        in
                        listGet pIdx paramTerms
                            |> Maybe.map (shiftTerm 0 (depth - fieldDepth))
                            |> Maybe.withDefault (Var i)

                    else
                        Var i

                Global g ->
                    Global g

                Sort l ->
                    Sort l

                Pi q n dom cod ->
                    Pi q n (go depth dom) (go (depth + 1) cod)

                Lam q n ty body ->
                    Lam q n (go depth ty) (go (depth + 1) body)

                App f a ->
                    App (go depth f) (go depth a)

                Let n ty val body ->
                    Let n (go depth ty) (go depth val) (go (depth + 1) body)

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
    go fieldDepth term


shiftTerm : Int -> Int -> Term -> Term
shiftTerm cutoff delta term =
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
                Pi q n (shiftTerm cutoff delta dom) (shiftTerm (cutoff + 1) delta cod)

            Lam q n ty body ->
                Lam q n (shiftTerm cutoff delta ty) (shiftTerm (cutoff + 1) delta body)

            App f a ->
                App (shiftTerm cutoff delta f) (shiftTerm cutoff delta a)

            Let n ty val body ->
                Let n (shiftTerm cutoff delta ty) (shiftTerm cutoff delta val) (shiftTerm (cutoff + 1) delta body)

            Rec r ->
                Rec
                    { indName = r.indName
                    , motiveLevel = r.motiveLevel
                    , params = List.map (shiftTerm cutoff delta) r.params
                    , motive = shiftTerm cutoff delta r.motive
                    , minors = List.map (shiftTerm cutoff delta) r.minors
                    , indices = List.map (shiftTerm cutoff delta) r.indices
                    , major = shiftTerm cutoff delta r.major
                    }

            QuotType a r ->
                QuotType (shiftTerm cutoff delta a) (shiftTerm cutoff delta r)

            QuotMk a r x ->
                QuotMk (shiftTerm cutoff delta a) (shiftTerm cutoff delta r) (shiftTerm cutoff delta x)

            QuotLift a r b f h q ->
                QuotLift
                    (shiftTerm cutoff delta a)
                    (shiftTerm cutoff delta r)
                    (shiftTerm cutoff delta b)
                    (shiftTerm cutoff delta f)
                    (shiftTerm cutoff delta h)
                    (shiftTerm cutoff delta q)

            QuotSound a r x y rxy ->
                QuotSound
                    (shiftTerm cutoff delta a)
                    (shiftTerm cutoff delta r)
                    (shiftTerm cutoff delta x)
                    (shiftTerm cutoff delta y)
                    (shiftTerm cutoff delta rxy)


wrapLams : List ( Quantity, String, Term ) -> Term -> Term
wrapLams binders body =
    List.foldr (\( q, n, ty ) acc -> Lam q n ty acc) body binders


exprId : Can.Expr -> Int
exprId (A.At _ info) =
    info.id


findIndex : a -> List a -> Maybe Int
findIndex target xs =
    let
        go rem i =
            case rem of
                [] ->
                    Nothing

                x :: rest ->
                    if x == target then
                        Just i

                    else
                        go rest (i + 1)
    in
    go xs 0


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

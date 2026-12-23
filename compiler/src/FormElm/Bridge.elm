module FormElm.Bridge exposing
    ( Certification(..)
    , UncertifiedReason(..)
    , BridgeResult
    , liftModule
    , liftCanType
    , certificationToString
    )

{-| Checked lifting from Eco's typed canonical Elm AST (`Can.Module` +
`annotations` + `nodeTypes`) into `FormElm.Kernel` declarations.

Every lifted custom type is submitted to `FormElm.Kernel.checkInductive`
(enforcing strict positivity and universe bounds), and every lifted function
is compiled into primitive checked recursors (`K.Rec`) and submitted to
`FormElm.Kernel.checkDef`.

Ordinary Elm definitions that use non-positive datatypes, mutual recursion,
non-structural recursion, `Debug.todo`, or unsupported primitives are NEVER
rejected as Elm programs: they are classified `Uncertified Reason` and excluded
from the logical environment so proofs cannot reference them.

-}

import Compiler.Core.Annotation as A
import Compiler.Core.Name as Name exposing (Name)
import Compiler.Elm.ModuleName as ModuleName
import Compiler.IR.Canonical as Can
import Dict exposing (Dict)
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


{-| Lifts all custom types and top-level definitions of `canMod` into `env0`.
Every accepted declaration has been independently verified by `FormElm.Kernel`.
-}
liftModule :
    K.VerifiedEnv
    -> Can.Module
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> BridgeResult
liftModule env0 (Can.Module modData) annotations nodeTypes =
    let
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
                            if K.lookupInd uName accEnv /= Nothing then
                                ( accEnv, Dict.insert uName CertifiedTotal accCerts )

                            else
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
                ( env0, Dict.empty )
                unionNames

        -- 2. Lift top-level decls in source/canonical order
        ( finalEnv, finalCerts, paramVarsMap ) =
            liftDecls modData.decls annotations nodeTypes envAfterUnions unionCerts Dict.empty
    in
    { env = finalEnv
    , certifications = finalCerts
    , defParamVars = paramVarsMap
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

        -- Inside ctor args, param k (0-based from left) is at de Bruijn index:
        -- `argIdx + (numParams - 1 - k)`
        liftCtor (Can.Ctor c) =
            let
                liftArgs args idx acc =
                    case args of
                        [] ->
                            Ok (List.reverse acc)

                        argTy :: rest ->
                            let
                                varEnv =
                                    -- Latest binder is at index 0; params are at indices `idx .. idx + numParams - 1`
                                    List.repeat idx "_" ++ List.reverse u.vars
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



-- ====== CANONICAL TYPE LIFTING ======


liftCanType : K.VerifiedEnv -> List String -> Can.Type Name -> Result UncertifiedReason Term
liftCanType env varEnv ty =
    liftCanTypeWithSelf env "" varEnv ty


liftCanTypeWithSelf : K.VerifiedEnv -> String -> List String -> Can.Type Name -> Result UncertifiedReason Term
liftCanTypeWithSelf env selfInd varEnv ty =
    case ty of
        Can.TVar v ->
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

        Can.TTuple _ _ (Just _) ->
            Err (UnsupportedConstruct "3-tuples not yet lifted")

        Can.TType _ name args ->
            let
                coreName =
                    mapCoreTypeName name
            in
            if coreName == selfInd || K.lookupInd coreName env /= Nothing then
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

        Can.TRecord _ _ ->
            Err (UnsupportedConstruct "records not yet lifted")


mapCoreTypeName : String -> String
mapCoreTypeName name =
    case name of
        "Never" ->
            "Empty"

        other ->
            other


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

        Can.TAlias h n args (Can.Filled inner) ->
            Can.TAlias h n (List.map (\( k, v ) -> ( k, substCanType subst v )) args) (Can.Filled (substCanType subst inner))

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
            -- Mutual recursion SCC: mark every def in the SCC Uncertified (still valid Elm!)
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

                -- Full Core type: (0 a : Type 0) ... -> fullCanTy
                coreTyResult =
                    liftCanType env (List.reverse tvars) fullCanTy
                        |> Result.map
                            (\inner ->
                                List.foldr (\tv acc -> Pi QZero tv (Sort (LType 0)) acc) inner tvars
                            )

                -- Desugar non-PVar argument patterns into fresh `$arg_i` + enclosing `Case`
                ( argNames, desugaredBody, extraNodeTypes ) =
                    desugarArgPatterns rawArgPats argCanTys retCanTy bodyExpr
            in
            coreTyResult
                |> Result.andThen
                    (\coreTy ->
                        let
                            -- Lift each arg type in `List.reverse tvars`
                            argCoreTysResult =
                                traverseResult (liftCanType env (List.reverse tvars)) argCanTys

                            retCoreTyResult =
                                liftCanType env (List.reverse tvars) retCanTy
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
                                            , varEnv = List.reverse tvars
                                            , recInfo = Nothing
                                            }
                                    in
                                    if not isSelfRec then
                                        -- Non-recursive: wrap args as Lambdas and lift desugaredBody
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
                                        -- Self-recursive: find structurally decreasing parameter and compile to T.rec
                                        -- with higher-order motive over remaining args (supports accumulator recursion like revAcc!)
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


{-| Compiles a self-recursive Elm function decreasing structurally on its
matched parameter (e.g. `append xs ys`, `revAcc xs acc`, `length xs`) into a
checked `T.rec` with a higher-order motive over the remaining arguments.
-}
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
    -- Inspect top-level `case scrutVar of ...`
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
                                    traverseResult (liftCanType baseCtx.env (List.reverse tvars)) paramCanTys
                                        |> Result.andThen
                                            (\paramCoreTys ->
                                                let
                                                    -- Other args (all args except recArgIdx) go into the higher-order motive!
                                                    otherArgs =
                                                        List.indexedMap (\i ( n, t ) -> ( i, n, t )) (List.map2 Tuple.pair argNames argCoreTys)
                                                            |> List.filter (\( i, _, _ ) -> i /= recArgIdx)

                                                    numArgs =
                                                        List.length argNames

                                                    -- Under all `numArgs` outer Lambdas (depth = numTvars + numArgs):
                                                    -- shift terms that only referenced `tvars` by `+numArgs`.
                                                    shiftOuter t =
                                                        shiftTerm 0 numArgs t

                                                    motiveInner =
                                                        -- Under the motive's own `\_ : scrutCoreTy` (+1 more!)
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

                                                    -- Build one minor branch per constructor of `indDecl`
                                                    ctxWithOuterArgs =
                                                        List.foldl
                                                            (\aName c -> { c | varEnv = aName :: c.varEnv })
                                                            baseCtx
                                                            argNames

                                                    buildMinor ctor =
                                                        buildSelfRecMinor ctxWithOuterArgs selfName recArgIdx indDecl paramCoreTys otherArgs retCoreTy ctor branches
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

                                                                -- Apply `recCall` to the outer `otherArgs`
                                                                appliedRec =
                                                                    List.foldl
                                                                        (\( i, _, _ ) acc -> App acc (Var (numArgs - 1 - i)))
                                                                        recCall
                                                                        otherArgs

                                                                -- Wrap outer argument lambdas (shifting each argCoreTy by its position)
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
    -> Int
    -> K.IndDecl
    -> List Term
    -> List ( Int, String, Term )
    -> Term
    -> K.CtorDecl
    -> List Can.CaseBranch
    -> Result UncertifiedReason Term
buildSelfRecMinor ctxOuter selfName recArgIdx indDecl paramCoreTys otherArgs retCoreTy ctor branches =
    let
        numOuterArgs =
            List.length otherArgs + 1

        -- Find the first branch matching `ctor`
        matched =
            findMatchingBranch ctor branches
    in
    case matched of
        Nothing ->
            Err (UnsupportedConstruct ("no matching branch for constructor '" ++ ctor.name ++ "'"))

        Just ( fieldBinders, branchBody ) ->
            let
                numFields =
                    List.length ctor.args

                -- Instantiate each ctor field type with `paramCoreTys` (shifted to sit under `ctxOuter`)
                instFieldTy fIdx ( _, _, rawArgTy ) =
                    let
                        -- In `ctor.args`, params are at indices `fIdx .. fIdx + numParams - 1`.
                        -- Substitute params with `paramCoreTys` shifted by `numOuterArgs + fIdx`!
                        paramSubst =
                            List.map (shiftTerm 0 (numOuterArgs + fIdx)) paramCoreTys
                    in
                    substParams fIdx paramSubst rawArgTy

                fieldCoreTys =
                    List.indexedMap instFieldTy ctor.args

                -- Recursive fields get IHs of type `otherArgs -> retCoreTy`
                recFieldEntries =
                    List.indexedMap
                        (\fIdx ( fName, ( _, _, rawArgTy ) ) ->
                            if isDirectRecOf indDecl.name rawArgTy then
                                Just ( fName, "$ih_" ++ fName, fIdx )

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
                        (\ihIdx ( _, ihName, _ ) -> ( QMany, ihName, ihCoreTyAt ihIdx ))
                        recFieldEntries

                otherBinders =
                    List.indexedMap
                        (\k ( _, oName, oTy ) ->
                            ( QMany, oName, shiftTerm 0 (numOuterArgs + numFields + numIHs + k) oTy )
                        )
                        otherArgs

                -- Extend `varEnv` with fields, IHs, and re-bound `otherArgs` (shadowing outer otherArgs!)
                varEnvAfterFields =
                    List.foldl (::) ctxOuter.varEnv fieldBinders

                varEnvAfterIHs =
                    List.foldl (\(_, ihName, _) acc -> ihName :: acc) varEnvAfterFields ihBinders

                varEnvAfterOthers =
                    List.foldl (\(_, oName, _) acc -> oName :: acc) varEnvAfterIHs otherBinders

                ihMap =
                    List.map (\( fName, ihName, _ ) -> ( fName, ihName )) recFieldEntries
                        |> Dict.fromList

                branchCtx =
                    { ctxOuter
                        | varEnv = varEnvAfterOthers
                        , recInfo = Just { selfName = selfName, recArgIndex = recArgIdx, recFieldIHs = ihMap }
                    }
            in
            liftExpr branchCtx branchBody
                |> Result.map
                    (\coreBranchBody ->
                        let
                            fieldLamBinders =
                                List.map2 (\n t -> ( QMany, n, t )) fieldBinders fieldCoreTys
                        in
                        wrapLams fieldLamBinders (wrapLams ihBinders (wrapLams otherBinders coreBranchBody))
                    )



-- ====== EXPRESSION LIFTING & PATTERN COMPILATION ======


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

        Can.VarForeign _ name _ ->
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

        Can.Binop "::" _ _ _ hExpr tExpr ->
            case Dict.get info.id ctx.nodeTypes of
                Just (Can.TType _ "List" [ elemCanTy ]) ->
                    liftCanType ctx.env ctx.varEnv elemCanTy
                        |> Result.andThen
                            (\cElemTy ->
                                Result.map2
                                    (\ch ct -> App (App (App (Global "Cons") cElemTy) ch) ct)
                                    (liftExpr ctx hExpr)
                                    (liftExpr ctx tExpr)
                            )

                _ ->
                    Err (UnsupportedConstruct "missing nodeType for (::)")

        Can.Call (A.At _ fnInfo) args ->
            -- Check for structural recursive self-call!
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
            liftCase ctx info.id scrutExpr branches

        Can.If condBranches elseBranch ->
            -- Desugar `if c then t else e` to `Bool.rec`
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
                                                    liftExpr { ctx | varEnv = vName :: ctx.varEnv } body
                                                        |> Result.map (\cBody -> Let vName cValTy cVal cBody)
                                                )
                                    )

                        Nothing ->
                            Err (UnsupportedConstruct "missing nodeType for let binding")

                _ ->
                    Err (UnsupportedConstruct "complex local let not yet lifted")

        Can.LetRec _ _ ->
            Err MutualRecursion

        _ ->
            Err (UnsupportedConstruct "expression form not in total fragment")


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
                                    -- Return type of ctor is the final result after peeling `List.length ctorInfo.ctor.args` arrows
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


{-| Compiles a `case scrut of branches` expression (including nested patterns
via ordered pattern-matrix splitting!) into `T.rec`.
-}
liftCase : LiftCtx -> Int -> Can.Expr -> List Can.CaseBranch -> Result UncertifiedReason Term
liftCase ctx caseNodeId scrutExpr branches =
    case ( Dict.get (exprId scrutExpr) ctx.nodeTypes, Dict.get caseNodeId ctx.nodeTypes ) of
        ( Just scrutCanTy, Just retCanTy ) ->
            case extractInductiveFromCanType ctx.env scrutCanTy of
                Nothing ->
                    Err (UnsupportedConstruct "case scrutinee is not a certified inductive type")

                Just ( indName, indDecl, paramCanTys ) ->
                    Result.map3 (\cScrut cRet cParams -> ( cScrut, cRet, cParams ))
                        (liftExpr ctx scrutExpr)
                        (liftCanType ctx.env ctx.varEnv retCanTy)
                        (traverseResult (liftCanType ctx.env ctx.varEnv) paramCanTys)
                        |> Result.andThen
                            (\( cScrut, cRet, cParams ) ->
                                let
                                    scrutCoreTy =
                                        List.foldl (\a f -> App f a) (Global indName) cParams

                                    motiveTerm =
                                        Lam QMany "_s" scrutCoreTy (shiftTerm 0 1 cRet)

                                    buildBranchMinor ctor =
                                        buildCaseMinor ctx indDecl paramCanTys cParams retCanTy cRet ctor branches
                                in
                                traverseResult buildBranchMinor indDecl.ctors
                                    |> Result.map
                                        (\minors ->
                                            Rec
                                                { indName = indName
                                                , motiveLevel = LType 0
                                                , params = cParams
                                                , motive = motiveTerm
                                                , minors = minors
                                                , indices = []
                                                , major = cScrut
                                                }
                                        )
                            )

        _ ->
            Err (UnsupportedConstruct "missing nodeType for case expression")


buildCaseMinor :
    LiftCtx
    -> K.IndDecl
    -> List (Can.Type Name)
    -> List Term
    -> Can.Type Name
    -> Term
    -> K.CtorDecl
    -> List Can.CaseBranch
    -> Result UncertifiedReason Term
buildCaseMinor ctx indDecl paramCanTys paramCoreTys retCanTy retCoreTy ctor branches =
    case findMatchingBranchNested ctor branches of
        Nothing ->
            Err (UnsupportedConstruct ("non-exhaustive case for '" ++ ctor.name ++ "'"))

        Just ( fieldNames, nestedCases, branchBody ) ->
            let
                numFields =
                    List.length ctor.args

                fieldCoreTys =
                    List.indexedMap
                        (\fIdx ( _, _, rawArgTy ) ->
                            substParams fIdx (List.map (shiftTerm 0 fIdx) paramCoreTys) rawArgTy
                        )
                        ctor.args

                recFieldCount =
                    List.filter (\( _, _, rawArgTy ) -> isDirectRecOf indDecl.name rawArgTy) ctor.args
                        |> List.length

                ihBinders =
                    List.indexedMap
                        (\ihIdx _ ->
                            ( QMany, "_ih" ++ String.fromInt ihIdx, shiftTerm 0 (numFields + ihIdx) retCoreTy )
                        )
                        (List.range 0 (recFieldCount - 1))

                varEnvAfterFields =
                    List.foldl (::) ctx.varEnv fieldNames

                varEnvAfterIHs =
                    List.foldl (\( _, ihName, _ ) acc -> ihName :: acc) varEnvAfterFields ihBinders

                ( innerBody, nestedTypes ) =
                    List.foldr
                        (\( fName, subPat, subCanTy ) ( accExpr, accTypes ) ->
                            let
                                caseId =
                                    -3000 - Dict.size accTypes

                                scrutId =
                                    caseId - 1

                                instSubCanTy =
                                    let
                                        paramNames =
                                            List.map (\( _, n, _ ) -> n) indDecl.params
                                    in
                                    substCanType (Dict.fromList (List.map2 Tuple.pair paramNames paramCanTys)) subCanTy
                            in
                            ( A.At A.zero
                                { id = caseId
                                , node =
                                    Can.Case (A.At A.zero { id = scrutId, node = Can.VarLocal fName })
                                        [ Can.CaseBranch subPat accExpr ]
                                }
                            , accTypes
                                |> Dict.insert caseId retCanTy
                                |> Dict.insert scrutId instSubCanTy
                            )
                        )
                        ( branchBody, Dict.empty )
                        nestedCases

                bodyCtx =
                    { ctx
                        | varEnv = varEnvAfterIHs
                        , nodeTypes = Dict.union nestedTypes ctx.nodeTypes
                    }
            in
            liftExpr bodyCtx innerBody
                |> Result.map
                    (\cBody ->
                        let
                            fieldLamBinders =
                                List.map2 (\n t -> ( QMany, n, t )) fieldNames fieldCoreTys
                        in
                        wrapLams fieldLamBinders (wrapLams ihBinders cBody)
                    )



-- ====== PATTERN MATCHING HELPERS ======


findMatchingBranch : K.CtorDecl -> List Can.CaseBranch -> Maybe ( List String, Can.Expr )
findMatchingBranch ctor branches =
    case branches of
        [] ->
            Nothing

        (Can.CaseBranch pat body) :: rest ->
            case matchSimpleCtorPattern ctor pat of
                Just binders ->
                    Just ( binders, body )

                Nothing ->
                    findMatchingBranch ctor rest


findMatchingBranchNested : K.CtorDecl -> List Can.CaseBranch -> Maybe ( List String, List ( String, Can.Pattern, Can.Type Name ), Can.Expr )
findMatchingBranchNested ctor branches =
    case branches of
        [] ->
            Nothing

        (Can.CaseBranch pat body) :: rest ->
            case matchCtorPatternNested ctor pat of
                Just res ->
                    Just ( res.fieldNames, res.nested, body )

                Nothing ->
                    findMatchingBranchNested ctor rest


matchSimpleCtorPattern : K.CtorDecl -> Can.Pattern -> Maybe (List String)
matchSimpleCtorPattern ctor (A.At _ pInfo) =
    case pInfo.node of
        Can.PAnything ->
            Just (List.indexedMap (\i _ -> "_wild" ++ String.fromInt i) ctor.args)

        Can.PVar v ->
            -- Only valid if ctor has 0 args or handled as wildcard
            if List.isEmpty ctor.args then
                Just []

            else
                Nothing

        Can.PList [] ->
            if ctor.name == "Nil" then
                Just []

            else
                Nothing

        Can.PCons (A.At _ hInfo) (A.At _ tInfo) ->
            if ctor.name == "Cons" then
                case ( patVarName hInfo.node, patVarName tInfo.node ) of
                    ( Just h, Just t ) ->
                        Just [ h, t ]

                    _ ->
                        Nothing

            else
                Nothing

        Can.PTuple (A.At _ aInfo) (A.At _ bInfo) Nothing ->
            if ctor.name == "MkPair" then
                case ( patVarName aInfo.node, patVarName bInfo.node ) of
                    ( Just a, Just b ) ->
                        Just [ a, b ]

                    _ ->
                        Nothing

            else
                Nothing

        Can.PBool _ b ->
            if (b && ctor.name == "True") || (not b && ctor.name == "False") then
                Just []

            else
                Nothing

        Can.PUnit ->
            if ctor.name == "TT" then
                Just []

            else
                Nothing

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
                sequenceMaybes names

            else
                Nothing

        _ ->
            Nothing


matchCtorPatternNested : K.CtorDecl -> Can.Pattern -> Maybe { fieldNames : List String, nested : List ( String, Can.Pattern, Can.Type Name ) }
matchCtorPatternNested ctor (A.At _ pInfo) =
    case matchSimpleCtorPattern ctor (A.At A.zero pInfo) of
        Just names ->
            Just { fieldNames = names, nested = [] }

        Nothing ->
            case pInfo.node of
                Can.PCtor r ->
                    if r.name == ctor.name then
                        let
                            step i (Can.PatternCtorArg _ argCanTy ((A.At _ subInfo) as subPat)) =
                                case subInfo.node of
                                    Can.PVar v ->
                                        ( v, Nothing )

                                    Can.PAnything ->
                                        ( "_f" ++ String.fromInt i, Nothing )

                                    _ ->
                                        let
                                            f =
                                                "$nf" ++ String.fromInt i
                                        in
                                        ( f, Just ( f, subPat, argCanTy ) )

                            pairs =
                                List.indexedMap step r.args
                        in
                        Just
                            { fieldNames = List.map Tuple.first pairs
                            , nested = List.filterMap Tuple.second pairs
                            }

                    else
                        Nothing

                _ ->
                    Nothing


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
        Can.TType _ name args ->
            let
                coreName =
                    mapCoreTypeName name
            in
            K.lookupInd coreName env |> Maybe.map (\ind -> ( coreName, ind, args ))

        Can.TTuple a b Nothing ->
            K.lookupInd "Pair" env |> Maybe.map (\ind -> ( "Pair", ind, [ a, b ] ))

        Can.TUnit ->
            K.lookupInd "Unit" env |> Maybe.map (\ind -> ( "Unit", ind, [] ))

        Can.TAlias _ _ _ (Can.Filled inner) ->
            extractInductiveFromCanType env inner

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
                        -- Param index from left: `(numParams - 1) - (i - depth)`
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
    List.foldr (\x acc -> Maybe.map2 (::) x acc) (Just []) xs

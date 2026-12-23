module FormElm.Bridge exposing
    ( Certification(..)
    , UncertifiedReason(..)
    , BridgeResult
    , liftModule
    , liftModel
    , liftWithIndexed
    , select
    , liftSelected
    , liftCanType
    , liftExpression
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

import Compiler.Canonicalize.Type as CanonicalType
import Compiler.Core.Annotation as A
import Compiler.Core.Name exposing (Name)
import Compiler.Elm.ModuleName as ModuleName
import Compiler.IR.Canonical as Can
import Compiler.IR.Canonical.Alias as Alias
import Data.Graph as Graph
import Data.Map
import Dict exposing (Dict)
import FormElm.Bounds as Bounds
import FormElm.Characters as Characters
import FormElm.Literal as Literal
import FormElm.Elab as Elab
import FormElm.Equality as Equality
import FormElm.Interfaces as Interfaces
import FormElm.Machine as Machine
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError)
import FormElm.Kernel.Term as Term exposing (Level(..), Quantity(..), Term(..), listGet)
import FormElm.Names as Names
import Set exposing (Set)


type UncertifiedReason
    = NonPositiveType String
    | MutualRecursion
    | NonStructuralRecursion
    | UsesDebug String
    | UsesUncertified String
    | UnsupportedConstruct String
    | KernelRejected KernelError


type Certification
    = CertifiedTotal
    | Uncertified UncertifiedReason


type alias BridgeResult =
    { env : K.VerifiedEnv
    , certifications : Dict String Certification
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
    List ( Name, K.IndDecl )
    -> K.VerifiedEnv
    -> Can.Module
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> BridgeResult
liftWithIndexed =
    lift Bounds.check


{-| Bootstrapping the unbounded model itself has no machine Int projection.
Only Verify.initialize uses this entry point, on embedded Elm sources.
-}
liftModel :
    K.VerifiedEnv
    -> Can.Module
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> BridgeResult
liftModel =
    lift Ok []


lift :
    (K.DefDecl -> Result String K.DefDecl)
    -> List ( Name, K.IndDecl )
    -> K.VerifiedEnv
    -> Can.Module
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> BridgeResult
lift bounds indexed env0 (Can.Module modData) annotations nodeTypes =
    let
        -- 0. Intern every closed record shape referenced in the module
        ( envWithRecords, recordIssues ) =
            internModuleRecords env0 modData.unions modData.aliases annotations nodeTypes

        -- A single component may contain both indexed and ordinary
        -- families. The erased Elm union supplies its runtime shape,
        -- while the indexed declaration supplies the logical fields.
        indexedByName =
            Dict.fromList indexed

        groups =
            unionGroups modData.name modData.unions indexed

        checkFamily env members ( name, union ) =
            let
                key =
                    Names.typeKey modData.name name
            in
            case Dict.get name indexedByName of
                Just decl ->
                    Ok decl

                Nothing ->
                    if name == "Empty" || name == "Nat" then
                        Err (UnsupportedConstruct ("type '" ++ name ++ "' collides with FormElm builtin"))

                    else
                        liftUnion modData.name env members key union

        validateErasure ( name, union ) result =
            result
                |> Result.andThen
                    (\env ->
                        case Dict.get name indexedByName of
                            Just decl ->
                                if unionMatchesErasure env union decl then
                                    Ok env

                                else
                                    Err (UnsupportedConstruct ("erasure of '" ++ name ++ "' differs from its indexed declaration"))

                            Nothing ->
                                Ok env
                    )

        checkGroup env group =
            let
                members =
                    List.map (Tuple.first >> Names.typeKey modData.name) group

                checkAll () =
                    traverseResult (checkFamily env members) group
                        |> Result.andThen (K.checkInductives env >> Result.mapError (K.errorToString >> NonPositiveType))
                        |> (\result -> List.foldl validateErasure result group)
            in
            case group of
                [ ( "Nat", union ) ] ->
                    if not (Dict.member "Nat" indexedByName) && Names.matchesBuiltinNat modData.name union then
                        K.checkDef env { name = Names.typeKey modData.name "Nat", ty = Sort (LType 0), body = Global "Nat", transparent = True }
                            |> Result.mapError KernelRejected

                    else
                        checkAll ()

                _ ->
                    checkAll ()

        install group ( env, certs ) =
            case checkGroup env group of
                Err reason ->
                    ( env, List.foldl (\( name, _ ) -> Dict.insert name (Uncertified reason)) certs group )

                Ok next ->
                    let
                        certify ( name, _ ) acc =
                            if Dict.member name indexedByName then
                                acc

                            else
                                Dict.insert name CertifiedTotal acc
                    in
                    ( next, List.foldl certify certs group )

        ( envAfterUnions, unionCerts ) =
            List.foldl install ( envWithRecords, recordIssues ) groups

        -- 1.5. Register closed `type alias` definitions as transparent Core type defs
        ( envAfterAliases, typeCerts ) =
            liftAliases modData.name envAfterUnions unionCerts modData.aliases

        -- 2. Lift top-level decls in source/canonical order
        ( finalEnv, finalCerts ) =
            liftDecls bounds modData.name modData.decls annotations nodeTypes envAfterAliases typeCerts
    in
    { env = finalEnv, certifications = finalCerts }



-- ====== CLOSED RECORD INTERNING ======


internModuleRecords :
    K.VerifiedEnv
    -> Dict Name Can.Union
    -> Dict Name Can.Alias
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> ( K.VerifiedEnv, Dict String Certification )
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
        (\indName sortedFields ( env, issues ) ->
            let
                shape =
                    buildRecordIndDecl sortedFields
            in
            case K.lookupInd indName env of
                Just existing ->
                    if existing == shape then
                        ( env, issues )

                    else
                        ( env, Dict.insert indName (Uncertified (UnsupportedConstruct "conflicting record shape")) issues )

                Nothing ->
                    case K.checkInductive env shape of
                        Ok nextEnv ->
                            ( nextEnv, issues )

                        Err err ->
                            ( env, Dict.insert indName (Uncertified (KernelRejected err)) issues )
        )
        ( env0, Dict.empty )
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


{-| Recover the real dependency graph including aliases and erased
indices. Keep independent declarations in source inventory order so an
unrelated cycle cannot move already reviewed proof obligations.
-}
unionGroups : ModuleName.Canonical -> Dict Name Can.Union -> List ( Name, K.IndDecl ) -> List (List ( Name, Can.Union ))
unionGroups home unions indexed =
    let
        refs ty =
            case ty of
                Can.TLambda _ a b ->
                    refs a ++ refs b

                Can.TVar _ ->
                    []

                Can.TType owner name args ->
                    if home == owner then
                        name :: List.concatMap refs args

                    else
                        List.concatMap refs args

                Can.TTuple a b maybeC ->
                    refs a ++ refs b ++ (maybeC |> Maybe.map refs |> Maybe.withDefault [])

                Can.TRecord fields _ ->
                    Dict.values fields |> List.concatMap (\(Can.FieldType _ ft) -> refs ft)

                Can.TAlias _ _ _ (Can.Filled t) ->
                    refs t

                Can.TAlias _ _ args (Can.Holey t) ->
                    refs (substCanType (Dict.fromList args) t)

                Can.TUnit ->
                    []

        logical =
            Dict.fromList indexed

        names =
            List.map Tuple.first indexed ++ List.filter (\n -> not (Dict.member n logical)) (Dict.keys unions)

        edges ( name, (Can.Union u) ) =
            let
                ordinary =
                    List.concatMap (\(Can.Ctor c) -> List.concatMap refs c.args) u.alts

                erased =
                    case Dict.get name logical of
                        Just decl ->
                            List.filter (\n -> K.mentionsFamily (Names.typeKey home n) decl) names

                        Nothing ->
                            []
            in
            ( name, name, ordinary ++ erased )

        nodes =
            List.map edges (Dict.toList unions)

        membership component =
            case component of
                Graph.AcyclicSCC node ->
                    [ ( node, [ node ] ) ]

                Graph.CyclicSCC root rest ->
                    let
                        keys =
                            List.sort (root :: rest)
                    in
                    List.map (\key -> ( key, keys )) keys

        groups =
            Dict.fromList (List.concatMap membership (Graph.stronglyConnComp nodes))

        deps =
            Dict.fromList (List.map (\( n, _, ds ) -> ( n, ds )) nodes)

        visit name (( visited, acc ) as state) =
            if Set.member name visited then
                state

            else
                case Dict.get name groups of
                    Nothing ->
                        state

                    Just keys ->
                        let
                            group =
                                List.filterMap (\n -> Dict.get n unions |> Maybe.map (Tuple.pair n)) keys

                            references =
                                List.concatMap (\n -> Dict.get n deps |> Maybe.withDefault []) keys

                            ( done, before ) =
                                List.foldl visit ( List.foldl Set.insert visited keys, acc ) references
                        in
                        ( done, group :: before )
    in
    List.foldl visit ( Set.empty, [] ) names |> Tuple.second |> List.reverse


liftUnion : ModuleName.Canonical -> K.VerifiedEnv -> List Name -> Name -> Can.Union -> Result UncertifiedReason K.IndDecl
liftUnion home env members uName (Can.Union u) =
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
                            liftCanTypeInGroup env members varEnv argTy
                                |> Result.andThen
                                    (\coreTy ->
                                        liftArgs rest (idx + 1) (( QMany, "x" ++ String.fromInt idx, coreTy ) :: acc)
                                    )
            in
            liftArgs c.args 0 []
                |> Result.map (\coreArgs -> { name = Names.valueKey home c.name, args = coreArgs, indexArgs = [] })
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



liftAliases : ModuleName.Canonical -> K.VerifiedEnv -> Dict Name Certification -> Dict Name Can.Alias -> ( K.VerifiedEnv, Dict Name Certification )
liftAliases home env0 certs0 aliases =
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
                    case K.checkDef accEnv { name = Names.typeKey home aName, ty = aliasTy, body = aliasBody, transparent = True }
                        |> Result.mapError KernelRejected
                        |> Result.andThen (liftAliasConstructor home aName tvars bodyCanTy coreBody) of
                        Ok nextEnv ->
                            ( nextEnv, Dict.insert aName CertifiedTotal certs )

                        Err err ->
                            ( accEnv, Dict.insert aName (Uncertified err) certs )

                Err reason ->
                    ( accEnv, Dict.insert aName (Uncertified reason) certs )
        )
        ( env0, certs0 )
        aliases


{-| Elm takes arguments in declaration order. The interned record shape
orders fields by name. Compute the permutation once from the alias, before
the type solver drops source positions.
-}
liftAliasConstructor : ModuleName.Canonical -> Name -> List Name -> Can.Type Name -> Term -> K.VerifiedEnv -> Result UncertifiedReason K.VerifiedEnv
liftAliasConstructor home name tvars source result env =
    case source of
        Can.TRecord fields Nothing ->
            let
                sorted =
                    Dict.toList fields |> List.sortBy Tuple.first

                count =
                    List.length sorted

                varEnv =
                    List.map (\v -> "$tv_" ++ v) (List.reverse tvars)

                field ( n, Can.FieldType position ty ) =
                    liftCanType env varEnv ty |> Result.map (\t -> { name = n, index = position, ty = t })

                constructor args =
                    let
                        params =
                            List.map (\v -> ( QZero, v, Sort (LType 0) )) tvars

                        binders =
                            params ++ (args |> List.sortBy .index |> List.map (\a -> ( QMany, a.name, Term.shiftAbove 0 a.index a.ty )))

                        types =
                            List.map (\a -> Term.shiftAbove 0 count a.ty) args

                        values =
                            List.map (\a -> Var (count - a.index - 1)) args

                        ctor =
                            Global (Elab.recordCtorName (List.map .name args))
                    in
                    if List.sort (List.map .index args) /= List.range 0 (count - 1) then
                        Err (UnsupportedConstruct ("invalid field order for " ++ name))

                    else
                        K.checkDef env
                            { name = Names.valueKey home name
                            , ty = List.foldr (\( q, n, t ) -> Pi q n t) (Term.shiftAbove 0 count result) binders
                            , body = wrapLams binders (List.foldl (\a fn -> App fn a) ctor (types ++ values))
                            , transparent = True
                            }
                            |> Result.mapError KernelRejected
            in
            traverseResult field sorted |> Result.andThen constructor

        _ ->
            Ok env


-- ====== CANONICAL TYPE LIFTING ======


liftCanType : K.VerifiedEnv -> List String -> Can.Type Name -> Result UncertifiedReason Term
liftCanType env varEnv ty =
    liftCanTypeInGroup env [] varEnv ty


liftCanTypeInGroup : K.VerifiedEnv -> List Name -> List String -> Can.Type Name -> Result UncertifiedReason Term
liftCanTypeInGroup env members varEnv ty =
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
            liftCanTypeInGroup env members varEnv dom
                |> Result.andThen
                    (\cDom ->
                        liftCanTypeInGroup env members ("_" :: varEnv) cod
                            |> Result.map (\cCod -> Pi QMany "_" cDom cCod)
                    )

        Can.TUnit ->
            Ok (Global "Unit")

        Can.TTuple a b Nothing ->
            liftCanTypeInGroup env members varEnv a
                |> Result.andThen
                    (\ca ->
                        liftCanTypeInGroup env members varEnv b
                            |> Result.map (\cb -> App (App (Global "Pair") ca) cb)
                    )

        Can.TTuple a b (Just c) ->
            Result.map3
                (\ca cb cc -> App (App (App (Global "Triple") ca) cb) cc)
                (liftCanTypeInGroup env members varEnv a)
                (liftCanTypeInGroup env members varEnv b)
                (liftCanTypeInGroup env members varEnv c)

        Can.TType home name args ->
            let
                coreName =
                    Names.typeName env home name
            in
            if List.member coreName members || K.lookupInd coreName env /= Nothing || K.lookupOpaque coreName env /= Nothing then
                traverseResult (liftCanTypeInGroup env members varEnv) args
                    |> Result.map (\cArgs -> List.foldl (\a f -> App f a) (Global coreName) cArgs)

            else
                Err (UsesUncertified name)

        Can.TAlias _ _ _ (Can.Filled inner) ->
            liftCanTypeInGroup env members varEnv inner

        Can.TAlias _ _ args (Can.Holey inner) ->
            let
                substDict =
                    Dict.fromList args
            in
            liftCanTypeInGroup env members varEnv (substCanType substDict inner)

        Can.TRecord fields Nothing ->
            let
                sorted =
                    Dict.toList fields |> List.sortBy Tuple.first

                indName =
                    Elab.recordIndName (List.map Tuple.first sorted)
            in
            if K.lookupInd indName env /= Nothing then
                traverseResult (\( _, Can.FieldType _ ft ) -> liftCanTypeInGroup env members varEnv ft) sorted
                    |> Result.map (\cFieldTys -> List.foldl (\a f -> App f a) (Global indName) cFieldTys)

            else
                Err (UnsupportedConstruct ("record shape '" ++ indName ++ "' not interned"))

        Can.TRecord _ (Just _) ->
            Err (UnsupportedConstruct "extensible records not yet lifted")


{-| Compare every retained constructor field in the parameter context.
The ordinary Elm solver cannot detect a wrong type produced by erasure
when no consumer inspects that field.
-}
unionMatchesErasure : K.VerifiedEnv -> Can.Union -> K.IndDecl -> Bool
unionMatchesErasure env (Can.Union u) ind =
    let
        params =
            List.map ((++) "$tv_") (List.reverse u.vars)

        field i ( q, _, ty ) =
            if q == QZero then
                Nothing

            else
                Just (projectField env i ty)

        matches (Can.Ctor c) ctor =
            let
                expected =
                    List.indexedMap field ctor.args |> List.filterMap identity

                actual =
                    List.map (liftCanType env params >> Result.toMaybe) c.args
            in
            c.name == Names.local ctor.name
                && List.all ((/=) Nothing) expected
                && actual == expected
    in
    List.length u.vars == List.length ind.params
        && List.length u.alts == List.length ind.ctors
        && List.all identity (List.map2 matches u.alts ind.ctors)


projectField : K.VerifiedEnv -> Int -> Term -> Maybe Term
projectField env offset fieldType =
    let
        -- Elm's canonical type expands aliases. Compare the same shape
        -- on the indexed side, including any applied type parameters.
        ty =
            Elab.unfoldTypeAlias env fieldType
    in
    case ty of
        Var i ->
            if i >= offset then
                Just (Var (i - offset))

            else
                Nothing

        Pi QZero _ _ result ->
            projectField env (offset + 1) result

        Pi _ _ arg result ->
            Maybe.map2 (Pi QMany "_")
                (projectField env offset arg)
                (projectField env (offset + 1) result |> Maybe.map (Term.shiftAbove 0 1))

        _ ->
            case K.unrollApp ty of
                ( Global name, args ) ->
                    K.lookupInd name env
                        |> Maybe.andThen
                            (\family ->
                                List.take (List.length family.params) args
                                    |> List.foldl
                                        (\arg fn -> Maybe.map2 App fn (projectField env offset arg))
                                        (Just (Global name))
                            )

                _ ->
                    Nothing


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


{-| Keep a whole recursive component together. Projected definitions
already have a checked core body, so never lift their generated Elm as
an independent claim about the source.
-}
select : (Name -> Bool) -> Can.Module -> Can.Module
select include (Can.Module data) =
    let
        keep def =
            include (defName def)

        go decls =
            case decls of
                Can.SaveTheEnvironment ->
                    Can.SaveTheEnvironment

                Can.Declare def rest ->
                    if keep def then
                        Can.Declare def (go rest)

                    else
                        go rest

                Can.DeclareRec def others rest ->
                    if List.any keep (def :: others) then
                        Can.DeclareRec def others (go rest)

                    else
                        go rest
    in
    Can.Module { data | decls = go data.decls }


liftSelected : Set Name -> Can.Module -> Dict Name (Can.Annotation Name) -> Dict Int (Can.Type Name) -> BridgeResult -> BridgeResult
liftSelected ready modul annotations nodeTypes current =
    if Set.isEmpty ready then
        current

    else
        let
            (Can.Module data) =
                select (\n -> Set.member n ready) modul

            ( env, certs ) =
                liftDecls Bounds.check data.name data.decls annotations nodeTypes current.env current.certifications
        in
        BridgeResult env certs


liftDecls :
    (K.DefDecl -> Result String K.DefDecl)
    -> ModuleName.Canonical
    -> Can.Decls
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> K.VerifiedEnv
    -> Dict String Certification
    -> ( K.VerifiedEnv, Dict String Certification )
liftDecls bounds home decls annotations nodeTypes env certs =
    let
        declare recursive def rest =
            let
                name =
                    defName def

                checked =
                    liftOneDef recursive Dict.empty env annotations nodeTypes def
                        |> Result.andThen (bounds >> Result.mapError UnsupportedConstruct)
                        |> Result.andThen (\d -> K.checkDef env { d | name = Names.valueKey home name } |> Result.mapError KernelRejected)
            in
            case checked of
                Ok next ->
                    liftDecls bounds home rest annotations nodeTypes next (Dict.insert name CertifiedTotal certs)

                Err NonStructuralRecursion ->
                    if recursive then
                        recursiveGroup [ def ] rest

                    else
                        liftDecls bounds home rest annotations nodeTypes env (Dict.insert name (Uncertified NonStructuralRecursion) certs)

                Err reason ->
                    liftDecls bounds home rest annotations nodeTypes env (Dict.insert name (Uncertified reason) certs)

        recursiveGroup defs rest =
            let
                onEach status =
                    List.foldl (\def -> Dict.insert (defName def) status) certs defs

                signature def =
                    let
                        name =
                            defName def
                    in
                    Dict.get name annotations
                        |> Result.fromMaybe (UsesUncertified name)
                        |> Result.andThen (liftAnnotation env)
                        |> Result.map (Tuple.pair (Names.valueKey home name))

                body signatures def =
                    liftOneDef False signatures env annotations nodeTypes def
                        |> Result.map (\d -> { d | name = Names.valueKey home d.name })
                        |> Result.andThen (bounds >> Result.mapError UnsupportedConstruct)

                checked =
                    traverseResult signature defs
                        |> Result.andThen (\pairs -> traverseResult (body (Dict.fromList pairs)) defs)
                        |> Result.andThen (K.checkRecursive env >> Result.mapError KernelRejected)
            in
            case checked of
                Ok next ->
                    liftDecls bounds home rest annotations nodeTypes next (onEach CertifiedTotal)

                Err reason ->
                    liftDecls bounds home rest annotations nodeTypes env (onEach (Uncertified reason))
    in
    case decls of
        Can.SaveTheEnvironment ->
            ( env, certs )

        Can.Declare def rest ->
            declare False def rest

        Can.DeclareRec def [] rest ->
            declare True def rest

        Can.DeclareRec first others rest ->
            recursiveGroup (first :: others) rest


defName : Can.Def -> Name
defName def =
    case def of
        Can.Def (A.At _ n) _ _ ->
            n

        Can.TypedDef (A.At _ n) _ _ _ _ ->
            n


liftAnnotation : K.VerifiedEnv -> Can.Annotation Name -> Result UncertifiedReason Term
liftAnnotation env (Can.Forall freeVars fullCanTy) =
    let
        names =
            Dict.keys freeVars |> List.sort
    in
    liftCanType env (List.map ((++) "$tv_") (List.reverse names)) fullCanTy
        |> Result.map (\inner -> List.foldr (\tv acc -> Pi QZero tv (Sort (LType 0)) acc) inner names)


liftOneDef :
    Bool
    -> Dict String Term
    -> K.VerifiedEnv
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> Can.Def
    -> Result UncertifiedReason K.DefDecl
liftOneDef isSelfRec group env annotations nodeTypes def =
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
                    liftAnnotation env (Can.Forall freeVars fullCanTy)

                ( argNames, desugaredBody, extraNodeTypes ) =
                    desugarArgPatterns rawArgPats argCanTys retCanTy bodyExpr
            in
            coreTyResult
                |> Result.andThen
                    (\coreTy ->
                        let
                            argCoreTysResult =
                                liftBinderTypes (liftCanType env tvarEnv) argNames argCanTys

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
                                            , nodeTypes = Dict.union extraNodeTypes nodeTypes
                                            , varEnv = tvarEnv
                                            , schemes = Dict.empty
                                            , group = group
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
                                                                (\i ( n, t ) -> ( QMany, n, Term.shiftAbove 0 i t ))
                                                                (List.map2 Tuple.pair argNames argCoreTys)

                                                        withArgs =
                                                            wrapLams argBinders coreBody

                                                        withTvars =
                                                            List.foldr (\tv acc -> Lam QZero tv (Sort (LType 0)) acc) withArgs tvars
                                                    in
                                                    { name = name
                                                    , ty = resultWithIndices env coreTy withTvars
                                                    , body = withTvars
                                                    , transparent = True
                                                    }
                                                )

                                    else
                                        liftSelfRecDef lCtx name tvars argNames argCanTys argCoreTys retCoreTy desugaredBody
                                            |> Result.map (\coreBody -> { name = name, ty = coreTy, body = coreBody, transparent = True })
                                )
                    )


{-| A named intermediate result should retain the same indices as an
inline call. Only refine an indexed result if erasing the inferred type
agrees with the solved Elm signature. The kernel checks the proposed
signature and its implementation together.
-}
resultWithIndices : K.VerifiedEnv -> Term -> Term -> Term
resultWithIndices env solved body =
    let
        indexedResult ty =
            case ty of
                Pi _ _ _ result ->
                    indexedResult result

                _ ->
                    case K.unrollApp ty of
                        ( Global name, _ ) ->
                            K.lookupInd name env |> Maybe.map (.indices >> List.isEmpty >> not) |> Maybe.withDefault False

                        _ ->
                            False
    in
    if indexedResult solved then
        case Elab.inferCoreInElabCtx env Elab.emptyElabCtx body of
            Ok actual ->
                if Elab.elmShape env actual == Elab.elmShape env solved then
                    actual

                else
                    solved

            Err _ ->
                solved

    else
        solved


{-| Follow aliases at each source parameter, as canonicalization does.
Stop at the last pattern so a partial application stays partial.
-}
peelCanArrows : Int -> Can.Type Name -> ( List (Can.Type Name), Can.Type Name )
peelCanArrows n ty =
    if n <= 0 then
        ( [], ty )

    else
        case Alias.iteratedDealias ty of
            Can.TLambda _ dom cod ->
                let
                    ( restArgs, ret ) =
                        peelCanArrows (n - 1) cod
                in
                ( dom :: restArgs, ret )

            _ ->
                ( [], ty )


{-| The body sees every pattern in scope. A shorter list of types would
make List.map2 drop binders, changing what the body's indices refer to.
-}
liftBinderTypes : (Can.Type Name -> Result UncertifiedReason Term) -> List String -> List (Can.Type Name) -> Result UncertifiedReason (List Term)
liftBinderTypes liftType names types =
    if List.length names == List.length types then
        traverseResult liftType types

    else
        Err (UnsupportedConstruct "The solved type has fewer arrows than the source has parameters.")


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
    , nodeTypes : Dict Int (Can.Type Name)
    , varEnv : List String
    , schemes : Dict Int Term
    , group : Dict String Term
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
                                    traverseResult (liftCanType baseCtx.env baseCtx.varEnv) paramCanTys
                                        |> Result.andThen
                                            (\paramCoreTys ->
                                                let
                                                    otherArgs =
                                                        List.indexedMap (\i ( n, t ) -> ( i, n, t )) (List.map2 Tuple.pair argNames argCoreTys)
                                                            |> List.filter (\( i, _, _ ) -> i /= recArgIdx)

                                                    numArgs =
                                                        List.length argNames

                                                    shiftOuter t =
                                                        Term.shiftAbove 0 numArgs t

                                                    motiveInner =
                                                        let
                                                            otherCount =
                                                                List.length otherArgs
                                                        in
                                                        List.indexedMap
                                                            (\k ( _, oName, oTy ) ->
                                                                ( QMany, oName, Term.shiftAbove 0 (numArgs + 1 + k) oTy )
                                                            )
                                                            otherArgs
                                                            |> List.foldr
                                                                (\( q, n, t ) acc -> Pi q n t acc)
                                                                (Term.shiftAbove 0 (numArgs + 1 + otherCount) retCoreTy)

                                                    motiveTerm =
                                                        Lam QMany "_scrut" (shiftOuter scrutCoreTy) motiveInner

                                                    ctxWithOuterArgs =
                                                        List.foldl
                                                            (\aName c -> { c | varEnv = aName :: c.varEnv })
                                                            baseCtx
                                                            argNames

                                                    buildMinor ctor =
                                                        buildSelfRecMinor ctxWithOuterArgs selfName scrutName recArgIdx indDecl scrutCanTy paramCanTys scrutCoreTy paramCoreTys otherArgs retCoreTy ctor branches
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
                                                                        (\i ( n, t ) -> ( QMany, n, Term.shiftAbove 0 i t ))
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
    -> Can.Type Name
    -> List (Can.Type Name)
    -> Term
    -> List Term
    -> List ( Int, String, Term )
    -> Term
    -> K.CtorDecl
    -> List Can.CaseBranch
    -> Result UncertifiedReason Term
buildSelfRecMinor ctxOuter selfName scrutName recArgIdx indDecl scrutCanTy paramCanTys scrutCoreTy paramCoreTys otherArgs retCoreTy ctor branches =
    let
        numOuterArgs =
            List.length otherArgs + 1

        -- Pattern names enter the scope only when the source row wins.
        -- The synthetic fields cannot collide with an Elm identifier.
        fieldBinders =
            List.indexedMap (\i _ -> "$field_" ++ String.fromInt i) ctor.args

        numFields =
            List.length ctor.args

        instFieldTy fIdx ( q, _, rawArgTy ) =
            let
                paramSubst =
                    List.map (Term.shiftAbove 0 numOuterArgs) paramCoreTys
            in
            ( q, Term.substitute fIdx paramSubst rawArgTy )

        fieldCoreTys =
            List.indexedMap instFieldTy ctor.args

        recFieldEntries =
            List.map
                (\( fName, ( q, _, rawArgTy ) ) ->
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
                    ( QMany, oName, Term.shiftAbove 0 (baseShift + k) oTy )
                )
                otherArgs
                |> List.foldr
                    (\( q, n, t ) acc -> Pi q n t acc)
                    (Term.shiftAbove 0 (baseShift + List.length otherArgs) retCoreTy)

        ihBinders =
            List.indexedMap
                (\ihIdx ( _, ihName, q ) -> ( q, ihName, ihCoreTyAt ihIdx ))
                recFieldEntries

        otherBinders =
            List.indexedMap
                (\k ( _, oName, oTy ) ->
                    ( QMany, oName, Term.shiftAbove 0 (numOuterArgs + numFields + numIHs + k) oTy )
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
                    List.map (Term.shiftAbove 0 totalAdded) paramCoreTys

                fVars =
                    List.range 0 (numFields - 1)
                        |> List.map (\j -> Var (numOthers + numIHs + (numFields - 1 - j)))
            in
            List.foldl (\a f -> App f a) (Global ctor.name) (pHere ++ fVars)

        scrutTyHere =
            Term.shiftAbove 0 (numOuterArgs + numFields + numIHs + numOthers) scrutCoreTy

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

        added =
            numFields + numIHs + numOthers + 1

        column =
            { varName = scrutName
            , canTy = scrutCanTy
            , coreTy = Term.shiftAbove 0 1 scrutTyHere
            }

        rows =
            List.map (\(Can.CaseBranch p b) -> { pats = [ p ], bindings = [], body = b }) branches

        columns =
            fieldColumns added fieldBinders fieldCoreTys (ctorFieldCanTypes indDecl paramCanTys scrutCanTy ctor rows)

        resultTy =
            Term.shiftAbove 0 (numOuterArgs + added) retCoreTy
    in
    Result.map2 Tuple.pair columns (specializeRowsForCtor ctor column 0 rows [])
        |> Result.andThen (\( cols, specialized ) -> compileMatrix branchCtx 0 resultTy cols specialized)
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


{-| Lift the exact argument of a contract, with the same solved types,
implicit arguments and global identities as its implementation.
-}
liftExpression : K.VerifiedEnv -> Dict Int (Can.Type Name) -> List String -> Can.Expr -> Result String Term
liftExpression env nodeTypes varEnv expr =
    liftExpr { env = env, nodeTypes = nodeTypes, varEnv = varEnv, schemes = Dict.empty, group = Dict.empty, recInfo = Nothing } expr
        |> Result.mapError reasonToString


liftExpr : LiftCtx -> Can.Expr -> Result UncertifiedReason Term
liftExpr ctx (A.At _ info) =
    case info.node of
        Can.Str raw ->
            Characters.encode (Literal.Text raw) |> Result.mapError UnsupportedConstruct

        Can.Chr raw ->
            Characters.encode (Literal.Character raw) |> Result.mapError UnsupportedConstruct

        Can.Int n wide ->
            if wide /= Nothing || n < 0 then
                Err (UnsupportedConstruct "Integer literal exceeds the exact Elm range.")

            else
                requireInt ctx info.id
                    |> Result.andThen (\_ -> Machine.encode n |> Result.mapError UnsupportedConstruct)

        Can.Negate inner ->
            requireInt ctx info.id
                |> Result.andThen (\_ -> liftExpr ctx inner)
                |> Result.map (App (Global (Machine.value "negate")))

        Can.VarLocal v ->
            case findIndex v ctx.varEnv of
                Just idx ->
                    case Dict.get (List.length ctx.varEnv - 1 - idx) ctx.schemes of
                        Nothing ->
                            Ok (Var idx)

                        Just signature ->
                            specialize ctx info.id v (Var idx) (Term.shiftAbove 0 (idx + 1) signature) []

                Nothing ->
                    Err (UnsupportedConstruct ("unbound local '" ++ v ++ "'"))

        Can.VarTopLevel home name ->
            if isSelfRef ctx name then
                Err NonStructuralRecursion

            else
                liftReference ctx info.id (Names.valueKey home name) []

        Can.VarForeign home name _ ->
            liftReference ctx info.id (Names.valueName ctx.env home name) []

        Can.VarCtor _ home ctorName _ _ ->
            liftReference ctx info.id (Names.valueName ctx.env home ctorName) []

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
                    liftBinderTypes (liftCanType ctx.env ctx.varEnv) argNames argCanTys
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
                                                        (\i ( n, t ) -> ( QMany, n, Term.shiftAbove 0 i t ))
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

        Can.VarOperator op home operation _ ->
            if knownOperator home op operation then
                liftOperator ctx info.id op

            else
                Err (UnsupportedConstruct ("Unknown operator '" ++ op ++ "'."))

        Can.Binop op home operation _ lExpr rExpr ->
            if not (knownOperator home op operation) then
                Err (UnsupportedConstruct ("operator '" ++ op ++ "' not in total fragment"))

            else
                liftBinop ctx info.id op lExpr rExpr

        Can.Call (A.At _ fnInfo) args ->
            let
                call fnName rInfo =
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
            in
            case ( fnInfo.node, ctx.recInfo ) of
                ( Can.VarForeign home "split" _, _ ) ->
                    if home == ModuleName.string then
                        case args of
                            (A.At _ { node }) :: rest ->
                                case node of
                                    Can.Str raw ->
                                        Result.map2
                                            (\sep items -> List.foldl (\a f -> App f a) (App (Global (Characters.value "splitOn")) sep) items)
                                            (Characters.encode (Literal.Character raw) |> Result.mapError UnsupportedConstruct)
                                            (traverseResult (liftExpr ctx) rest)

                                    _ ->
                                        Err (UnsupportedConstruct "String.split needs a one-character string literal as its separator.")

                            [] ->
                                Err (UnsupportedConstruct "Missing String.split separator.")

                    else
                        liftNormalCall ctx (A.At A.zero fnInfo) args

                ( Can.VarOperator op home operation _, _ ) ->
                    case args of
                        [ left, right ] ->
                            if knownOperator home op operation then
                                liftBinop ctx info.id op left right

                            else
                                Err (UnsupportedConstruct ("Unknown operator '" ++ op ++ "'."))

                        _ ->
                            liftNormalCall ctx (A.At A.zero fnInfo) args

                ( Can.VarTopLevel _ fnName, Just rInfo ) ->
                    call fnName rInfo

                ( Can.VarLocal fnName, Just rInfo ) ->
                    call fnName rInfo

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
                                                    , motive = Lam QMany "_" (Global "Bool") (Term.shiftAbove 0 1 cRetTy)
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

        Can.LetDestruct pattern value body ->
            liftCaseMatrix ctx info.id value [ Can.CaseBranch pattern body ]

        Can.Let def body ->
            liftLocal ctx False def body

        Can.LetRec [ def ] body ->
            liftLocal ctx True def body

        Can.LetRec _ _ ->
            Err MutualRecursion

        _ ->
            Err (UnsupportedConstruct "expression form not in total fragment")


{-| A local definition closes over the enclosing context. Use solved
argument types for both spellings and keep the body of a recursive
binding out of its own scope. Only a checked recursive field can supply
the induction hypothesis for a self call.
-}
liftLocal : LiftCtx -> Bool -> Can.Def -> Can.Expr -> Result UncertifiedReason Term
liftLocal ctx recursive def body =
    let
        ( name, patterns, value ) =
            case def of
                Can.Def (A.At _ n) ps e ->
                    ( n, ps, e )

                Can.TypedDef (A.At _ n) _ typed e _ ->
                    ( n, List.map Tuple.first typed, e )

        prepare full =
            let
                fresh =
                    CanonicalType.addFreeVars Dict.empty full
                        |> Dict.keys
                        |> List.filter (\v -> not (List.member ("$tv_" ++ v) ctx.varEnv))

                quantify binder term =
                    List.foldr (\v -> binder QZero v (Sort (LType 0))) term fresh

                before =
                    List.foldl (\v scope -> ("$tv_" ++ v) :: scope) ctx.varEnv fresh

                localType =
                    liftCanType ctx.env before

                ( args, result ) =
                    peelCanArrows (List.length patterns) full

                ( names, nested, extra ) =
                    desugarArgPatterns patterns args result value

                binderTypes =
                    liftBinderTypes localType names args

                base =
                    { ctx
                        | varEnv = before
                        , nodeTypes = Dict.union extra ctx.nodeTypes
                        , recInfo = pruneRecInfo names ctx.recInfo
                    }

                definition =
                    if recursive then
                        Result.map2 Tuple.pair binderTypes (localType result)
                            |> Result.andThen (\( tys, ret ) -> liftSelfRecDef base name [] names args tys ret nested)

                    else
                        let
                            inner =
                                { base | varEnv = List.reverse names ++ base.varEnv }

                            binders tys =
                                List.map2 Tuple.pair names tys
                                    |> List.indexedMap (\i ( n, t ) -> ( QMany, n, Term.shiftAbove 0 i t ))
                        in
                        Result.map2 (wrapLams << binders) binderTypes (liftExpr inner nested)

                bind ( ty, term ) =
                    let
                        signature =
                            quantify Pi ty

                        -- Store the scheme at a level, so another binder of
                        -- the same name cannot inherit these type arguments.
                        schemes =
                            if List.isEmpty fresh then
                                ctx.schemes

                            else
                                Dict.insert (List.length ctx.varEnv) signature ctx.schemes
                    in
                    liftExpr
                        { ctx
                            | varEnv = name :: ctx.varEnv
                            , recInfo = pruneRecInfo [ name ] ctx.recInfo
                            , schemes = schemes
                        }
                        body
                        |> Result.map (Let name signature (quantify Lam term))
            in
            Result.map2 Tuple.pair (localType full) definition |> Result.andThen bind
    in
    inferLocalFnType ctx patterns value
        |> Result.fromMaybe (UnsupportedConstruct ("Missing solved type for local binding '" ++ name ++ "'."))
        |> Result.andThen prepare


pruneRecInfo : List String -> Maybe RecInfo -> Maybe RecInfo
pruneRecInfo boundNames maybeRec =
    maybeRec
        |> Maybe.map
            (\r ->
                { r | recFieldIHs = List.foldl Dict.remove r.recFieldIHs boundNames }
            )


{-| Only a name bound to a direct structural subterm inherits a recursive
hypothesis. A catch-all bound to the whole scrutinee never gains one.
-}
bindRecField : String -> String -> Maybe RecInfo -> Maybe RecInfo
bindRecField name target =
    Maybe.map
        (\info ->
            let
                ihs =
                    case Dict.get target info.recFieldIHs of
                        Just ih ->
                            Dict.insert name ih info.recFieldIHs

                        Nothing ->
                            Dict.remove name info.recFieldIHs
            in
            { info | recFieldIHs = ihs }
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


liftOperator : LiftCtx -> Int -> String -> Result UncertifiedReason Term
liftOperator ctx id op =
    case Dict.get id ctx.nodeTypes of
        Just (Can.TLambda _ left (Can.TLambda _ right _)) ->
            Result.map2 Tuple.pair
                (liftCanType ctx.env ctx.varEnv left)
                (liftCanType ctx.env ctx.varEnv right)
                |> Result.andThen
                    (\( x, y ) ->
                        if x == y && op == "==" then
                            Equality.function ctx.env x |> Result.mapError UnsupportedConstruct

                        else if x == Global Machine.tipe && y == Global Machine.tipe then
                            Machine.binary op (Var 1) (Var 0)
                                |> Result.mapError UnsupportedConstruct
                                |> Result.map (Lam QMany "x" x << Lam QMany "y" y)

                        else
                            Err (UnsupportedConstruct ("Unsupported operand type for '" ++ op ++ "'."))
                    )

        _ ->
            Err (UnsupportedConstruct ("Missing solved type for '" ++ op ++ "'."))


requireInt : LiftCtx -> Int -> Result UncertifiedReason ()
requireInt ctx id =
    case Dict.get id ctx.nodeTypes of
        Just ty ->
            liftCanType ctx.env ctx.varEnv ty
                |> Result.andThen
                    (\core ->
                        if core == Global Machine.tipe then
                            Ok ()

                        else
                            Err (UnsupportedConstruct "Expected an Int here. Add an Int annotation to fix the numeric type.")
                    )

        Nothing ->
            Err (UnsupportedConstruct "Missing solved type for integer expression.")


knownOperator : ModuleName.Canonical -> String -> String -> Bool
knownOperator home op name =
    if home == ModuleName.list then
        op == "::" && name == "cons"

    else
        home == ModuleName.basics
            && List.member ( op, name )
                [ ( "&&", "and" )
                , ( "||", "or" )
                , ( "|>", "apR" )
                , ( "<|", "apL" )
                , ( "<<", "composeL" )
                , ( ">>", "composeR" )
                , ( "==", "eq" )
                , ( "/=", "neq" )
                , ( "<", "lt" )
                , ( "<=", "le" )
                , ( ">", "gt" )
                , ( ">=", "ge" )
                , ( "++", "append" )
                , ( "*", "mul" )
                , ( "+", "add" )
                , ( "-", "sub" )
                ]


liftBinop : LiftCtx -> Int -> String -> Can.Expr -> Can.Expr -> Result UncertifiedReason Term
liftBinop ctx nodeId op lExpr rExpr =
    case op of
        "::" ->
            case Dict.get nodeId ctx.nodeTypes of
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
            case Dict.get nodeId ctx.nodeTypes of
                Just (Can.TLambda _ domCanTy _) ->
                    Result.map3
                        (\cDom cf cg -> Lam QMany "_cmp" cDom (App (Term.shiftAbove 0 1 cf) (App (Term.shiftAbove 0 1 cg) (Var 0))))
                        (liftCanType ctx.env ctx.varEnv domCanTy)
                        (liftExpr ctx lExpr)
                        (liftExpr ctx rExpr)

                _ ->
                    Err (UnsupportedConstruct "missing nodeType for (<<)")

        ">>" ->
            case Dict.get nodeId ctx.nodeTypes of
                Just (Can.TLambda _ domCanTy _) ->
                    Result.map3
                        (\cDom cf cg -> Lam QMany "_cmp" cDom (App (Term.shiftAbove 0 1 cg) (App (Term.shiftAbove 0 1 cf) (Var 0))))
                        (liftCanType ctx.env ctx.varEnv domCanTy)
                        (liftExpr ctx lExpr)
                        (liftExpr ctx rExpr)

                _ ->
                    Err (UnsupportedConstruct "missing nodeType for (>>)")

        "++" ->
            Dict.get nodeId ctx.nodeTypes
                |> Result.fromMaybe (UnsupportedConstruct "Missing solved type for (++).")
                |> Result.andThen (liftCanType ctx.env ctx.varEnv)
                |> Result.andThen
                    (\ty ->
                        case ty of
                            App (Global "List") item ->
                                Result.map2 (App << App (App (Global (Interfaces.sequenceName "append")) item))
                                    (liftExpr ctx lExpr)
                                    (liftExpr ctx rExpr)

                            Global key ->
                                if key == Characters.string then
                                    Result.map2 (App << App (Global (Characters.value "append")))
                                        (liftExpr ctx lExpr)
                                        (liftExpr ctx rExpr)

                                else
                                    Err (UnsupportedConstruct "Use (++) on lists or strings.")

                            _ ->
                                Err (UnsupportedConstruct "Use (++) on lists or strings.")
                    )

        "==" ->
            liftStructuralEq ctx lExpr rExpr

        "/=" ->
            liftStructuralEq ctx lExpr rExpr
                |> Result.map (\eqRes -> App (Global "notBool") eqRes)

        _ ->
            requireInt ctx (exprId lExpr)
                |> Result.andThen (\_ -> requireInt ctx (exprId rExpr))
                |> Result.andThen (\_ -> Result.map2 Tuple.pair (liftExpr ctx lExpr) (liftExpr ctx rExpr))
                |> Result.andThen (\( x, y ) -> Machine.binary op x y |> Result.mapError UnsupportedConstruct)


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
    liftCanType env varEnv canTy
        |> Result.andThen (\ty -> Equality.test env ty lhs rhs |> Result.mapError UnsupportedConstruct)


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
                                                        ( QMany, fn, Term.shiftAbove 0 i ft )
                                                    )
                                                    sortedFieldTys
                                                    |> List.foldr (\( q, n, t ) acc -> Lam q n t acc) (Var (numF - 1 - fIdx))
                                        in
                                        Ok
                                            (Rec
                                                { indName = indName
                                                , motiveLevel = LType 0
                                                , params = cParamTys
                                                , motive = Lam QMany "_r" cRecTy (Term.shiftAbove 0 1 cFieldTy)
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
                                                Term.shiftAbove 0 numF newVal

                                            Nothing ->
                                                Var (numF - 1 - i)
                                    )
                                    sortedFieldTys

                            shiftedParams =
                                List.map (Term.shiftAbove 0 numF) cParamTys

                            rebuilt =
                                List.foldl (\a f -> App f a) (Global ctorName) (shiftedParams ++ rebuiltArgs)

                            minor =
                                List.indexedMap
                                    (\i ( fn, _ ) ->
                                        let
                                            ft =
                                                listGet i cParamTys |> Maybe.withDefault (Sort (LType 0))
                                        in
                                        ( QMany, fn, Term.shiftAbove 0 i ft )
                                    )
                                    sortedFieldTys
                                    |> List.foldr (\( q, n, t ) acc -> Lam q n t acc) rebuilt
                        in
                        Rec
                            { indName = indName
                            , motiveLevel = LType 0
                            , params = cParamTys
                            , motive = Lam QMany "_r" cRecTy (Term.shiftAbove 0 1 cRecTy)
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
liftNormalCall ctx ((A.At _ info) as fnExpr) args =
    let
        function coreArgs =
            case info.node of
                Can.VarTopLevel home n ->
                    if isSelfRef ctx n then
                        Err NonStructuralRecursion

                    else
                        liftReference ctx info.id (Names.valueKey home n) coreArgs

                Can.VarForeign home n _ ->
                    liftReference ctx info.id (Names.valueName ctx.env home n) coreArgs

                Can.VarCtor _ home n _ _ ->
                    liftReference ctx info.id (Names.valueName ctx.env home n) coreArgs

                _ ->
                    liftExpr ctx fnExpr
    in
    traverseResult (liftExpr ctx) args
        |> Result.andThen
            (\coreArgs ->
                function coreArgs
                    |> Result.map (\fn -> List.foldl (\a f -> App f a) fn coreArgs)
            )


liftReference : LiftCtx -> Int -> String -> List Term -> Result UncertifiedReason Term
liftReference ctx nodeId name args =
    if name == Equality.memberName then
        case Dict.get nodeId ctx.nodeTypes of
            Just (Can.TLambda _ ty _) ->
                liftCanType ctx.env ctx.varEnv ty
                    |> Result.andThen (\item -> Equality.member ctx.env item |> Result.mapError UnsupportedConstruct)

            _ ->
                Err (UnsupportedConstruct "List.member needs a known element type.")

    else
        let
            found =
                case Dict.get name ctx.group of
                    Just signature ->
                        Just signature

                    Nothing ->
                        Elab.lookupValueType ctx.env name
        in
        case found of
            Nothing ->
                Err (UsesUncertified name)

            Just ((Pi QZero _ _ _) as signature) ->
                specialize ctx nodeId name (Global name) signature args

            Just _ ->
                Ok (Global name)


specialize : LiftCtx -> Int -> String -> Term -> Term -> List Term -> Result UncertifiedReason Term
specialize ctx nodeId name reference signature args =
    Dict.get nodeId ctx.nodeTypes
        |> Result.fromMaybe (UnsupportedConstruct ("Missing solved type for '" ++ name ++ "'."))
        |> Result.andThen (liftCanType ctx.env ctx.varEnv)
        |> Result.andThen
            (\ty ->
                Elab.instantiateTypes ctx.env reference signature ty args
                    |> Result.fromMaybe (UnsupportedConstruct ("Could not infer type arguments or indices for '" ++ name ++ "'."))
            )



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
                                , coreTy = Term.shiftAbove 0 1 cScrutTy
                                }

                            rows =
                                List.map (\(Can.CaseBranch p b) -> { pats = [ p ], bindings = [], body = b }) branches
                        in
                        compileMatrix innerCtx 0 (Term.shiftAbove 0 1 cRetTy) [ col0 ] rows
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
                                                    , recInfo = bindRecField userVar targetVar curCtx.recInfo
                                                }
                                                (bindDepth + 1)
                                                |> Result.map (\inner -> Let userVar (Term.shiftAbove 0 bindDepth varTy) (Var idx) inner)
                    in
                    wrapBindings (List.reverse firstRow.bindings) ctx 0

                col0 :: restCols ->
                    if List.all isWildcardHead rows then
                        -- Every row is a wildcard/var in col 0: bind any PVar/PAlias and drop col 0
                        let
                            nextRows =
                                List.map (consumeWildcardCol col0) rows
                        in
                        compileMatrix ctx freshCounter retCoreTy restCols nextRows

                    else if List.any startsWithLiteral rows then
                        literalColumn ctx freshCounter retCoreTy col0 restCols rows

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
                                                            Lam QMany "_m" col0.coreTy (Term.shiftAbove 0 1 retCoreTy)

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


startsWithLiteral : MatrixRow -> Bool
startsWithLiteral row =
    let
        literal (A.At _ pat) =
            case pat.node of
                Can.PAlias inner _ ->
                    literal inner

                Can.PStr _ _ ->
                    True

                Can.PChr _ ->
                    True

                Can.PInt _ ->
                    True

                _ ->
                    False
    in
    List.head row.pats |> Maybe.map literal |> Maybe.withDefault False


{-| A literal column needs an explicit fallback. Split on
the literals mentioned by the program and require a default for all
other values. Every split retains the original order of the rows,
including wildcards, so later columns still participate in selection.
-}
literalColumn : LiftCtx -> Int -> Term -> MatrixCol -> List MatrixCol -> List MatrixRow -> Result UncertifiedReason Term
literalColumn ctx fresh ret col rest rows =
    let
        bind name row =
            { row | bindings = ( name, col.varName, col.coreTy ) :: row.bindings }

        classify row (A.At _ pat) =
            case pat.node of
                Can.PAnything ->
                    Ok ( Nothing, row )

                Can.PVar name ->
                    Ok ( Nothing, bind name row )

                Can.PAlias sub name ->
                    classify (bind name row) sub

                Can.PStr raw _ ->
                    Characters.encode (Literal.Text raw)
                        |> Result.mapError UnsupportedConstruct
                        |> Result.map (\v -> ( Just v, row ))

                Can.PChr raw ->
                    Characters.encode (Literal.Character raw)
                        |> Result.mapError UnsupportedConstruct
                        |> Result.map (\v -> ( Just v, row ))

                Can.PInt n ->
                    Machine.encode n
                        |> Result.mapError UnsupportedConstruct
                        |> Result.map (\v -> ( Just v, row ))

                _ ->
                    Err (UnsupportedConstruct "Expected a literal or wildcard in this pattern.")

        consume row =
            case row.pats of
                [] ->
                    Err (UnsupportedConstruct "malformed literal matrix row")

                head :: tail ->
                    classify { row | pats = tail } head

        compile index entries =
            let
                branch key =
                    entries
                        |> List.filterMap
                            (\( test, row ) ->
                                if test == Nothing || test == key then
                                    Just row

                                else
                                    Nothing
                            )
                        |> compileMatrix ctx fresh ret rest

                choose key fallback =
                    Result.map3
                        (\test yes no ->
                            Rec
                                { indName = "Bool"
                                , motiveLevel = LType 0
                                , params = []
                                , motive = Lam QMany "_" (Global "Bool") (Term.shiftAbove 0 1 ret)
                                , minors = [ no, yes ]
                                , indices = []
                                , major = test
                                }
                        )
                        (buildStructuralEqTerm ctx.env ctx.varEnv col.canTy (Var index) key)
                        (branch (Just key))
                        fallback

                distinct key acc =
                    if List.member key acc then
                        acc

                    else
                        key :: acc
            in
            List.filterMap Tuple.first entries
                |> List.foldr distinct []
                |> List.foldr choose (branch Nothing)
    in
    case findIndex col.varName ctx.varEnv of
        Just index ->
            traverseResult consume rows |> Result.andThen (compile index)

        Nothing ->
            Err (UnsupportedConstruct ("missing literal scrutinee '" ++ col.varName ++ "'"))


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
                    ( q, Term.substitute fIdx paramCoreTys rawArgTy )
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
                    ( q, "_mih_" ++ String.fromInt (freshBase + ihIdx), Term.shiftAbove 0 (numFields + ihIdx) retCoreTy )
                )
                recQtys

        totalShift =
            numFields + numIHs

        -- Canonical types of each field of `ctor`
        fieldCanTys =
            ctorFieldCanTypes indDecl paramCanTys col0.canTy ctor rows

        columns =
            fieldColumns totalShift fieldVars fieldCoreTys fieldCanTys

        shiftedRestCols =
            List.map (\c -> { c | coreTy = Term.shiftAbove 0 totalShift c.coreTy }) restCols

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
    Result.map2 Tuple.pair columns specializedRowsRes
        |> Result.andThen
            (\( newCols, specRows ) ->
                compileMatrix innerCtx (freshBase + numFields + 1) (Term.shiftAbove 0 totalShift retCoreTy) (newCols ++ shiftedRestCols) specRows
                    |> Result.map
                        (\body ->
                            let
                                fieldLamBinders =
                                    List.map2 (\n ( q, t ) -> ( q, n, t )) fieldVars fieldCoreTys
                            in
                            wrapLams fieldLamBinders (wrapLams ihBinders body)
                        )
            )


fieldColumns : Int -> List String -> List ( Quantity, Term ) -> List (Can.Type Name) -> Result UncertifiedReason (List MatrixCol)
fieldColumns added names types canTypes =
    if List.length names /= List.length canTypes || List.length names /= List.length types then
        Err (UnsupportedConstruct "missing constructor field type in pattern match")

    else
        List.map3 (\n ( _, ty ) canTy -> ( n, ty, canTy )) names types canTypes
            |> List.indexedMap
                (\i ( name, ty, canTy ) ->
                    { varName = name
                    , canTy = canTy
                    , coreTy = Term.shiftAbove 0 (added - i) ty
                    }
                )
            |> Ok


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

        ( "Triple", [ a, b, c ] ) ->
            [ a, b, c ]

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
                        -- A constructor pattern carries its entire union. Use
                        -- that declaration even for a constructor covered only
                        -- by a wildcard or an alias.
                        fromPattern (A.At _ info) =
                            case info.node of
                                Can.PCtor { union } ->
                                    let
                                        (Can.Union data) =
                                            union

                                        params =
                                            Dict.fromList (List.map2 Tuple.pair data.vars paramCanTys)
                                    in
                                    data.alts
                                        |> List.filterMap
                                            (\(Can.Ctor candidate) ->
                                                if candidate.name == Names.local ctor.name then
                                                    Just (List.map (substCanType params) candidate.args)

                                                else
                                                    Nothing
                                            )
                                        |> List.head

                                Can.PAlias pat _ ->
                                    fromPattern pat

                                _ ->
                                    Nothing
                    in
                    rows
                        |> List.filterMap (\row -> List.head row.pats |> Maybe.andThen fromPattern)
                        |> List.head
                        |> Maybe.withDefault []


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
                            List.map (\( u, t, ty ) -> ( u, t, Term.shiftAbove 0 totalShift ty )) row.bindings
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
            Ok (Just ( wilds, [ ( v, col0.varName, Term.shiftAbove 0 totalShift col0.coreTy ) ] ))

        Can.PAlias inner aliasName ->
            specializePatForCtor ctor col0 totalShift inner
                |> Result.map
                    (Maybe.map
                        (\( subs, bs ) ->
                            ( subs, ( aliasName, col0.varName, Term.shiftAbove 0 totalShift col0.coreTy ) :: bs )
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

        Can.PTuple a b (Just c) ->
            if ctor.name == "MkTriple" then
                Ok (Just ( [ a, b, c ], [] ))

            else
                Ok Nothing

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
            if r.name == Names.local ctor.name then
                Ok (Just ( List.map (\(Can.PatternCtorArg _ _ sub) -> sub) r.args, [] ))

            else
                Ok Nothing

        Can.PInt _ ->
            Err (UnsupportedConstruct "Expected Int for this literal pattern.")

        Can.PStr _ _ ->
            Err (UnsupportedConstruct "Expected String for this literal pattern.")

        Can.PChr _ ->
            Err (UnsupportedConstruct "Expected Char for this literal pattern.")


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


-- ====== UTILITIES ======


extractInductiveFromCanType : K.VerifiedEnv -> Can.Type Name -> Maybe ( String, K.IndDecl, List (Can.Type Name) )
extractInductiveFromCanType env ty =
    case ty of
        Can.TType home name args ->
            let
                coreName =
                    Names.typeName env home name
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


traverseResult : (a -> Result e b) -> List a -> Result e (List b)
traverseResult f xs =
    List.foldr (\x acc -> Result.map2 (::) (f x) acc) (Ok []) xs


sequenceMaybes : List (Maybe a) -> Maybe (List a)
sequenceMaybes xs =
    List.foldr (\m acc -> Maybe.map2 (::) m acc) (Just []) xs

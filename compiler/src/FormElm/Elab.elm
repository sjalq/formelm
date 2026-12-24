module FormElm.Elab exposing
    ( ElabCtx
    , Motive
    , emptyElabCtx
    , extendElabCtx
    , withLevels
    , elabTerm
    , elabType
    , unfoldTypeAlias
    , scoped
    , elabTermWithExpected
    , elabDefinition
    , checkDefinition
    , elabSignature
    , elabIndexedType
    , instantiateTypes
    , lookupValueType
    , elmShape
    , instanceName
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

import FormElm.Equality as Equality
import FormElm.CoreRules exposing (Nat(..))
import FormElm.Eliminate as Eliminate
import FormElm.InferLevels as InferLevels
import FormElm.Kernel as K
import FormElm.Kernel.Term as Term exposing (Level(..), Quantity(..), Term(..), listGet)
import FormElm.LevelSyntax as LevelSyntax
import FormElm.Levels as Levels
import FormElm.Search as Search
import FormElm.Sort as Sorts
import FormElm.Machine as Machine
import FormElm.Characters as Characters
import FormElm.Literal as Literal
import FormElm.Interfaces as Interfaces
import FormElm.Match as Match
import FormElm.Names as Names
import FormElm.Signature as Signature
import FormElm.Surface as S exposing (STerm(..))
import FormElm.Universe as Universe


{-| The local proof abstracted over by a joint induction, the arguments
inferred from a child's type and the goal after supplying that child.
-}
type alias Motive =
    { level : Int
    , parameters : Int
    , subject : Term
    , result : Term
    }


type alias ElabCtx =
    { locals : List ( String, Quantity, Term )
    , names : Names.Scope
    , levels : List String
    , definition : Maybe Match.Definition
    , motives : List Motive
    , jointBinders : Int
    , proofFuel : Int
    , searchSteps : Int
    , decisionBudget : Int
    }


emptyElabCtx : ElabCtx
emptyElabCtx =
    scoped Names.empty


scoped : Names.Scope -> ElabCtx
scoped names =
    { names = names
    , levels = []
    , locals = []
    , definition = Nothing
    , motives = []
    , jointBinders = 0
    , proofFuel = K.defaultFuel
    , searchSteps = Search.defaultSteps
    , decisionBudget = K.defaultFuel
    }


withLevels : STerm -> ElabCtx -> ElabCtx
withLevels signature ctx =
    { ctx | levels = LevelSyntax.names signature }


extendElabCtx : String -> Quantity -> Term -> ElabCtx -> ElabCtx
extendElabCtx name qty ty ctx =
    { ctx | locals = ( name, qty, ty ) :: ctx.locals }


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


elabSignature : K.VerifiedEnv -> ElabCtx -> Signature.Kind -> STerm -> Result String ( List String, Term )
elabSignature env ctx kind surface =
    inferLevels env ctx kind surface identity
        (\(( _, ty ) as result) ->
            K.sortInCtx env ctx.locals ty
                |> Result.mapError K.errorToString
                |> Result.map (always result)
        )


checkDefinition : K.VerifiedEnv -> ElabCtx -> String -> String -> STerm -> STerm -> Result String K.VerifiedEnv
checkDefinition env outer key name ty body =
    let
        ctx =
            withLevels ty outer

        check ( hidden, coreTy ) =
            elabDefinition env ctx name coreTy (SFunction hidden body)
                |> Result.mapError ((++) "body error: ")
                |> Result.andThen
                    (\coreBody ->
                        K.checkDef env { name = key, ty = coreTy, body = coreBody, transparent = True }
                            |> Result.mapError (K.errorToString >> (++) "kernel rejected: ")
                    )
    in
    inferLevels env ctx Signature.Function ty ((++) "type error: ") check


inferLevels :
    K.VerifiedEnv
    -> ElabCtx
    -> Signature.Kind
    -> STerm
    -> (String -> String)
    -> (( List String, Term ) -> Result String a)
    -> Result String a
inferLevels env ctx kind surface typeError check =
    let
        elaborate binders =
            let
                extended =
                    List.foldl (\( q, n, t ) -> extendElabCtx n q t) ctx binders
            in
            elabType env extended surface
                |> Result.map (\ty -> ( List.map (\( _, n, _ ) -> n) binders, Eliminate.wrap Pi binders ty ))
                |> Result.mapError typeError
                |> Result.andThen check

        -- Generalize each free type variable at the signature, before
        -- seeing a proof. An imported Elm value or an indexed parameter
        -- can require a particular universe. Contracts always match Elm.
        generalize prefix index rest =
            case rest of
                [] ->
                    elaborate (List.reverse prefix)

                (( q, name, domain ) as binder) :: more ->
                    let
                        fixed () =
                            generalize (binder :: prefix) index more
                    in
                    if domain == Sort (LType 0) then
                        let
                            level =
                                Universe.normalize (Universe.Parameter index) |> Sorts.fromNormal

                            proposed =
                                ( q, name, Sort level ) :: prefix
                        in
                        case elaborate (List.reverse proposed ++ more) of
                            Ok checked ->
                                if List.isEmpty more then
                                    Ok checked

                                else
                                    generalize proposed (Succ index) more

                            Err _ ->
                                fixed ()

                    else
                        fixed ()
    in
    Signature.infer env ctx.names kind surface
        |> Result.mapError typeError
        |> Result.andThen
            (if kind == Signature.Contract then
                elaborate

             else
                generalize [] (List.foldl (\_ i -> Succ i) Zero ctx.levels)
            )


elabDefinition : K.VerifiedEnv -> ElabCtx -> String -> Term -> STerm -> Result String Term
elabDefinition env ctx name ty body =
    elabTermWithExpected env { ctx | definition = Just (Match.definition name ty body) } (Just ty) body


elabTermWithExpected : K.VerifiedEnv -> ElabCtx -> Maybe Term -> STerm -> Result String Term
elabTermWithExpected env ctx maybeExpected sterm =
    case maybeExpected of
        Just (Sort _) ->
            elabAs True env ctx maybeExpected sterm

        _ ->
            elabAs False env ctx maybeExpected sterm


elabType : K.VerifiedEnv -> ElabCtx -> STerm -> Result String Term
elabType env ctx =
    elabAs True env ctx Nothing


elabAs : Bool -> K.VerifiedEnv -> ElabCtx -> Maybe Term -> STerm -> Result String Term
elabAs asType env ctx maybeExpected sterm =
    let
        global name =
            Names.resolve ctx.names asType name |> Result.map (mapSurfaceGlobal env)

        -- Elm tests return Bool. A claim or an explicit Prop still uses
        -- the kernel's equality, including equality at higher sorts.
        booleanTest =
            case maybeExpected of
                Just ty ->
                    ty == Global "Bool"

                Nothing ->
                    not asType && ctx.definition /= Nothing
    in
    case sterm of
        SHole holeName ->
            Err
                ("Hole ?"
                    ++ holeName
                    ++ " in a term:\n"
                    ++ formatGoal ctx (Maybe.withDefault (Global "<unknown goal>") maybeExpected)
                )

        SSort lvl ->
            Ok (Sort lvl)

        SLevel expr ->
            LevelSyntax.elaborate ctx.levels expr |> Result.map Sort

        SLiteral value ->
            Characters.encode value

        SInt n ->
            Machine.encode n

        SNegate (SInt n) ->
            Machine.encode -n

        SNegate inner ->
            elabTermWithExpected env ctx (Just (Global Machine.tipe)) inner
                |> Result.map (App (Global (Machine.value "negate")))

        SInfix "++" lhs rhs ->
            case elabTerm env ctx lhs |> Result.andThen (inferCoreInElabCtx env ctx) of
                Ok (Global key) ->
                    if key == Characters.string then
                        elabNormalGlobalApp env ctx maybeExpected (Characters.value "append") [ lhs, rhs ]

                    else
                        Err "Use (++) with strings or lists."

                _ ->
                    elabNormalGlobalApp env ctx maybeExpected (Interfaces.sequenceName "append") [ lhs, rhs ]

        SInfix op lhs rhs ->
            elabTerm env ctx lhs
                |> Result.andThen
                    (\left ->
                        inferCoreInElabCtx env ctx left
                            |> Result.andThen
                                (\ty ->
                                    elabTermWithExpected env ctx (Just ty) rhs
                                        |> Result.andThen (arithmetic asType op ty left)
                                )
                    )

        SVar "_" ->
            Err "An underscore discards its argument. Give it a name to use it here."

        SVar name ->
            case findLocal name ctx of
                Just idx ->
                    Ok (Var idx)

                Nothing ->
                    global name
                        |> Result.andThen
                            (\coreName ->
                                case maybeExpected of
                                    Just expTy ->
                                        maybeInsertImplicitForNullary env ctx coreName expTy |> Result.map (specialize env ctx maybeExpected)

                                    Nothing ->
                                        Ok (Global coreName)
                            )

        SPi q name dom cod ->
            elabType env ctx dom
                |> Result.andThen
                    (\cDom ->
                        elabType env (extendElabCtx name q cDom ctx) cod
                            |> Result.map (\cCod -> Pi q name cDom cCod)
                    )

        SFunction names body ->
            case maybeExpected of
                Just ty ->
                    elabFunction env ctx names ty body

                Nothing ->
                    Err "A function with untyped arguments needs a signature. Add a type annotation or write a typed lambda."

        SLam q name ty body ->
            elabType env ctx ty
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

        SCase scrutinee arms ->
            case maybeExpected of
                Just target ->
                    elabCase env ctx target scrutinee arms

                Nothing ->
                    Err "A dependent case needs a result type. Put it in a signed equation or supply the expected type."

        SBind name val body ->
            elabTerm env ctx val
                |> Result.andThen
                    (\value ->
                        inferCoreInElabCtx env ctx value
                            |> Result.andThen
                                (\ty ->
                                    elabTermWithExpected env (extendElabCtx name QMany ty ctx) (Maybe.map (shiftCore 0 1) maybeExpected) body
                                        |> Result.map (Let name ty value)
                                )
                    )

        SLet name ty val body ->
            elabType env ctx ty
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
            case maybeExpected |> Maybe.andThen extractListElemTy of
                Just ty ->
                    elabListRest env ctx ty elems

                Nothing ->
                    case elems of
                        [] ->
                            Err "Cannot infer element type of empty list '[]'. Supply a list type or use 'Nil a'."

                        h :: rest ->
                            elabCons env ctx Nothing h (\ty -> elabListRest env ctx ty rest)

        SCons h t ->
            elabCons env ctx (maybeExpected |> Maybe.andThen extractListElemTy) h
                (\ty ->
                    elabTermWithExpected env ctx (Just (App (Global (instanceName env ctx "List" [ ty ])) ty)) t
                )

        SPair a b ->
            elabTuple env ctx asType maybeExpected "Pair" [ a, b ]

        STriple a b c ->
            elabTuple env ctx asType maybeExpected "Triple" [ a, b, c ]

        SEq lhs rhs ->
            elabTerm env ctx lhs
                |> Result.andThen
                    (\cLhs ->
                        inferCoreInElabCtx env ctx cLhs
                            |> Result.andThen
                                (\lhsTy ->
                                    elabTermWithExpected env ctx (Just lhsTy) rhs
                                        |> Result.andThen
                                            (\cRhs ->
                                                if booleanTest then
                                                    Equality.test env lhsTy cLhs cRhs

                                                else
                                                    Ok (App (App (App (Global (instanceName env ctx "Eq" [ lhsTy ])) lhsTy) cLhs) cRhs)
                                            )
                                )
                    )

        SNotEqual lhs rhs ->
            elabAs asType env ctx maybeExpected (SEq lhs rhs)
                |> Result.map
                    (App
                        (Global
                            (if booleanTest then
                                "notBool"

                             else
                                "Not"
                            )
                        )
                    )

        SAnd p q ->
            Result.map2
                (\cp cq -> App (App (Global "And") cp) cq)
                (elabType env ctx p)
                (elabType env ctx q)

        SOr p q ->
            Result.map2
                (\cp cq -> App (App (Global "Or") cp) cq)
                (elabType env ctx p)
                (elabType env ctx q)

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
                                |> Result.andThen
                                    (\ty ->
                                        elabArguments env ctx (Var idx) ty args
                                            |> applyEvidence env ctx (Var idx) ty args
                                    )

                        Nothing ->
                            case ctx.definition of
                                Just def ->
                                    if fnName == def.name then
                                        Match.arguments env ctx.locals
                                            (inferCoreInElabCtx env ctx)
                                            (\ty -> elabTermWithExpected env ctx (Just ty))
                                            def
                                            args

                                    else
                                        global fnName |> Result.andThen (\g -> elabGlobalApp env ctx maybeExpected g args)

                                Nothing ->
                                    global fnName |> Result.andThen (\g -> elabGlobalApp env ctx maybeExpected g args)

                _ ->
                    elabTerm env ctx head
                        |> Result.andThen
                            (\cHead ->
                                case ( plainArguments env ctx cHead args, head ) of
                                    ( Err problem, SFieldAccess _ _ ) ->
                                        inferCoreInElabCtx env ctx cHead
                                            |> Result.andThen (\ty -> elabArguments env ctx cHead ty args)
                                            |> Result.mapError (always problem)

                                    ( result, _ ) ->
                                        result
                            )


elabCase : K.VerifiedEnv -> ElabCtx -> Term -> STerm -> List S.Branch -> Result String Term
elabCase env ctx expected scrutinee arms =
    let
        prepare value =
            inferCoreInElabCtx env ctx value
                |> Result.andThen
                    (\ty ->
                        K.normalizeInCtx K.defaultFuel env ctx.locals ty
                            |> Result.mapError K.errorToString
                            |> Result.andThen
                                (\canonical ->
                                    case unrollCoreApp canonical of
                                        ( Global name, args ) ->
                                            K.lookupInd name env
                                                |> Result.fromMaybe ("I cannot match the type " ++ Names.display name ++ ".")
                                                |> Result.map (\family -> ( value, family, args ))

                                        _ ->
                                            Err "I expected a value of an inductive type after case."
                                )
                    )

        build restricted split ( ctor, arm ) =
            let
                branch =
                    Eliminate.branch split ctor

                introduce ( q, name, ty ) =
                    extendElabCtx name q ty
            in
            Match.bind arm branch
                |> Result.andThen
                    (\binders ->
                        let
                            inner =
                                List.foldl introduce ctx binders

                            next =
                                { inner | definition = Maybe.map (Match.enter (List.length inner.locals) split branch) ctx.definition }
                        in
                        (if restricted then
                            K.normalizeInCtx K.defaultFuel env next.locals branch.target |> Result.mapError K.errorToString

                         else
                            Ok branch.target
                        )
                            |> Result.andThen (\target -> elabTermWithExpected env next (Just target) arm.body)
                            |> Result.map (Eliminate.wrap Lam binders)
                    )
                |> Result.mapError (\e -> "In the " ++ Names.local ctor.name ++ " branch. " ++ e)

        elaborate ( ( value, family, args ), level ) =
            let
                split =
                    Eliminate.plan env family args value level expected
            in
            case Match.select ctx.names family arms of
                Ok selected ->
                    traverseResult (build False split) selected |> Result.map (Eliminate.finish split)

                Err problem ->
                    case Eliminate.restrict env expected split of
                        Nothing ->
                            Err problem

                        Just ( possible, restricted ) ->
                            let
                                minor arm ctor =
                                    if ctor.name == possible.name then
                                        build True restricted ( ctor, arm )

                                    else
                                        let
                                            branch =
                                                Eliminate.branch restricted ctor
                                        in
                                        Ok (Eliminate.wrap Lam (branch.fields ++ branch.hypotheses) (Global "TT"))
                            in
                            case Match.select ctx.names { family | ctors = [ possible ] } arms of
                                Ok [ ( _, arm ) ] ->
                                    traverseResult (minor arm) family.ctors |> Result.map (Eliminate.finish restricted)

                                _ ->
                                    Err problem
    in
    Result.map2 Tuple.pair
        (elabTerm env ctx scrutinee |> Result.andThen prepare)
        (K.sortInCtx env ctx.locals expected |> Result.mapError K.errorToString)
        |> Result.andThen elaborate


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
            case functionView env ctx ty of
                Just ( q, domain, codomain ) ->
                    elabFunction env (extendElabCtx name q domain ctx) rest codomain body
                        |> Result.map (Lam q name domain)

                Nothing ->
                    Err ("Unexpected argument '" ++ name ++ "'. The signature has no more arrows.")


elabTuple : K.VerifiedEnv -> ElabCtx -> Bool -> Maybe Term -> String -> List STerm -> Result String Term
elabTuple env ctx asType expected family items =
    let
        apply name types values =
            List.foldl (\arg fn -> App fn arg)
                (Global (instanceName env ctx name types))
                (types ++ values)

        check item ty =
            elabTermWithExpected env ctx ty item

        domains =
            case Maybe.map K.unrollApp expected of
                Just ( Global key, types ) ->
                    if Sorts.base key == family && List.length types == List.length items then
                        List.map Just types

                    else
                        List.map (always Nothing) items

                _ ->
                    List.map (always Nothing) items
    in
    if asType then
        traverseResult (elabType env ctx) items
            |> Result.map (\types -> apply family types [])

    else
        List.map2 check items domains
            |> List.foldr (Result.map2 (::)) (Ok [])
            |> Result.andThen
                (\values ->
                    traverseResult (inferCoreInElabCtx env ctx) values
                        |> Result.map (\types -> apply ("Mk" ++ family) types values)
                )


elabCons : K.VerifiedEnv -> ElabCtx -> Maybe Term -> STerm -> (Term -> Result String Term) -> Result String Term
elabCons env ctx expected head tail =
    let
        elementType x =
            case expected of
                Just ty ->
                    Ok ty

                Nothing ->
                    inferCoreInElabCtx env ctx x
    in
    elabTermWithExpected env ctx expected head
        |> Result.andThen
            (\x ->
                elementType x
                    |> Result.andThen
                        (\ty ->
                            tail ty
                                |> Result.map (App (App (App (Global (instanceName env ctx "Cons" [ ty ])) ty) x))
                        )
            )


elabListRest : K.VerifiedEnv -> ElabCtx -> Term -> List STerm -> Result String Term
elabListRest env ctx elemTy elems =
    case elems of
        [] ->
            Ok (App (Global (instanceName env ctx "Nil" [ elemTy ])) elemTy)

        h :: rest ->
            elabCons env ctx (Just elemTy) h (\ty -> elabListRest env ctx ty rest)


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
            if gName == Equality.memberName then
                case sArgs of
                    first :: rest ->
                        elabTerm env ctx first
                            |> Result.andThen
                                (\x ->
                                    inferCoreInElabCtx env ctx x
                                        |> Result.andThen
                                            (\ty ->
                                                Equality.member env ty
                                                    |> Result.andThen
                                                        (\fn ->
                                                            elabArguments env ctx (App fn x)
                                                                (Pi QMany "items" (App (Global "List") ty) (Global "Bool"))
                                                                rest
                                                        )
                                            )
                                )

                    [] ->
                        Err "List.member needs a known element type."

            else if gName == Characters.split then
                case sArgs of
                    SLiteral (Literal.Text sep) :: rest ->
                        elabNormalGlobalApp env ctx maybeExpected (Characters.value "splitOn") (SLiteral (Literal.Character sep) :: rest)

                    _ ->
                        Err "Use a one-character string literal as the separator for String.split."

            else
                elabNormalGlobalApp env ctx maybeExpected gName sArgs


{-| Specialize the primitive family after elaborating its arguments. The
signature of a family describes the lowest instance. Infer the sort of
each actual parameter, including open terms. For an ill-typed argument
leave the original application intact so checking can explain the error.
-}
instanceName : K.VerifiedEnv -> ElabCtx -> String -> List Term -> String
instanceName env ctx name args =
    chooseInstance env ctx Nothing name args


chooseInstance : K.VerifiedEnv -> ElabCtx -> Maybe Term -> String -> List Term -> String
chooseInstance env ctx expected name args =
    let
        -- A partially applied family can also be passed as a function.
        -- Its expected domains then determine the remaining levels.
        domains ty =
            case ty of
                Pi QZero _ (Sort l) rest ->
                    Just l :: domains rest

                _ ->
                    []

        level ty =
            case inferCoreInElabCtx env ctx ty of
                Ok (Sort l) ->
                    Just l

                _ ->
                    K.sortInCtx env ctx.locals ty |> Result.toMaybe
    in
    case Levels.owner name of
        Just ( family, count ) ->
            let
                supplied =
                    List.map level (List.take count args)

                remaining =
                    count - List.length supplied

                levels =
                    if remaining > 0 then
                        supplied ++ (Maybe.map domains expected |> Maybe.withDefault [] |> List.take remaining)

                    else
                        supplied
            in
            case sequenceMaybes levels of
                Just ns ->
                    if List.length ns == count && List.all (Sorts.validArgument family) ns then
                        Sorts.key name ns

                    else
                        name

                Nothing ->
                    name

        Nothing ->
            case K.levelTemplate name env of
                Just ( arity, signature ) ->
                    InferLevels.instance name arity signature
                        (List.map (inferCoreInElabCtx env ctx >> Result.toMaybe) args)
                        expected

                Nothing ->
                    name


specialize : K.VerifiedEnv -> ElabCtx -> Maybe Term -> Term -> Term
specialize env ctx expected term =
    case K.unrollApp term of
        ( Global name, args ) ->
            let
                key =
                    chooseInstance env ctx expected name args
            in
            if key == name then
                term

            else
                List.foldl (\arg fn -> App fn arg) (Global key) args

        _ ->
            term


elabNormalGlobalApp : K.VerifiedEnv -> ElabCtx -> Maybe Term -> String -> List STerm -> Result String Term
elabNormalGlobalApp env ctx maybeExpected gName sArgs =
    case lookupGlobalCoreType env gName of
        Nothing ->
            traverseResult (elabTerm env ctx) sArgs
                |> Result.map (\cArgs -> List.foldl (\a f -> App f a) (Global gName) cArgs)

        Just gTy ->
            let
                hidden =
                    implicitArguments env ctx
                        (K.levelTemplate gName env |> Maybe.map Tuple.second |> Maybe.withDefault gTy)
                        sArgs
                        maybeExpected
                        |> Maybe.withDefault []

                fn =
                    List.foldl (\value f -> App f value) (Global gName) hidden

                remaining =
                    List.foldl
                        (\value ty ->
                            case ty of
                                Pi _ _ _ cod ->
                                    substCore0 value cod

                                _ ->
                                    ty
                        )
                        gTy
                        hidden
            in
            elabArguments env ctx fn remaining sArgs
                |> Result.map (specialize env ctx maybeExpected)
                |> applyEvidence env ctx (Global gName) gTy sArgs


{-| A supplied proof can determine the earlier arguments of a theorem.
For example, h : Represents z x y determines all three arguments in
doubleBalance h. Preserve valid partial applications. Inspect only the
types of evidence and check the completed application before choosing it.
Induction hypotheses are local proofs and follow the same rule. Erased
arguments can also follow an explicit subject, as in fuse term law.
-}
applyEvidence : K.VerifiedEnv -> ElabCtx -> Term -> Term -> List STerm -> Result String Term -> Result String Term
applyEvidence env ctx head signature supplied normal =
    let
        isProof ref =
            case ref of
                Global name ->
                    K.lookupTheorem name env /= Nothing

                Var _ ->
                    K.sortInCtx env ctx.locals signature == Ok LProp

                _ ->
                    False

        missing =
            countPis signature - List.length supplied

        checked proof =
            inferCoreInElabCtx env ctx proof
                |> Result.andThen
                    (\ty ->
                        K.checkFactInCtx env ctx.locals (formatCoreTerm ctx head) ty proof
                            |> Result.mapError K.errorToString
                            |> Result.map (always proof)
                    )

        -- Number all binders from the outside. Each supplied proof can
        -- determine earlier slots, even across ordinary arguments. The
        -- completed application still goes through the kernel.
        fill erasedOnly position gaps ty args known =
            case ( ty, args ) of
                ( Pi qty _ domain rest, arg :: more ) ->
                    if gaps > 0 && (not erasedOnly || qty == QZero) then
                        fill erasedOnly (position + 1) (gaps - 1) rest args known

                    else
                        let
                            learned =
                                case inferCoreInElabCtx env ctx arg of
                                    Ok actual ->
                                        if K.sortInCtx env ctx.locals actual == Ok LProp then
                                            -- Instantiating an induction principle can
                                            -- leave the motive applied to its index.
                                            matchArguments True env position 0 0 domain (betaReduceHead actual) known

                                        else
                                            known

                                    Err _ ->
                                        known
                        in
                        fill erasedOnly (position + 1) gaps rest more (( position, arg ) :: learned)

                ( _, [] ) ->
                    if gaps == 0 then
                        List.range 0 (position - 1)
                            |> List.map (\i -> lookupAssoc i known)
                            |> sequenceMaybes
                            |> Maybe.map (List.foldl (\arg fn -> App fn arg) head)
                            |> Maybe.map (specialize env ctx Nothing)
                            |> Maybe.andThen (checked >> Result.toMaybe)

                    else
                        Nothing

                _ ->
                    Nothing

        infer values =
            let
                erased =
                    Tuple.first (peelErased signature)
            in
            case fill False 0 missing signature values [] of
                Just proof ->
                    Just proof

                Nothing ->
                    if missing <= erased then
                        Nothing

                    else
                        case fill True 0 missing signature values [] of
                            Just proof ->
                                Just proof

                            Nothing ->
                                -- A proof can also determine the erased
                                -- prefix of a partially applied theorem.
                                -- Leave its later arguments for the caller.
                                if erased > 0 then
                                    fill False 0 erased signature values []

                                else
                                    Nothing
    in
    if missing <= 0 || not (isProof head) then
        normal

    else
        case Result.andThen checked normal of
            Ok _ ->
                normal

            Err _ ->
                let
                    arguments =
                        case normal of
                            Ok partial ->
                                -- Reuse elaborated arguments when calls are nested.
                                let
                                    applied =
                                        Tuple.second (K.unrollApp partial)
                                in
                                Just (List.drop (List.length applied - List.length supplied) applied)

                            Err _ ->
                                traverseResult (elabTerm env ctx) supplied |> Result.toMaybe
                in
                case arguments |> Maybe.andThen infer of
                    Just proof ->
                        Ok proof

                    Nothing ->
                        normal


{-| Infer a prefix of erased binders from the result and the argument
domains. Both element types and family indices participate. An empty
literal may use the unique type parameter in scope. When more than one
type could fit, keep the original explicit application.
-}
implicitArguments : K.VerifiedEnv -> ElabCtx -> Term -> List STerm -> Maybe Term -> Maybe (List Term)
implicitArguments env ctx signature args expected =
    let
        supplied =
            List.length args

        missing =
            countPis signature - supplied

        maxHidden =
            min missing (Tuple.first (peelErased signature))

        infer arg =
            if isAmbiguousEmpty arg then
                Nothing

            else
                elabTerm env ctx arg
                    |> Result.andThen (inferCoreInElabCtx env ctx)
                    |> Result.toMaybe

        solve n =
            let
                ( _, ty ) =
                    peelPiDomains n signature

                ( domains, result ) =
                    peelPiDomains supplied ty

                fromResult =
                    case expected of
                        Just target ->
                            unifyTypeArgs env n supplied result target []

                        Nothing ->
                            []

                step ( arg, ( prior, template ) ) known =
                    if List.length known == n then
                        known

                    else
                        case infer arg of
                            Just actual ->
                                unifyTypeArgs env n prior template actual known

                            Nothing ->
                                known

                candidates =
                    List.map2 Tuple.pair args domains

                first =
                    List.foldl step fromResult candidates

                -- In map identity xs, xs fixes the element type.
                -- Specialize identity at that input and use its output
                -- to determine the remaining result parameter.
                improve ( arg, ( prior, template ) ) known =
                    if List.length known == n then
                        known

                    else
                        case ( arg, template ) of
                            ( SFunction names body, Pi _ _ _ _ ) ->
                                lambdaType env ctx (n + prior) names body (partialType n prior known template)
                                    |> Maybe.map (\actual -> unifyTypeArgs env n prior template actual known)
                                    |> Maybe.withDefault known

                            ( _, Pi _ _ _ _ ) ->
                                higherOrder arg prior template known

                            ( SApp _ _, _ ) ->
                                inferNested env ctx infer arg
                                    |> Maybe.map (\( depth, shape ) -> unifyOpenArgs env n prior depth template shape known)
                                    |> Maybe.withDefault known

                            _ ->
                                known

                higherOrder arg prior template known =
                    case infer arg of
                        Just ((Pi QZero _ _ _) as polymorphic) ->
                            let
                                ( vs, body ) =
                                    peelLeadingTypeImplicits polymorphic

                                count =
                                    List.length vs

                                partial =
                                    partialType n prior known template

                                inferred =
                                    unifyOpenArgs env count 0 (n + prior) body partial []
                            in
                            case List.range 0 (count - 1) |> List.map (\i -> lookupAssoc i inferred) |> sequenceMaybes of
                                Just params ->
                                    unifyTypeArgs env n prior template (Term.substitute 0 params body) known

                                Nothing ->
                                    known

                        _ ->
                            known

                complete known =
                    let
                        refined =
                            List.foldl improve known candidates
                    in
                    if List.length refined > List.length known && List.length refined < n then
                        complete refined

                    else
                        refined

                knownAll =
                    complete first

                resolution k =
                    case ( lookupAssoc k knownAll, signature ) of
                        ( Nothing, Pi QZero _ (Sort _) _ ) ->
                            if n == 1 && supplied > 0 && List.all isAmbiguousEmpty args then
                                case List.filterMap identity (List.indexedMap typeVariable ctx.locals) of
                                    [ variable ] ->
                                        Just variable

                                    _ ->
                                        Nothing

                            else
                                Nothing

                        ( other, _ ) ->
                            other

                typeVariable i ( _, _, localType ) =
                    case localType of
                        Sort LProp ->
                            Nothing

                        Sort _ ->
                            Just (Var i)

                        _ ->
                            Nothing
            in
            List.range 0 (n - 1)
                |> List.map resolution
                |> sequenceMaybes

        try n =
            if n <= 0 then
                Nothing

            else
                case solve n of
                    Just values ->
                        Just values

                    Nothing ->
                        try (n - 1)

        -- A supplied type in the position of a type parameter is
        -- explicit, even on a partially applied constructor.
        explicit =
            case ( signature, args ) of
                ( Pi QZero _ (Sort _) _, arg :: _ ) ->
                    case unrollSApp arg of
                        ( SVar name, suppliedArgs ) ->
                            let
                                headTy =
                                    case findLocal name ctx of
                                        Just i ->
                                            inferCoreInElabCtx env ctx (Var i) |> Result.toMaybe

                                        Nothing ->
                                            Names.resolve ctx.names True name
                                                |> Result.toMaybe
                                                |> Maybe.andThen (lookupGlobalCoreType env)
                            in
                            case Maybe.map (peelPiDomains (List.length suppliedArgs)) headTy of
                                Just ( consumed, Sort _ ) ->
                                    -- A record constructor shares its type's spelling.
                                    -- Its fields are values, even when the alias has
                                    -- exactly as many type parameters as fields.
                                    if List.isEmpty suppliedArgs then
                                        True

                                    else if List.length consumed /= List.length suppliedArgs then
                                        False

                                    else
                                        case elabType env ctx arg |> Result.andThen (K.sortInCtx env ctx.locals >> Result.mapError K.errorToString) of
                                            Ok _ ->
                                                True

                                            Err _ ->
                                                False

                                _ ->
                                    False

                        ( SPi _ _ _ _, _ ) ->
                            True

                        ( SSort _, _ ) ->
                            True

                        ( SLevel _, _ ) ->
                            True

                        _ ->
                            False

                _ ->
                    False

        -- A type can itself be data. In "some : Maybe Type", "Just Bool"
        -- supplies the value Bool. A bare "Just Bool" can still denote
        -- the partial function from Bool to Maybe Bool.
        typeAsValue =
            case ( signature, expected ) of
                ( Pi QZero _ (Sort (LSymbolic _)) _, Just (Pi _ _ _ _) ) ->
                    False

                ( Pi QZero _ (Sort (LSymbolic _)) _, _ ) ->
                    True

                _ ->
                    False

        higherResult =
            case Maybe.map K.unrollApp expected of
                Just ( Global family, _ ) ->
                    Sorts.reserved family

                _ ->
                    False
    in
    if maxHidden <= 0 || (explicit && not higherResult && not typeAsValue) then
        Nothing

    else
        try maxHidden


{-| Keep unresolved slots bound under a temporary telescope. Only a
type independent of all these slots may escape the inference step.
-}
partialType : Int -> Int -> List ( Int, Term ) -> Term -> Term
partialType count prior known ty =
    let
        fill i =
            lookupAssoc i known
                |> Maybe.map (shiftCore 0 count)
                |> Maybe.withDefault (Var (count - 1 - i))
    in
    Term.substitute prior (List.map fill (List.range 0 (count - 1))) ty


{-| When xs fixes the input to filterMap, infer the output of
(\x -> Just (f x)) by checking its body in the extended context.
-}
lambdaType : K.VerifiedEnv -> ElabCtx -> Int -> List String -> STerm -> Term -> Maybe Term
lambdaType env ctx hidden names body template =
    let
        go scope depth args ty =
            case ( args, ty ) of
                ( [], _ ) ->
                    elabTerm env scope body |> Result.andThen (inferCoreInElabCtx env scope) |> Result.toMaybe

                ( name :: rest, Pi q _ domain result ) ->
                    if List.any (\i -> K.occursVar i domain) (List.range depth (depth + hidden - 1)) then
                        Nothing

                    else
                        let
                            actual =
                                shiftCore depth -hidden domain
                        in
                        go (extendElabCtx name q actual scope) (depth + 1) rest result
                            |> Maybe.map (Pi q name actual)

                _ ->
                    Nothing
    in
    go ctx 0 names template


{-| In mapError f (Ok x), Ok x gives the success type while f supplies
the error types. Keep the missing error type abstract for this pass.
-}
inferNested : K.VerifiedEnv -> ElabCtx -> (STerm -> Maybe Term) -> STerm -> Maybe ( Int, Term )
inferNested env ctx infer arg =
    case unrollSApp arg of
        ( SVar name, inputs ) ->
            let
                shape signature =
                    let
                        ( params, fn ) =
                            peelLeadingTypeImplicits signature

                        count =
                            List.length params

                        supplied =
                            List.length inputs

                        ( domains, result ) =
                            peelPiDomains supplied fn

                        learn ( input, ( prior, domain ) ) known =
                            case inferNested env ctx infer input of
                                Just ( extra, nested ) ->
                                    unifyOpenArgs env count prior extra domain nested known

                                Nothing ->
                                    case infer input of
                                        Just ty ->
                                            unifyTypeArgs env count prior domain ty known

                                        Nothing ->
                                            known
                    in
                    if count > 0 && countPis fn == supplied then
                        List.map2 Tuple.pair inputs domains
                            |> List.foldl learn []
                            |> (\known -> Just ( count + supplied, partialType count supplied known result ))

                    else
                        Nothing
            in
            if findLocal name ctx /= Nothing then
                Nothing

            else
                Names.resolve ctx.names False name
                    |> Result.toMaybe
                    |> Maybe.andThen (lookupGlobalCoreType env)
                    |> Maybe.andThen shape

        _ ->
            Nothing


plainArguments : K.VerifiedEnv -> ElabCtx -> Term -> List STerm -> Result String Term
plainArguments env ctx fn args =
    traverseResult (elabTerm env ctx) args
        |> Result.map (\values -> List.foldl (\a f -> App f a) fn values)


{-| A local proof may be typed by a transparent predicate that computes
to a dependent function. Only reduce its head after ordinary lookup fails.
-}
exposeFunction : K.VerifiedEnv -> ElabCtx -> Term -> Maybe ( Quantity, Term, Term )
exposeFunction env ctx ty =
    case K.exposeInCtx ctx.proofFuel env ctx.locals ty of
        Ok (Pi q _ dom cod) ->
            Just ( q, dom, cod )

        _ ->
            Nothing


functionView : K.VerifiedEnv -> ElabCtx -> Term -> Maybe ( Quantity, Term, Term )
functionView env ctx ty =
    case functionType env ty of
        Pi q _ dom cod ->
            Just ( q, dom, cod )

        _ ->
            exposeFunction env ctx ty


{-| Use each checked argument to specialize the remaining signature. This
also gives a lambda, [] or Nothing its expected type at the call site.
-}
elabArguments : K.VerifiedEnv -> ElabCtx -> Term -> Term -> List STerm -> Result String Term
elabArguments env ctx fn ty args =
    case args of
        [] ->
            Ok fn

        arg :: rest ->
            let
                applyDomain dom cod =
                    (case dom of
                        Sort _ ->
                            -- A type argument determines the universe of a
                            -- container. Its default level is not a constraint.
                            elabType env ctx arg

                        _ ->
                            elabTermWithExpected env ctx (Just dom) arg
                    )
                        |> Result.andThen
                            (\value ->
                                elabArguments env ctx (App fn value) (substCore0 value cod) rest
                            )
            in
            case functionType env ty of
                Pi _ _ dom cod ->
                    applyDomain dom cod

                _ ->
                    case plainArguments env ctx fn args of
                        Ok term ->
                            Ok term

                        Err problem ->
                            case exposeFunction env ctx ty of
                                Just ( _, dom, cod ) ->
                                    applyDomain dom cod |> Result.mapError (always problem)

                                Nothing ->
                                    Err problem


maybeInsertImplicitForNullary : K.VerifiedEnv -> ElabCtx -> String -> Term -> Result String Term
maybeInsertImplicitForNullary env ctx gName expTy =
    case lookupGlobalCoreType env gName of
        Nothing ->
            Ok (Global gName)

        Just gTy ->
            Ok
                (implicitArguments env ctx gTy [] (Just expTy)
                    |> Maybe.withDefault []
                    |> List.foldl (\arg fn -> App fn arg) (Global gName)
                )


{-| Elm's solver sees the uniform family parameters but no indices. Use
that shape to infer the type arguments. The checked terms of actual
arguments still retain their indices. Only they can fill an erased index.
The kernel checks the resulting full application, including quantities.
-}
instantiateTypes : K.VerifiedEnv -> Term -> Term -> Term -> List Term -> Maybe Term
instantiateTypes env reference signature actual arguments =
    let
        ( count, template ) =
            peelErased signature

        ( domains, _ ) =
            peelPiDomains (List.length arguments) template

        refine ( arg, ( prior, domain ) ) known =
            if List.length known == count then
                known

            else
                case inferCoreInElabCtx env emptyElabCtx arg of
                    Ok precise ->
                        unifyTypeArgs env count prior domain precise known

                    Err _ ->
                        known

        inferred =
            List.foldl refine
                (unifyTypeArgs env count 0 (elmShape env template) actual [])
                (List.map2 Tuple.pair arguments domains)
    in
    List.range 0 (count - 1)
        |> List.map (\k -> lookupAssoc k inferred)
        |> sequenceMaybes
        |> Maybe.map (List.foldl (\arg fn -> App fn arg) reference)


elmShape : K.VerifiedEnv -> Term -> Term
elmShape env term =
    case term of
        Pi QZero n dom cod ->
            Pi QZero n (elmShape env dom) (elmShape env cod)

        Pi _ _ dom cod ->
            Pi QMany "_" (elmShape env dom) (elmShape env cod)

        App _ _ ->
            case K.unrollApp term of
                ( Global name, args ) ->
                    case K.lookupInd name env of
                        Just family ->
                            List.take (List.length family.params) args
                                |> List.foldl (\arg fn -> App fn (elmShape env arg)) (Global name)

                        Nothing ->
                            Term.mapChildren (elmShape env) (elmShape env) term

                _ ->
                    Term.mapChildren (elmShape env) (elmShape env) term

        _ ->
            term


elabIndexedType :
    K.VerifiedEnv
    -> ElabCtx
    ->
        { name : String
        , params : List ( Quantity, String, STerm )
        , indices : List ( Quantity, String, STerm )
        , resultLevel : Level
        , ctors : List S.SCtor
        }
    -> Result String K.IndDecl
elabIndexedType env outer decl =
    let
        elabTele binders ctx acc =
            case binders of
                [] ->
                    Ok ( List.reverse acc, ctx )

                ( q, n, st ) :: rest ->
                    elabType env ctx st
                        |> Result.andThen
                            (\ct ->
                                elabTele rest (extendElabCtx n q ct ctx) (( q, n, ct ) :: acc)
                            )
    in
    elabTele decl.params outer []
        |> Result.andThen
            (\( cParams, ctxParams ) ->
                elabTele decl.indices ctxParams []
                    |> Result.andThen
                        (\( cIndices, _ ) ->
                            let
                                -- Constructor results can give an empty list its
                                -- element type. Earlier indices specialize the types
                                -- of later ones, under all the constructor fields.
                                indices count ctx previous binders terms =
                                    case ( binders, terms ) of
                                        ( [], [] ) ->
                                            Ok previous

                                        ( ( _, _, ty ) :: more, x :: rest ) ->
                                            let
                                                expected =
                                                    Term.shiftAbove (List.length previous) count ty
                                                        |> Term.substitute 0 previous
                                            in
                                            elabTermWithExpected env ctx (Just expected) x
                                                |> Result.andThen (\arg -> indices count ctx (previous ++ [ arg ]) more rest)

                                        _ ->
                                            -- Keep a hole in an extra argument visible
                                            -- before reporting the arity mismatch.
                                            traverseResult (elabTerm env ctx) terms
                                                |> Result.andThen (\_ -> Err ("Wrong number of indices for " ++ decl.name))

                                elabOneCtor c =
                                    elabTele c.args ctxParams []
                                        |> Result.andThen
                                            (\( cArgs, ctxAfterArgs ) ->
                                                indices (List.length cArgs) ctxAfterArgs [] cIndices c.indexArgs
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
            case listGet idx ctx.locals of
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
            K.sortOfLevel lvl |> Result.map Sort |> Result.mapError K.errorToString

        Pi _ _ _ _ ->
            K.sortInCtx env ctx.locals term |> Result.map Sort |> Result.mapError K.errorToString

        Lam q name ty body ->
            inferCoreInElabCtx env (extendElabCtx name q ty ctx) body
                |> Result.map (\bTy -> Pi q name ty bTy)

        App fn arg ->
            inferCoreInElabCtx env ctx fn
                |> Result.andThen
                    (\fnTy ->
                        case functionView env ctx fnTy of
                            Just ( _, _, cod ) ->
                                Ok (substCore0 arg cod)

                            Nothing ->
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
    case lookupValueType env name of
        Just ty ->
            Just ty

        Nothing ->
            case K.lookupInd name env of
                Just ind ->
                    Just (Eliminate.wrap Pi (ind.params ++ ind.indices) (Sort ind.resultLevel))

                Nothing ->
                    K.lookupTheorem name env


lookupValueType : K.VerifiedEnv -> String -> Maybe Term
lookupValueType env name =
    case K.lookupDef name env of
        Just def ->
            Just def.ty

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
            List.reverse ctx.locals

        hypLines =
            List.indexedMap
                (\i ( name, q, ty ) ->
                    let
                        prefix =
                            case q of
                                QZero ->
                                    "  (0 " ++ name ++ " : "

                                QOne ->
                                    "  (1 " ++ name ++ " : "

                                QMany ->
                                    "  " ++ name ++ " : "

                        suffix =
                            if q == QMany then
                                ""

                            else
                                ")"

                        subCtx =
                            { ctx | locals = List.drop (List.length ctx.locals - i) ctx.locals }
                    in
                    prefix ++ formatCoreTerm subCtx ty ++ suffix
                )
                ctxRev
                |> List.drop ctx.jointBinders

        sep =
            "  ----------------------------------------"

        goalLine =
            "  |- " ++ formatCoreTerm ctx goalTy
    in
    String.join "\n" (hypLines ++ [ sep, goalLine ])


formatCoreTerm : ElabCtx -> Term -> String
formatCoreTerm ctx term =
    case Machine.literal term of
        Just n ->
            String.fromInt n

        Nothing ->
            case Characters.render term of
                Just value ->
                    value

                Nothing ->
                    formatHelp ctx term


formatHelp : ElabCtx -> Term -> String
formatHelp ctx term =
    case term of
        Var idx ->
            case listGet idx ctx.locals of
                Just ( n, _, _ ) ->
                    n

                Nothing ->
                    "#" ++ String.fromInt idx

        Global g ->
            Names.display g

        Sort LProp ->
            "Prop"

        Sort (LType 0) ->
            "Type"

        Sort level ->
            Sorts.name ctx.levels level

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

        App _ _ ->
            let
                infixTerm op x y =
                    "(" ++ formatCoreTerm ctx x ++ " " ++ op ++ " " ++ formatCoreTerm ctx y ++ ")"

                apply fn args =
                    "(" ++ String.join " " (List.map (formatCoreTerm ctx) (fn :: args)) ++ ")"
            in
            case K.unrollApp term of
                ( Global key, [ parameter, x, y ] ) ->
                    if Sorts.base key == "Eq" then
                        infixTerm "==" x y

                    else if key == Interfaces.sequenceName "append" then
                        infixTerm "++" x y

                    else if Sorts.base key == "Cons" then
                        apply (Global key) [ x, y ]

                    else
                        apply (Global key) [ parameter, x, y ]

                ( Global key, [ x, y ] ) ->
                    case Machine.spelling key of
                        Just op ->
                            infixTerm (String.slice 1 -1 op) x y

                        Nothing ->
                            if Sorts.base key == "Just" then
                                apply (Global key) [ y ]

                            else
                                apply (Global key) [ x, y ]

                ( Global "Nil", [ _ ] ) ->
                    "[]"

                ( Global "Nothing", [ _ ] ) ->
                    "Nothing"

                ( fn, args ) ->
                    apply fn args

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
                Pi QZero name (Sort _) cod ->
                    go cod (name :: acc)

                _ ->
                    ( List.reverse acc, t )
    in
    go ty []


peelErased : Term -> ( Int, Term )
peelErased =
    let
        go n ty =
            case ty of
                Pi QZero _ _ rest ->
                    go (n + 1) rest

                _ ->
                    ( n, ty )
    in
    go 0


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
unifyTypeArgs : K.VerifiedEnv -> Int -> Int -> Term -> Term -> List ( Int, Term ) -> List ( Int, Term )
unifyTypeArgs env count prior =
    unifyOpenArgs env count prior 0


unifyOpenArgs : K.VerifiedEnv -> Int -> Int -> Int -> Term -> Term -> List ( Int, Term ) -> List ( Int, Term )
unifyOpenArgs =
    matchArguments False


matchArguments : Bool -> K.VerifiedEnv -> Int -> Int -> Int -> Term -> Term -> List ( Int, Term ) -> List ( Int, Term )
matchArguments evidence env count prior initial =
    let
        -- The solver expands a record alias on a constructor field.
        -- The corresponding proof argument can still carry its alias.
        -- Unfold only a checked type, never an index computation.
        alias name term =
            if String.contains ":type:" name then
                unfoldTypeAlias env term

            else
                term

        match depth extra template actual acc =
            case ( template, actual ) of
                ( Var idx, _ ) ->
                    let
                        pos =
                            count - 1 - (idx - prior - depth)
                    in
                    if pos < 0 || pos >= count || lookupAssoc pos acc /= Nothing then
                        acc

                    else if List.any (\i -> K.occursVar i actual) (List.range 0 (depth + extra - 1)) then
                        acc

                    else
                        ( pos, shiftCore 0 -(depth + extra) actual ) :: acc

                ( App _ _, App _ _ ) ->
                    -- An expected index can be a reduced expression. A
                    -- function call and the constructor it computes to do
                    -- not have corresponding argument positions.
                    case ( K.unrollApp template, K.unrollApp actual ) of
                        ( ( Global f, xs ), ( Global g, ys ) ) ->
                            if Sorts.base f == Sorts.base g && List.length xs == List.length ys then
                                List.foldl (\( x, y ) -> match depth extra x y) acc (List.map2 Tuple.pair xs ys)

                            else
                                let
                                    left =
                                        alias f template

                                    right =
                                        alias g actual
                                in
                                if left == template && right == actual then
                                    acc

                                else
                                    match depth extra left right acc

                        ( ( Global _, _ ), ( Lam _ _ _ _, _ ) ) ->
                            -- A previous callback can leave a lambda
                            -- applied inside an equality. Only contract
                            -- it on checked evidence, where it is safe
                            -- to expose the next callback's arguments.
                            if evidence then
                                match depth extra template (betaReduceHead actual) acc

                            else
                                acc

                        _ ->
                            acc

                ( App _ _, Pi QZero _ _ body ) ->
                    -- A bare VNil reveals its zero length even when
                    -- its element type still awaits an expected type.
                    match depth (extra + 1) template body acc

                ( Pi q1 _ d1 c1, Pi q2 _ d2 c2 ) ->
                    if q1 == q2 then
                        match (depth + 1) extra c1 c2 (match depth extra d1 d2 acc)

                    else
                        acc

                ( Pi _ _ _ _, _ ) ->
                    case functionType env actual of
                        (Pi _ _ _ _) as callback ->
                            match depth extra template callback acc

                        _ ->
                            acc

                _ ->
                    acc
    in
    match 0 initial


extractListElemTy : Term -> Maybe Term
extractListElemTy ty =
    case ty of
        App (Global name) elemTy ->
            if Sorts.base name == "List" then
                Just elemTy

            else
                Nothing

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


arithmetic : Bool -> String -> Term -> Term -> Term -> Result String Term
arithmetic asType op ty left right =
    if ty == Global Machine.tipe then
        Machine.binary op left right
            |> Result.map
                (\term ->
                    if asType && List.member op [ "<", "<=", ">", ">=" ] then
                        App (App (App (Global "Eq") (Global "Bool")) term) (Global "True")

                    else
                        term
                )

    else
        let
            natural key x y =
                Ok (App (App (Global key) x) y)
        in
        case op of
            "+" ->
                natural "addNat" left right

            "<" ->
                natural "LtNat" left right

            "<=" ->
                natural "LeNat" left right

            ">" ->
                natural "LtNat" right left

            ">=" ->
                natural "LeNat" right left

            _ ->
                Err ("The operator '" ++ op ++ "' requires two values of type Int.")


mapSurfaceGlobal : K.VerifiedEnv -> String -> String
mapSurfaceGlobal env name =
    case name of
        "Int" ->
            Machine.tipe

        "Char" ->
            Characters.character

        "String" ->
            Characters.string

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


{-| An imported callback can be named by an Elm type alias. Unfold
only type declarations here. A value or an opaque name remains a head.
-}
functionType : K.VerifiedEnv -> Term -> Term
functionType env ty =
    case Tuple.first (unrollCoreApp ty) of
        Global name ->
            if String.contains ":type:" name then
                unfoldTypeAlias env ty

            else
                ty

        _ ->
            ty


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
    go ctx.locals 0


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
shiftCore =
    Term.shiftAbove


substCore0 : Term -> Term -> Term
substCore0 replacement =
    Term.substitute 0 [ replacement ]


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

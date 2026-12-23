module FormElm.Auto exposing (Branch, Tools, inferArguments, prove)

{-| Search uses checked declarations and the same introduction and
elimination rules as written tactics. Every proposed application is
checked in its original context before a caller can rely on it.
-}

import Dict exposing (Dict)
import FormElm.Elab as Elab exposing (ElabCtx)
import FormElm.Eliminate as Eliminate
import FormElm.Facts as Facts exposing (Fact)
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term as Term exposing (Level(..), Term(..))
import FormElm.Linear as Linear
import FormElm.Names as Names
import FormElm.Search as Search exposing (Search)
import FormElm.Sort as Sorts
import Set exposing (Set)


type alias Branch =
    { context : ElabCtx, goal : Term, wrap : Term -> Term }


type alias Tools =
    { introduce : ElabCtx -> Term -> Branch
    , minor : ElabCtx -> Eliminate.Plan -> K.CtorDecl -> Maybe Branch
    , close : ElabCtx -> Term -> Search Term
    , natural : ElabCtx -> Term -> Search Term
    , contradict : ElabCtx -> Term -> Search Term
    }


type alias Context =
    { env : K.VerifiedEnv
    , tools : Tools
    , index : Facts.Index
    , guards : Dict String (List Int)
    , variables : Int
    }


{-| A path is local to one attempt. Never induct on the same variable
twice or recursively apply a rule to a growing instance of itself.
-}
type alias Path =
    { goals : List ( Int, Term )
    , rules : List ( Term, Int )
    , subjects : List Int
    }


prove : Tools -> K.VerifiedEnv -> ElabCtx -> Term -> Search Term
prove tools env ctx goal =
    let
        record declaration guards =
            case declaration of
                K.RecursiveDefinition block def ->
                    if def.transparent then
                        List.foldl (\( key, indices ) -> Dict.insert key indices) guards block

                    else
                        guards

                _ ->
                    guards

        initial =
            tools.introduce ctx goal

        context =
            Context env
                tools
                (Facts.earlier env ctx)
                (List.foldl record Dict.empty (K.declarations env))
                (List.length initial.context.locals)
    in
    proveBranch context (Path [] [] []) initial


proveBranch : Context -> Path -> Branch -> Search Term
proveBranch context path ({ goal, wrap } as branch) =
    let
        ctx =
            branch.context
    in
    Search.step
        (\() ->
            let
                depth =
                    List.length ctx.locals
            in
            if List.any (\( d, prior ) -> d == depth && Eliminate.sameTerm prior goal) path.goals then
                Search.miss

            else
                solve context { path | goals = ( depth, goal ) :: path.goals } ctx goal
                    |> Search.map wrap
        )


check : K.VerifiedEnv -> ElabCtx -> Term -> Term -> Search Term
check env ctx goal proof =
    case K.checkFactInCtx env ctx.locals "auto" goal proof of
        Ok () ->
            Search.succeed proof

        Err OutOfFuel ->
            Search.reductionLimit

        Err _ ->
            Search.miss


solve : Context -> Path -> ElabCtx -> Term -> Search Term
solve context path ctx goal =
    let
        { env, tools } =
            context

        validate =
            check env ctx goal

        try tactic =
            tactic ctx goal |> Search.andThen validate

        candidates shape =
            let
                apply =
                    use context path ctx goal shape
            in
            Search.first
                [ \() -> Search.choose apply (List.filter functions (Facts.locals ctx))
                , \() -> Search.choose apply (constructors env ctx goal)
                , \() -> Search.choose apply (Facts.evidence context.index goal)
                ]

        functions ( _, ty ) =
            case ty of
                Pi _ _ _ _ ->
                    True

                _ ->
                    False

        natural () =
            case K.unrollApp goal of
                ( Global "LeNat", _ ) ->
                    try tools.natural

                ( Global "LtNat", _ ) ->
                    try tools.natural

                _ ->
                    Search.miss
    in
    Search.first
        [ \() -> try tools.close
        , \() -> candidates goal
        , \() -> exposeIndices env ctx goal |> Search.andThen candidates
        , \() -> Linear.solve env ctx goal |> Search.andThen validate
        , natural
        , \() -> try tools.contradict
        , \() -> Search.choose (induct context path ctx goal) (blocked context ctx goal)
        ]


{-| An index can compute to a constructor, exposing the fields a
backwards application needs. Keep recursive arguments folded and
validate the application against the original goal.
-}
exposeIndices : K.VerifiedEnv -> ElabCtx -> Term -> Search Term
exposeIndices env ctx goal =
    let
        expose term =
            case K.exposeInCtx ctx.proofFuel env ctx.locals term of
                Ok value ->
                    Search.succeed value

                Err OutOfFuel ->
                    Search.reductionLimit

                Err _ ->
                    Search.miss
    in
    case K.unrollApp goal of
        ( Global name, args ) ->
            case K.lookupInd name env of
                Just family ->
                    let
                        count =
                            List.length family.params

                        assemble indices =
                            let
                                shape =
                                    List.foldl (\x fn -> App fn x) (Global name) (List.take count args ++ indices)
                            in
                            if Eliminate.sameTerm goal shape then
                                Search.miss

                            else
                                Search.succeed (project env ctx shape)
                    in
                    if List.isEmpty family.indices || Sorts.base name == "Eq" then
                        Search.miss

                    else
                        Search.traverse expose (List.drop count args) |> Search.andThen assemble

                Nothing ->
                    Search.miss

        _ ->
            Search.miss


{-| Selecting a field from a computed record can reveal a function.
Reduce the projection alone, keeping that function and its arguments
available for matching. Do not descend into an extended scope.
-}
project : K.VerifiedEnv -> ElabCtx -> Term -> Term
project env ctx term =
    case term of
        Rec rec ->
            case K.unrollApp rec.major of
                ( Global name, _ ) ->
                    K.simplifyInCtx ctx.proofFuel (Set.singleton name) env ctx.locals term
                        |> Result.withDefault term

                _ ->
                    term

        App f x ->
            App (project env ctx f) (project env ctx x)

        _ ->
            term


visibleConstructor : ElabCtx -> K.CtorDecl -> Bool
visibleConstructor ctx ctor =
    Names.resolve ctx.names False (Names.valueSpelling ctx.names ctor.name) == Ok (Sorts.base ctor.name)


constructors : K.VerifiedEnv -> ElabCtx -> Term -> List Fact
constructors env ctx goal =
    let
        visible ctor =
            if visibleConstructor ctx ctor then
                Elab.lookupValueType env ctor.name |> Maybe.map (Tuple.pair (Global ctor.name))

            else
                Nothing
    in
    case K.unrollApp goal of
        ( Global name, _ ) ->
            case K.lookupInd name env of
                Just family ->
                    List.filterMap visible family.ctors

                Nothing ->
                    []

        _ ->
            []


size : Term -> Int
size term =
    case term of
        App f x ->
            1 + size f + size x

        _ ->
            1


{-| A local induction hypothesis may use the public name for a worker
that has just been exposed inside a constructor. Open only mismatched
heads. Reducing the whole type under its telescope keeps bound indices
in their original scopes and leaves recursive workers folded.
-}
differentHeads : Context -> Term -> Term -> Set String
differentHeads context pattern actual =
    case ( K.unrollApp pattern, K.unrollApp actual ) of
        ( ( Global f, xs ), ( other, ys ) ) ->
            if Global f == other then
                List.map2 (differentHeads context) xs ys |> List.foldl Set.union Set.empty

            else if not (Dict.member f context.guards) && Maybe.withDefault False (Maybe.map .transparent (K.lookupDef f context.env)) then
                Set.singleton f

            else
                Set.empty

        _ ->
            Set.empty


{-| The result of a constructor or lemma fixes its parameters. If a
parameter occurs only in a premise, try matching that premise against
scoped facts. Never synthesize an arbitrary data argument.
-}
use : Context -> Path -> ElabCtx -> Term -> Term -> Fact -> Search Term
use context path ctx goal shape ( head, ty ) =
    let
        ( binders, conclusion ) =
            Eliminate.telescope ty

        count =
            List.length binders

        currentSize =
            size goal

        -- Local indices move under binders. Compare their stable levels.
        rule =
            case head of
                Var i ->
                    Var (List.length ctx.locals - 1 - i)

                _ ->
                    head

        next =
            { path | rules = ( rule, currentSize ) :: path.rules }

        apply i supplied arguments fn =
            case Term.listGet i binders of
                Nothing ->
                    check context.env ctx goal fn

                Just ( _, _, domain ) ->
                    let
                        supply term =
                            apply (i + 1) (term :: supplied) (( i, term ) :: arguments) (App fn term)
                    in
                    case lookupAssoc i arguments of
                        Just argument ->
                            supply argument

                        Nothing ->
                            let
                                premise =
                                    Term.substitute 0 (List.reverse supplied) domain

                                recover ( j, ( _, _, pattern ) ) =
                                    let
                                        match ( evidence, factType ) =
                                            case matchPatternVars j pattern factType arguments of
                                                Just subst ->
                                                    if lookupAssoc i subst /= Nothing then
                                                        Search.step (\() -> apply i supplied (( j, evidence ) :: subst) fn)

                                                    else
                                                        Search.miss

                                                Nothing ->
                                                    Search.miss
                                    in
                                    if j > i && lookupAssoc j arguments == Nothing && K.occursVar (j - i - 1) pattern then
                                        Search.choose match (Facts.locals ctx)

                                    else
                                        Search.miss
                            in
                            if K.sortInCtx context.env ctx.locals premise == Ok LProp then
                                proveBranch context next (context.tools.introduce ctx premise)
                                    |> Search.andThen supply

                            else
                                Search.choose recover (List.indexedMap Tuple.pair binders)
    in
    if List.any (\( used, previous ) -> used == rule && previous <= currentSize) path.rules then
        Search.miss

    else
        case matchPatternVars count conclusion shape [] of
            Nothing ->
                let
                    open =
                        differentHeads context conclusion shape
                in
                if Set.isEmpty open then
                    Search.miss

                else
                    case K.simplifyInCtx ctx.proofFuel open context.env ctx.locals ty of
                        Ok reduced ->
                            matchPatternVars count (Tuple.second (Eliminate.telescope reduced)) shape []
                                |> Search.fromMaybe
                                |> Search.andThen (\subst -> Search.step (\() -> apply 0 [] subst head))

                        Err OutOfFuel ->
                            Search.reductionLimit

                        Err _ ->
                            Search.miss

            Just subst ->
                Search.step (\() -> apply 0 [] subst head)


{-| Unfold only enough to find a blocked recursor. Recursive definitions
can instead be stuck at one of the guard positions recorded by the
termination checker. Ignore binders inside motives and lambda bodies.
-}
blocked : Context -> ElabCtx -> Term -> List Int
blocked context ctx goal =
    let
        local term =
            case term of
                Var i ->
                    Just i

                _ ->
                    Nothing

        inspect t =
            let
                ( root, args ) =
                    K.unrollApp t

                exposed =
                    case root of
                        Global name ->
                            case K.lookupDef name context.env of
                                Just def ->
                                    if def.transparent then
                                        K.exposeInCtx ctx.proofFuel context.env ctx.locals t
                                            |> Result.map K.unrollApp
                                            |> Result.withDefault ( root, args )

                                    else
                                        ( root, args )

                                Nothing ->
                                    ( root, args )

                        _ ->
                            ( root, args )

                subjects =
                    case exposed of
                        ( Rec rec, _ ) ->
                            List.filterMap local [ rec.major ]

                        ( Global name, supplied ) ->
                            Dict.get name context.guards
                                |> Maybe.withDefault []
                                |> List.filterMap (\i -> Term.listGet i supplied |> Maybe.andThen local)

                        _ ->
                            []
            in
            subjects ++ List.concatMap inspect args

        unique i rest =
            if List.member i rest then
                rest

            else
                i :: rest
    in
    inspect goal |> List.foldr unique []


induct : Context -> Path -> ElabCtx -> Term -> Int -> Search Term
induct context path ctx goal index =
    let
        level =
            List.length ctx.locals - index - 1

        splitOn family args =
            let
                recursive ctor =
                    List.any (\( _, _, ty ) -> K.isDirectRecArgWithParams family ty /= Nothing) ctor.args

                split =
                    Eliminate.plan context.env family args (Var index) LProp goal

                minor ctor =
                    case context.tools.minor ctx split ctor of
                        Nothing ->
                            Search.miss

                        Just branch ->
                            let
                                body =
                                    context.tools.introduce branch.context branch.goal
                            in
                            proveBranch context { path | subjects = level :: path.subjects, rules = [] } body
                                |> Search.map branch.wrap
            in
            if List.any recursive family.ctors && List.all (visibleConstructor ctx) family.ctors then
                Search.step
                    (\() ->
                        Search.traverse minor family.ctors
                            |> Search.map (Eliminate.finish split)
                            |> Search.andThen (check context.env ctx goal)
                    )

            else
                Search.miss
    in
    if level < ctx.jointBinders || level >= context.variables || List.member level path.subjects then
        Search.miss

    else
        case Term.listGet index (Facts.locals ctx) of
            Just ( _, ty ) ->
                case K.unrollApp ty of
                    ( Global name, args ) ->
                        case K.lookupInd name context.env of
                            Just family ->
                                splitOn family args

                            Nothing ->
                                Search.miss

                    _ ->
                        Search.miss

            Nothing ->
                Search.miss


inferArguments : Int -> Term -> Term -> Maybe (List Term)
inferArguments count pattern actual =
    matchPatternVars count pattern actual []
        |> Maybe.andThen
            (\subst ->
                List.range 0 (count - 1)
                    |> List.map (\i -> lookupAssoc i subst)
                    |> sequenceMaybes
            )


matchPatternVars : Int -> Term -> Term -> List ( Int, Term ) -> Maybe (List ( Int, Term ))
matchPatternVars numBinders pat target acc =
    case pat of
        Var i ->
            if i >= 0 && i < numBinders then
                let
                    k =
                        (numBinders - 1) - i
                in
                case lookupAssoc k acc of
                    Just existing ->
                        if Eliminate.sameTerm existing target then
                            Just acc

                        else
                            Nothing

                    Nothing ->
                        Just (( k, target ) :: acc)

            else if Var (i - numBinders) == target then
                Just acc

            else
                Nothing

        Global g1 ->
            case target of
                Global g2 ->
                    if g1 == g2 then
                        Just acc

                    else
                        Nothing

                _ ->
                    Nothing

        App f1 a1 ->
            case target of
                App f2 a2 ->
                    matchPatternVars numBinders f1 f2 acc
                        |> Maybe.andThen (matchPatternVars numBinders a1 a2)

                _ ->
                    Nothing

        _ ->
            -- A closed subpattern can still refer to the outer context.
            -- Remove the telescope before comparing it with the target.
            if List.any (\i -> K.occursVar i pat) (List.range 0 (numBinders - 1)) then
                Nothing

            else if Eliminate.sameTerm (Term.shiftAbove numBinders -numBinders pat) target then
                Just acc

            else
                Nothing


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


sequenceMaybes : List (Maybe a) -> Maybe (List a)
sequenceMaybes xs =
    List.foldr (\m acc -> Maybe.map2 (::) m acc) (Just []) xs

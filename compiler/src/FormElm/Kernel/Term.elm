module FormElm.Kernel.Term exposing
    ( Action
    , Level(..)
    , Quantity(..)
    , RecApp
    , Term(..)
    , addIndex
    , depthUnder
    , instantiate
    , listGet
    , mapChildren
    , mapVariables
    , previousIndex
    , shiftAbove
    , substitute
    , walk
    )

{-| The kernel's syntax and binding operations. Both the executable checker
and its proof companions import this module. Variables use de Bruijn indices,
with the innermost binder at zero.
-}

import FormElm.CoreRules as Rules
import FormElm.Universe as Universe


type Quantity
    = QZero
    | QOne
    | QMany


type Level
    = LProp
    | LType Int
    | LSymbolic Universe.Normal


type Term
    = Var Int
    | Global String
    | Sort Level
    | Pi Quantity String Term Term
    | Lam Quantity String Term Term
    | App Term Term
    | Let String Term Term Term
    | Rec RecApp
    | QuotType Term Term
    | QuotMk Term Term Term
    | QuotLift Term Term Term Term Term Term
    | QuotSound Term Term Term Term Term


type alias RecApp =
    { indName : String
    , motiveLevel : Level
    , params : List Term
    , motive : Term
    , minors : List Term
    , indices : List Term
    , major : Term
    }


{-| Visit each immediate child, distinguishing the three positions
that introduce a binder. Recursor motives and minors bind their own
variables explicitly. The recursor itself introduces no additional scope.
-}
mapChildren : (Term -> Term) -> (Term -> Term) -> Term -> Term
mapChildren same under term =
    case term of
        Var _ ->
            term

        Global _ ->
            term

        Sort _ ->
            term

        Pi q name dom cod ->
            Pi q name (same dom) (under cod)

        Lam q name ty body ->
            Lam q name (same ty) (under body)

        App fn arg ->
            App (same fn) (same arg)

        Let name ty value body ->
            Let name (same ty) (same value) (under body)

        Rec r ->
            Rec
                { r
                    | params = List.map same r.params
                    , motive = same r.motive
                    , minors = List.map same r.minors
                    , indices = List.map same r.indices
                    , major = same r.major
                }

        QuotType a r ->
            QuotType (same a) (same r)

        QuotMk a r x ->
            QuotMk (same a) (same r) (same x)

        QuotLift a r b f h q ->
            QuotLift (same a) (same r) (same b) (same f) (same h) (same q)

        QuotSound a r x y proof ->
            QuotSound (same a) (same r) (same x) (same y) (same proof)


{-| No variable in a well-scoped term can have an index as large as
its context. Keep the cutoff representable even on an invalid input.
-}
depthUnder : Int -> Int
depthUnder depth =
    if depth < 9007199254740991 then
        depth + 1

    else
        depth


{-| A variable action specifies how to interpret an index and how the
interpretation changes under a binder. The production operations use the
cutoff as state. A simultaneous substitution can use a whole environment.
-}
type alias Action a =
    { variable : a -> Int -> Term
    , under : a -> a
    }


walk : Action a -> a -> Term -> Term
walk action state term =
    case term of
        Var i ->
            action.variable state i

        _ ->
            mapChildren (walk action state) (walk action (action.under state)) term


mapVariables : (Int -> Int -> Term) -> Int -> Term -> Term
mapVariables replace =
    walk (Action replace depthUnder)


{-| Keep invalid shifts out of the context. In particular, overflowing
a large positive index must never wrap around to a valid binder.
-}
addIndex : Int -> Int -> Int
addIndex index delta =
    if delta >= 0 then
        if index <= 9007199254740991 - delta then
            index + delta

        else
            -1

    else if index >= -9007199254740991 - delta then
        index + delta

    else
        -1


shiftAbove : Int -> Int -> Term -> Term
shiftAbove cutoff delta term =
    if delta == 0 then
        term

    else
        mapVariables (\depth index -> Var (Rules.shiftWith (<=) addIndex depth delta index)) cutoff term


{-| Beta reduction removes one binder. Compare directly with its depth
so no relative index or reversed argument list needs to be allocated.
-}
instantiate : Term -> Int -> Int -> Term
instantiate replacement depth index =
    if index < depth then
        Var index

    else if index > depth then
        Var (index - 1)

    else
        shiftAbove 0 depth replacement


{-| Simultaneously instantiate telescope parameters given in declaration
order. The replacements are in the outer scope, before the retained local
binders. Shift a replacement once, at the point of insertion.
-}
substitute : Int -> List Term -> Term -> Term
substitute locals arguments term =
    case arguments of
        [] ->
            term

        [ replacement ] ->
            mapVariables (instantiate replacement) locals term

        _ ->
            let
                replacements =
                    List.reverse arguments

                replace depth index =
                    if depth < 0 then
                        Var -1

                    else if index < depth then
                        Var index

                    else
                        Rules.resolveIndex previousIndex
                            (\outer -> Var (addIndex depth outer))
                            (shiftAbove 0 depth)
                            (index - depth)
                            replacements
            in
            mapVariables replace locals term


previousIndex : Int -> Maybe Int
previousIndex index =
    if index <= 0 then
        Nothing

    else
        Just (index - 1)


listGet : Int -> List a -> Maybe a
listGet index entries =
    if index < 0 then
        Nothing

    else
        Rules.ctxLookupWith previousIndex index entries

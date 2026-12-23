module FormElm.Eliminate exposing (Binder, Branch, Plan, abstractTerm, sameTerm, branch, finish, forced, plan, restrict, restrictProof, telescope, wrap)

{-| Build a recursor from its checked family telescope. A branch is
specialized at its constructor's result indices. Each recursive hypothesis
is specialized independently at the indices of its field.
-}

import FormElm.Kernel as K
import FormElm.Kernel.Term as Term exposing (Level(..), Quantity(..), Term(..))


type alias Binder =
    ( Quantity, String, Term )


type alias Plan =
    { family : K.IndDecl
    , params : List Term
    , indices : List Term
    , major : Term
    , level : Level
    , motive : Term
    , evidence : List Term
    }


type alias Branch =
    { fields : List Binder
    , hypotheses : List Binder
    , assumptions : List Binder
    , target : Term
    }


wrap : (Quantity -> String -> Term -> Term -> Term) -> List Binder -> Term -> Term
wrap make binders body =
    List.foldr (\( q, n, ty ) -> make q n ty) body binders


telescope : Term -> ( List Binder, Term )
telescope term =
    let
        go t rev =
            case t of
                Pi q n ty cod ->
                    go cod (( q, n, ty ) :: rev)

                _ ->
                    ( List.reverse rev, t )
    in
    go term []


{-| Names on binders are hints for printing. Variables already identify
their binder by position. A rewrite must still distinguish quantities,
types, recursor indices and free variables.
-}
sameTerm : Term -> Term -> Bool
sameTerm left right =
    let
        sameList xs ys =
            List.length xs == List.length ys && List.all identity (List.map2 sameTerm xs ys)
    in
    case ( left, right ) of
        ( Pi q _ a b, Pi r _ c d ) ->
            q == r && sameTerm a c && sameTerm b d

        ( Lam q _ a b, Lam r _ c d ) ->
            q == r && sameTerm a c && sameTerm b d

        ( Let _ ty x body, Let _ other y rest ) ->
            sameTerm ty other && sameTerm x y && sameTerm body rest

        ( App f x, App g y ) ->
            sameTerm f g && sameTerm x y

        ( Rec x, Rec y ) ->
            x.indName == y.indName
                && x.motiveLevel == y.motiveLevel
                && sameTerm x.major y.major
                && sameList x.params y.params
                && sameList x.indices y.indices
                && sameTerm x.motive y.motive
                && sameList x.minors y.minors

        ( QuotType a r, QuotType b s ) ->
            sameTerm a b && sameTerm r s

        ( QuotMk a r x, QuotMk b s y ) ->
            sameTerm a b && sameTerm r s && sameTerm x y

        ( QuotLift a r b f h q, QuotLift c s d g i p ) ->
            sameList [ a, r, b, f, h, q ] [ c, s, d, g, i, p ]

        ( QuotSound a r x y p, QuotSound b s u v h ) ->
            sameList [ a, r, x, y, p ] [ b, s, u, v, h ]

        _ ->
            left == right


abstractTerm : Term -> Int -> Term -> Term
abstractTerm needle targetIdx haystack =
    if sameTerm haystack needle then
        Var targetIdx

    else
        Term.mapChildren
            (abstractTerm needle targetIdx)
            (\body -> abstractTerm (Term.shiftAbove 0 1 needle) (targetIdx + 1) body)
            haystack


plan : K.VerifiedEnv -> K.IndDecl -> List Term -> Term -> Level -> Term -> Plan
plan env family args major level goal =
    let
        params =
            List.take (List.length family.params) args

        indices =
            List.drop (List.length family.params) args

        ( binders, _ ) =
            telescope (K.recursorMotive env family level params)

        depth =
            List.length binders

        numbered =
            List.indexedMap Tuple.pair indices

        -- Preserve a fixed natural index with a proof of equality.
        -- The caller supplies reflexivity. Impossible branches can only
        -- disappear by constructing a proof from that equality.
        fixed ( i, index ) =
            case ( index, Term.listGet i family.indices ) of
                ( Var _, _ ) ->
                    Nothing

                ( _, Just ( _, _, Global "Nat" ) ) ->
                    if level == LProp then
                        Just ( depth - 1 - i, index )

                    else
                        Nothing

                _ ->
                    Nothing

        constraints =
            List.filterMap fixed numbered

        assumption i ( n, index ) =
            ( QZero
            , "$index" ++ String.fromInt i
            , App (App (App (Global "Eq") (Global "Nat")) (Var (n + i))) (Term.shiftAbove 0 (depth + i) index)
            )

        count =
            List.length constraints

        shift =
            Term.shiftAbove 0 (depth + count)

        abstractIndex ( i, index ) body =
            if fixed ( i, index ) == Nothing then
                abstractTerm (shift index) (count + depth - 1 - i) body

            else
                body

        -- When the goal mentions the scrutinee itself, transport the
        -- branch value to the original fibre before substituting. Replacing
        -- every Zero in "xs == VNil" would give an ill-typed equality.
        value =
            transport family (List.map shift params) depth count constraints

        shiftedGoal =
            Term.shiftAbove 0 1 (shift goal)
                |> abstractTerm (Term.shiftAbove 0 1 (shift major)) 0
                |> Term.substitute 0 [ value ]

        result =
            wrap Pi (List.indexedMap assumption constraints) (List.foldl abstractIndex shiftedGoal numbered)
    in
    { family = family
    , params = params
    , indices = indices
    , major = major
    , level = level
    , motive = wrap Lam binders result
    , evidence = List.map (\( _, index ) -> App (App (Global "Refl") (Global "Nat")) index) constraints
    }


{-| A fixed natural index selects a constructor only if every other
constructor returns the opposite head. A variable or an unreduced
expression in a constructor result prevents that conclusion.
-}
forced : K.IndDecl -> List Term -> Maybe K.CtorDecl
forced family indices =
    let
        successor terms =
            case terms of
                [ App (Global "Succ") _ ] ->
                    Just True

                [ Global "Zero" ] ->
                    Just False

                _ ->
                    Nothing
    in
    case ( family.indices, successor indices ) of
        ( [ ( _, _, Global "Nat" ) ], Just isSucc ) ->
            case List.filter (\c -> successor c.indexArgs /= Just (not isSucc)) family.ctors of
                [ ctor ] ->
                    if successor ctor.indexArgs == Just isSucc then
                        Just ctor

                    else
                        Nothing

                _ ->
                    Nothing

        _ ->
            Nothing


{-| When one constructor is possible, compute the return type by
eliminating the length. The other fibre has type Unit. Its minor can
never supply an element of the requested type. Both the type-level
elimination and the full value-level recursor go through the kernel.
-}
restrict : K.VerifiedEnv -> Term -> Plan -> Maybe ( K.CtorDecl, Plan )
restrict env goal split =
    let
        ( binders, _ ) =
            telescope (K.recursorMotive env split.family split.level split.params)

        depth =
            List.length binders

        succ body =
            Lam QMany "n" (Global "Nat") (Lam QMany "ih" (Sort (LType 0)) body)

        motive zero step =
            wrap Lam binders
                (Rec
                    { indName = "Nat"
                    , params = []
                    , indices = []
                    , motiveLevel = LType 1
                    , motive = Lam QMany "_" (Global "Nat") (Sort (LType 0))
                    , minors = [ zero, succ step ]
                    , major = Var 1
                    }
                )

        unit =
            Global "Unit"
    in
    case ( split.level, forced split.family split.indices, split.indices ) of
        ( LType 0, Just ctor, [ Global "Zero" ] ) ->
            Just ( ctor, { split | motive = motive (Term.shiftAbove 0 depth goal) unit } )

        ( LType 0, Just ctor, [ App (Global "Succ") predecessor ] ) ->
            let
                shift =
                    Term.shiftAbove 0 (depth + 2)

                step =
                    case predecessor of
                        Var _ ->
                            abstractTerm (shift predecessor) 1 (shift goal)

                        _ ->
                            shift goal
            in
            Just ( ctor, { split | motive = motive unit step } )

        _ ->
            Nothing


{-| Eliminate the length before the value, so a property of a nonempty
vector can compute directly on the constructor. At each length k the
natural-number recursor produces a predicate on the corresponding family
at k. At zero the predicate is True. At a successor it is the original
goal at the predecessor and the current value.
-}
restrictProof : K.VerifiedEnv -> Term -> Plan -> Maybe ( K.CtorDecl, Plan )
restrictProof env goal split =
    case ( split.indices, forced split.family split.indices ) of
        ( [ App (Global "Succ") ((Var _) as predecessor) ], Just possible ) ->
            let
                ( binders, _ ) =
                    telescope (K.recursorMotive env split.family LProp split.params)

                at depth index =
                    List.foldl (\a f -> App f a) (Global split.family.name)
                        (List.map (Term.shiftAbove 0 depth) split.params ++ [ index ])

                predicate =
                    Pi QZero "_value" (at 3 (Var 0)) (Sort LProp)

                shift =
                    Term.shiftAbove 0 5

                body =
                    shift goal
                        |> abstractTerm (shift split.major) 0
                        |> abstractTerm (shift predecessor) 2

                step =
                    Lam QMany "_n" (Global "Nat")
                        (Lam QMany "_ih" predicate
                            (Lam QZero "_value" (at 4 (App (Global "Succ") (Var 1))) body)
                        )

                byLength =
                    Rec
                        { indName = "Nat"
                        , params = []
                        , indices = []
                        , motiveLevel = LType 0
                        , motive = Lam QMany "_n" (Global "Nat") predicate
                        , minors = [ Lam QZero "_value" (at 2 (Global "Zero")) (Global "TrueProp"), step ]
                        , major = Var 1
                        }
            in
            Just ( possible, { split | motive = wrap Lam binders (App byLength (Var 0)), evidence = [] } )

        _ ->
            Nothing


transport : K.IndDecl -> List Term -> Int -> Int -> List ( Int, Term ) -> Term
transport family params depth count constraints =
    let
        positions =
            List.range 1 (depth - 1) |> List.reverse

        original n =
            Var (n + count)

        go i pending done body =
            case pending of
                [] ->
                    body

                ( position, target ) :: rest ->
                    let
                        move n =
                            if n == position then
                                Var 1

                            else
                                Term.listGet (n - 1) done |> Maybe.withDefault (original n) |> Term.shiftAbove 0 2

                        dest =
                            Term.shiftAbove 0 (depth + count) target

                        familyAt =
                            List.foldl (\arg fn -> App fn arg)
                                (Global family.name)
                                (List.map (Term.shiftAbove 0 2) params ++ List.map move positions)

                        evidence =
                            App (App (App (Global "Eq") (Global "Nat")) (Term.shiftAbove 0 1 (original position))) (Var 0)

                        cast =
                            Rec
                                { indName = "Eq"
                                , motiveLevel = family.resultLevel
                                , params = [ Global "Nat", original position ]
                                , motive = Lam QZero "_index" (Global "Nat") (Lam QZero "_proof" evidence familyAt)
                                , minors = [ body ]
                                , indices = [ dest ]
                                , major = Var (count - 1 - i)
                                }

                        next =
                            List.indexedMap
                                (\j prev ->
                                    if j + 1 == position then
                                        dest

                                    else
                                        prev
                                )
                                done
                    in
                    go (i + 1) rest next cast
    in
    go 0 constraints (List.map original (List.reverse positions)) (Var count)


{-| Only contract the application of the motive, preserving every other
definition and redex for the tactics or the kernel to inspect.
-}
specialize : Term -> Term
specialize term =
    case term of
        App fn arg ->
            case specialize fn of
                Lam _ _ _ body ->
                    Term.substitute 0 [ arg ] body

                other ->
                    App other arg

        _ ->
            term


branch : Plan -> K.CtorDecl -> Branch
branch split ctor =
    let
        ( binders, conclusion ) =
            K.buildMinorType split.family ctor
                |> Term.substitute 0 (split.params ++ [ split.motive ])
                |> telescope

        fieldCount =
            List.length ctor.args

        ( conditions, body ) =
            telescope (specialize conclusion)

        count =
            List.length split.evidence
    in
    { fields = List.take fieldCount binders
    , hypotheses =
        List.drop fieldCount binders
            |> List.map (\( q, n, ty ) -> ( q, n, specialize ty ))
    , assumptions = List.take count conditions
    , target = wrap Pi (List.drop count conditions) body
    }


finish : Plan -> List Term -> Term
finish split minors =
    let
        rec =
            Rec
                { indName = split.family.name
                , params = split.params
                , indices = split.indices
                , major = split.major
                , motive = split.motive
                , motiveLevel = split.level
                , minors = minors
                }
    in
    List.foldl (\arg fn -> App fn arg) rec split.evidence

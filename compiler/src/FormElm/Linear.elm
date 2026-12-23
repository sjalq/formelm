module FormElm.Linear exposing (signedGoal, solve, standardAssociate)

{-| Generate ordinary proofs about the checked binary integers. Search
only proposes a sum of premises. To use that sum we reconstruct every
rearrangement and cancellation, and check the remaining closed inequality
by computation. No host integer arithmetic decides an object-level bound.
-}

import Dict
import FormElm.Elab exposing (ElabCtx)
import FormElm.Eliminate as Eliminate
import FormElm.Facts as Facts
import FormElm.Integer as Integer exposing (Digits(..), Whole(..))
import FormElm.Kernel as K
import FormElm.Kernel.Term exposing (Term(..))
import FormElm.Machine as Machine
import FormElm.Search as Search exposing (Progress(..), Search)
import FormElm.Sort as Sort
import Set


type alias Library =
    String


law : Library -> String -> List Term -> Term
law prefix name args =
    List.foldl (\x f -> App f x) (Global (prefix ++ name)) args


int : Term
int =
    Global Machine.tipe


bool : Term
bool =
    Global "Bool"


zero : Term
zero =
    Machine.fromWhole ZeroInt


one : Term
one =
    Machine.fromWhole (Positive One)


plus : Term -> Term -> Term
plus x y =
    App (App (Global (Machine.value "add")) x) y


neg : Term -> Term
neg x =
    App (Global (Machine.value "negate")) x


diff : Term -> Term -> Term
diff x y =
    plus x (neg y)


bound : Term -> Term
bound x =
    App (App (Global (Machine.value "noGreater")) x) zero


refl : Term -> Term -> Term
refl ty x =
    App (App (Global "Refl") ty) x


flip : Library -> Term -> Term -> Term -> Term -> Term
flip lib ty x y proof =
    law lib "flip" [ ty, x, y, proof ]


chain : Library -> Term -> Term -> Term -> Term -> Term -> Term -> Term
chain lib ty x y z first second =
    law lib "chain" [ ty, x, y, z, first, second ]


{-| The absence of a step means conversion suffices. We still supply a
Refl whenever the next rule asks for an equality.
-}
type alias Change =
    { start : Term, end : Term, step : Maybe Term }


unchanged : Term -> Change
unchanged x =
    Change x x Nothing


evidence : Change -> Term
evidence change =
    Maybe.withDefault (refl int change.start) change.step


follow : Library -> Change -> Change -> Change
follow lib first second =
    case ( first.step, second.step ) of
        ( Nothing, _ ) ->
            { second | start = first.start }

        ( _, Nothing ) ->
            { first | end = second.end }

        ( Just left, Just right ) ->
            Change first.start second.end
                (Just (chain lib int first.start first.end second.end left right))


addChanges : Library -> Change -> Change -> Change
addChanges lib left right =
    let
        reason =
            case ( left.step, right.step ) of
                ( Nothing, Nothing ) ->
                    Nothing

                _ ->
                    Just (law lib "sums" [ left.start, right.start, left.end, right.end, evidence left, evidence right ])
    in
    Change (plus left.start right.start) (plus left.end right.end) reason


type alias Atom =
    { positive : Bool, term : Term }


atomTerm : Atom -> Term
atomTerm atom =
    if atom.positive then
        atom.term

    else
        neg atom.term


type Piece
    = Constant Whole
    | Variable Atom
    | Sum Term Term
    | Expand Term Term


{-| Treat any other application as a single atom. In particular,
arithmetic inside an opaque function or a binder stays there.
-}
piece : Library -> Term -> Piece
piece lib term =
    let
        opaque =
            Variable (Atom True term)

        expand name x target =
            Expand target (flip lib int target term (law lib name [ x ]))
    in
    case Machine.whole term of
        Just n ->
            Constant n

        Nothing ->
            case term of
                App (App (Global op) x) y ->
                    if op == Machine.value "add" then
                        Sum x y

                    else if op == Machine.value "subtract" then
                        Sum x (neg y)

                    else
                        opaque

                App (Global op) x ->
                    if op == Machine.value "negate" then
                        case piece lib x of
                            Constant n ->
                                Constant (Integer.negate n)

                            Variable a ->
                                if a.positive then
                                    Variable { a | positive = False }

                                else
                                    Expand a.term (law lib "negateTwice" [ a.term ])

                            Sum a b ->
                                Expand (plus (neg a) (neg b)) (law lib "negateSum" [ a, b ])

                            Expand y proof ->
                                Expand (neg y) (law lib "signs" [ x, y, proof ])

                    else if op == Machine.value "next" then
                        expand "plusOne" x (plus x one)

                    else if op == Machine.value "previous" then
                        expand "minusOne" x (diff x one)

                    else
                        opaque

                _ ->
                    opaque


{-| A row is the right-associated sum of its signed atoms, ending with
a binary integer. Opposite occurrences cancel without sorting terms.
-}
type alias Row =
    { atoms : List Atom, offset : Whole }


empty : Row
empty =
    Row [] ZeroInt


value : Row -> Term
value row =
    List.foldr (\atom rest -> plus (atomTerm atom) rest) (Machine.fromWhole row.offset) row.atoms


opposed : Atom -> Atom -> Bool
opposed a b =
    a.positive /= b.positive && Eliminate.sameTerm a.term b.term


addAtom : Atom -> Row -> Row
addAtom term row =
    let
        cancel pending rev =
            case pending of
                [] ->
                    term :: row.atoms

                x :: xs ->
                    if opposed term x then
                        List.reverse rev ++ xs

                    else
                        cancel xs (x :: rev)
    in
    { row | atoms = cancel row.atoms [] }


addRows : Row -> Row -> Row
addRows a b =
    List.foldr addAtom { b | offset = Integer.add a.offset b.offset } a.atoms


negative : Row -> Row
negative row =
    Row (List.map (\a -> { a | positive = not a.positive }) row.atoms) (Integer.negate row.offset)


rowOf : Library -> Term -> Row
rowOf lib term =
    case piece lib term of
        Constant n ->
            Row [] n

        Variable atom ->
            Row [ atom ] ZeroInt

        Sum x y ->
            addRows (rowOf lib x) (rowOf lib y)

        Expand inner _ ->
            rowOf lib inner


{-| The reconstruction carries a proof of x + tail == result. Putting
a constant at the end or cancelling an atom uses one exchange per
intervening term.
-}
movePast : Library -> Term -> Atom -> Row -> ( Row, Change ) -> ( Row, Change )
movePast lib x first rest ( next, change ) =
    let
        y =
            atomTerm first

        z =
            value rest

        exchange =
            Change (plus x (plus y z)) (plus y (plus x z))
                (Just (law lib "exchange" [ x, y, z ]))
    in
    ( { next | atoms = first :: next.atoms }
    , follow lib exchange (addChanges lib (unchanged y) change)
    )


insertNumber : Library -> Whole -> Row -> ( Row, Change )
insertNumber lib n row =
    let
        x =
            Machine.fromWhole n
    in
    case row.atoms of
        [] ->
            let
                total =
                    Integer.add n row.offset
            in
            ( Row [] total, Change (plus x (value row)) (Machine.fromWhole total) Nothing )

        first :: more ->
            let
                rest =
                    Row more row.offset
            in
            movePast lib x first rest (insertNumber lib n rest)


insertAtom : Library -> Atom -> Row -> ( Row, Change )
insertAtom lib atom row =
    let
        x =
            atomTerm atom

        cancel pending =
            case pending.atoms of
                [] ->
                    Nothing

                first :: more ->
                    let
                        rest =
                            Row more pending.offset

                        rule =
                            if atom.positive then
                                "clear"

                            else
                                "clearLeft"
                    in
                    if opposed atom first then
                        Just
                            ( rest
                            , Change (plus x (value pending)) (value rest)
                                (Just (law lib rule [ atom.term, value rest ]))
                            )

                    else
                        cancel rest |> Maybe.map (movePast lib x first rest)
    in
    case cancel row of
        Just result ->
            result

        Nothing ->
            ( { row | atoms = atom :: row.atoms }, unchanged (plus x (value row)) )


collect : Library -> Term -> Row -> ( Row, Change )
collect lib term tail =
    case piece lib term of
        Constant n ->
            insertNumber lib n tail

        Variable atom ->
            insertAtom lib atom tail

        Sum x y ->
            let
                ( middle, right ) =
                    collect lib y tail

                ( result, left ) =
                    collect lib x middle

                z =
                    value tail

                associate =
                    Change (plus term z) (plus x (plus y z))
                        (Just (law lib "associate" [ x, y, z ]))
            in
            ( result, follow lib associate (follow lib (addChanges lib (unchanged x) right) left) )

        Expand inner proof ->
            let
                ( result, step ) =
                    collect lib inner tail
            in
            ( result, follow lib (addChanges lib (Change term inner (Just proof)) (unchanged (value tail))) step )


proveZero : Library -> Term -> Maybe Term
proveZero lib expression =
    if rowOf lib expression == empty then
        let
            ( _, combined ) =
                collect lib expression empty

            initial =
                flip lib int (plus expression zero) expression (law lib "addZero" [ expression ])
        in
        Just (chain lib int expression (plus expression zero) zero initial (evidence combined))

    else
        Nothing



{-| Each comparison comes with a proof that it has exactly the truth
value of the corresponding non-strict bound.
-}
type alias Test =
    { test : Term, expression : Term, equivalence : Term }


oppositeTest : Library -> Test -> Test
oppositeTest lib test =
    let
        invert =
            App (Global "notBool")

        target =
            plus (neg test.expression) one

        before =
            invert test.test

        after =
            invert (bound test.expression)
    in
    Test before target
        (chain lib bool before after (bound target)
            (law lib "sameTest" [ test.test, bound test.expression, test.equivalence ])
            (law lib "oppositeBound" [ test.expression ])
        )


comparison : Library -> Term -> Maybe Test
comparison lib condition =
    case condition of
        App (App (Global op) x) y ->
            if op == Machine.value "below" then
                Just (Test condition (plus (diff x y) one) (law lib "strict" [ x, y ]))

            else if op == Machine.value "noGreater" then
                Just (Test condition (diff x y) (law lib "atMost" [ x, y ]))

            else
                Nothing

        App (Global "notBool") inner ->
            comparison lib inner |> Maybe.map (oppositeTest lib)

        _ ->
            Nothing


type alias Premise =
    { expression : Term, row : Row, proof : Term }


true : Term
true =
    Global "True"


known : Library -> Test -> Term -> Premise
known lib test proof =
    let
        goal =
            bound test.expression
    in
    Premise test.expression (rowOf lib test.expression)
        (chain lib bool goal test.test true
            (flip lib bool test.test goal test.equivalence)
            proof
        )


premises : Library -> Facts.Fact -> List Premise
premises lib ( proof, ty ) =
    let
        fromEquality x y same =
            let
                make a b eq =
                    known lib
                        (Test (App (App (Global (Machine.value "noGreater")) a) b) (diff a b) (law lib "atMost" [ a, b ]))
                        (law lib "asBound" [ a, b, eq ])
            in
            [ make x y same, make y x (flip lib int x y same) ]

        fromBoolean test answer reason =
            case ( comparison lib test, answer ) of
                ( Just relation, Global "True" ) ->
                    [ known lib relation reason ]

                ( Just relation, Global "False" ) ->
                    [ known lib (oppositeTest lib relation) (law lib "falseTest" [ test, reason ]) ]

                ( Nothing, Global "True" ) ->
                    case test of
                        App (App (Global op) x) y ->
                            if op == Machine.value "equal" then
                                fromEquality x y (law lib "reflectEqual" [ x, y, reason ])

                            else
                                []

                        _ ->
                            []

                _ ->
                    []
    in
    case ty of
        App (App (App (Global "Eq") carrier) left) right ->
            if carrier == int then
                fromEquality left right proof

            else if carrier == bool then
                if left == true || left == Global "False" then
                    fromBoolean right left (flip lib bool left right proof)

                else
                    fromBoolean left right proof

            else
                []

        _ ->
            []


type alias Path =
    { remaining : Row, used : List Premise }


{-| Search only chooses coefficients. A premise is useful if subtracting
it can remove an outstanding atom. Breadth-first traversal prefers short
certificates. The number of attempts is independent of reduction fuel.
-}
findSum : List Premise -> Row -> Search Path
findSum available target =
    let
        extend path premise =
            let
                useful a =
                    List.any (\b -> a.positive == b.positive && Eliminate.sameTerm a.term b.term) path.remaining.atoms
            in
            if List.any useful premise.row.atoms then
                Just (Path (addRows path.remaining (negative premise.row)) (premise :: path.used))

            else
                Nothing

        search ( seen, pending, next ) =
            case pending of
                [] ->
                    Stop Nothing

                path :: rest ->
                    let
                        advance visited following =
                            case rest of
                                [] ->
                                    if List.isEmpty following then
                                        Stop Nothing

                                    else
                                        Continue ( visited, List.reverse following, [] )

                                _ ->
                                    Continue ( visited, rest, following )
                    in
                    if List.isEmpty path.remaining.atoms && Integer.noGreater path.remaining.offset ZeroInt then
                        Stop (Just path)

                    else if List.member path.remaining seen then
                        advance seen next

                    else
                        advance (path.remaining :: seen)
                            (List.foldl
                                (\premise paths ->
                                    case extend path premise of
                                        Just candidate ->
                                            candidate :: paths

                                        Nothing ->
                                            paths
                                )
                                next
                                available
                            )
    in
    Search.explore search ( [], [ Path target [] ], [] )


deriveBound : Library -> List Premise -> Term -> Search Term
deriveBound lib available target =
    let
        add premise ( total, prior ) =
            ( plus premise.expression total
            , law lib "sumBound" [ premise.expression, total, premise.proof, prior ]
            )

        finish path =
            let
                ( sum, proof ) =
                    List.foldl add ( Machine.fromWhole path.remaining.offset, refl bool true ) path.used

                transport equality =
                    chain lib bool (bound target) (bound sum) true
                        (law lib "compare" [ target, sum, law lib "differenceZero" [ target, sum, equality ] ])
                        proof
            in
            proveZero lib (diff target sum) |> Maybe.map transport |> Search.fromMaybe
    in
    findSum available (rowOf lib target) |> Search.andThen finish


proveEquality : Library -> List Premise -> Term -> Term -> Search Term
proveEquality lib available x y =
    let
        expression =
            diff x y

        finish proof =
            law lib "differenceZero" [ x, y, proof ]
    in
    case proveZero lib expression of
        Just proof ->
            Search.succeed (finish proof)

        Nothing ->
            deriveBound lib available expression
                |> Search.andThen
                    (\forward ->
                        deriveBound lib available (neg expression)
                            |> Search.map (\back -> finish (law lib "tight" [ expression, forward, back ]))
                    )


proveBool : Library -> List Premise -> Term -> Term -> Search Term
proveBool lib available left right =
    let
        prove test =
            deriveBound lib available test.expression
                |> Search.map (chain lib bool test.test (bound test.expression) true test.equivalence)

        equivalent a b =
            let
                finish eq =
                    chain lib bool a.test (bound a.expression) b.test a.equivalence
                        (chain lib bool (bound a.expression) (bound b.expression) b.test
                            (law lib "compare" [ a.expression, b.expression, eq ])
                            (flip lib bool b.test (bound b.expression) b.equivalence)
                        )
            in
            proveEquality lib available a.expression b.expression |> Search.map finish
    in
    case ( comparison lib left, right ) of
        ( Just test, Global "True" ) ->
            prove test

        ( Just test, Global "False" ) ->
            prove (oppositeTest lib test) |> Search.map (\p -> law lib "recoverFalse" [ left, p ])

        ( Just test, _ ) ->
            comparison lib right |> Search.fromMaybe |> Search.andThen (equivalent test)

        ( Nothing, Global "True" ) ->
            case left of
                App (App (Global op) x) y ->
                    if op == Machine.value "equal" then
                        proveEquality lib available x y |> Search.map (\p -> law lib "proveEqual" [ x, y, p ])

                    else
                        Search.miss

                _ ->
                    Search.miss

        _ ->
            Search.miss


standard : String
standard =
    "formelm/standard:LinearProofs:value:"


library : K.VerifiedEnv -> ElabCtx -> Maybe Library
library env ctx =
    let
        visible =
            ctx.names.values |> Dict.values |> List.filterMap Result.toMaybe |> Set.fromList

        complete prefix =
            List.all (\name -> Set.member (prefix ++ name) visible && K.lookupTheorem (prefix ++ name) env /= Nothing)
                [ "associate", "exchange", "clear", "clearLeft", "addZero", "differenceZero"
                , "plusOne", "minusOne", "negateTwice", "negateSum", "signs", "sums"
                , "flip", "chain", "tight", "sumBound", "compare", "strict", "atMost"
                , "oppositeBound", "falseTest", "sameTest", "recoverFalse", "asBound", "reflectEqual", "proveEqual"
                ]

        available key =
            if String.endsWith ":LinearProofs:value:associate" key && K.lookupTheorem key env /= Nothing then
                let
                    prefix =
                        String.dropRight (String.length "associate") key
                in
                if complete prefix then
                    Just prefix

                else
                    Nothing

            else
                Nothing
    in
    if K.lookupTheorem standardAssociate env /= Nothing then
        Just standard

    else
        Set.toList visible |> List.filterMap available |> List.head


standardAssociate : String
standardAssociate =
    standard ++ "associate"


{-| Avoid normalizing open comparisons as natural numbers while the
checked signed library is being loaded. Expanding a binary subtraction
against an unknown digit can duplicate every remaining comparison.
-}
signedGoal : Term -> Bool
signedGoal goal =
    let
        test expression =
            case expression of
                App (App (Global op) _) _ ->
                    op == Machine.value "below" || op == Machine.value "noGreater" || op == Machine.value "equal"

                App (Global "notBool") inner ->
                    test inner

                _ ->
                    False
    in
    case goal of
        App (App (App (Global eq) carrier) left) right ->
            Sort.base eq == "Eq" && (carrier == int || carrier == bool && (test left || test right))

        _ ->
            False


solve : K.VerifiedEnv -> ElabCtx -> Term -> Search Term
solve env ctx goal =
    let
        attempt carrier left right lib =
            let
                available =
                    List.concatMap (premises lib) (Facts.locals ctx)
            in
            if carrier == int then
                proveEquality lib available left right

            else if left == true || left == Global "False" then
                proveBool lib available right left |> Search.map (flip lib bool right left)

            else
                proveBool lib available left right
    in
    case goal of
        App (App (App (Global eq) carrier) left) right ->
            if Sort.base eq == "Eq" && (carrier == int || carrier == bool) then
                library env ctx |> Search.fromMaybe |> Search.andThen (attempt carrier left right)

            else
                Search.miss

        _ ->
            Search.miss

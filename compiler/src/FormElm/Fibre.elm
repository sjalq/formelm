module FormElm.Fibre exposing (Adapter, adapt, argument, restricted)

{-| A computation that eliminates a forced constructor must not accept
an arbitrary value of the unindexed Elm type. Give it the product of the
constructor's fields instead. Check the change of domain in the kernel.
For example, a vector of successor length is supplied as a pair of its
first element and its remaining vector.
-}

import FormElm.Eliminate as Eliminate
import FormElm.Kernel as K
import FormElm.Kernel.Term as Term exposing (Level(..), Quantity(..), Term(..))


type alias Shape =
    { ctor : K.CtorDecl
    , family : K.IndDecl
    , position : Int
    }


restricted : Term.RecApp -> Bool
restricted r =
    case r.motive of
        Lam _ _ _ (Lam _ _ _ (Rec byIndex)) ->
            byIndex.indName == "Nat" && byIndex.motiveLevel == LType 1 && byIndex.major == Var 1

        _ ->
            False


shapes : K.VerifiedEnv -> K.DefDecl -> List Shape
shapes env def =
    let
        forced i ( q, _, domain ) =
            case ( q, K.unrollApp domain ) of
                ( QZero, _ ) ->
                    Nothing

                ( _, ( Global name, args ) ) ->
                    K.lookupInd name env
                        |> Maybe.andThen
                            (\family ->
                                Eliminate.forced family (List.drop (List.length family.params) args)
                                    |> Maybe.map (\ctor -> Shape ctor family i)
                            )

                _ ->
                    Nothing
    in
    Eliminate.telescope def.ty |> Tuple.first |> List.indexedMap forced |> List.filterMap identity


apply : String -> List Term -> Term
apply name =
    List.foldl (\arg fn -> App fn arg) (Global name)


product : List Term -> Term
product fields =
    case fields of
        [] ->
            Global "Unit"

        [ only ] ->
            only

        first :: rest ->
            apply "Pair" [ first, product rest ]


unpack : List Term -> Term -> List Term
unpack fields pair =
    case fields of
        [] ->
            []

        [ _ ] ->
            [ pair ]

        first :: rest ->
            let
                args =
                    [ first, product rest, pair ]
            in
            apply "tupleFirst" args :: unpack rest (apply "tupleSecond" args)


pack : List ( Term, Term ) -> Term
pack fields =
    case fields of
        [] ->
            Global "TT"

        [ ( _, only ) ] ->
            only

        ( a, first ) :: rest ->
            apply "MkPair" [ a, product (List.map Tuple.first rest), first, pack rest ]


type alias Components =
    { parameters : List Term
    , fields : List Term
    }


components : Shape -> Term -> Result String Components
components selected domain =
    let
        ( head, args ) =
            K.unrollApp domain

        params =
            List.take (List.length selected.family.params) args

        indices =
            List.drop (List.length selected.family.params) args

        instantiate prefix fields =
            let
                field i ( q, _, ty ) =
                    if q == QZero || List.any (\j -> K.occursVar j ty) (List.range 0 (i - 1)) then
                        Err "An erased or dependent field cannot be placed in this product."

                    else
                        Ok (Term.substitute 0 prefix (Term.shiftAbove i -i ty))
            in
            List.indexedMap field fields
                |> List.foldr (Result.map2 (::)) (Ok [])
                |> Result.map (Components prefix)
    in
    if head /= Global selected.family.name || Eliminate.forced selected.family indices /= Just selected.ctor then
        Err "The argument does not force this constructor."

    else
        case ( selected.ctor.args, selected.ctor.indexArgs, indices ) of
            ( ( QZero, _, Global "Nat" ) :: fields, [ App (Global "Succ") (Var k) ], [ App (Global "Succ") predecessor ] ) ->
                if k == List.length fields then
                    instantiate (params ++ [ predecessor ]) fields

                else
                    Err "The length does not determine the erased field."

            _ ->
                instantiate params selected.ctor.args


type alias Adapter =
    { target : String, ty : Term, via : Term, result : Term }


adapt : K.VerifiedEnv -> K.DefDecl -> Result String ( K.DefDecl, Maybe Adapter )
adapt env def =
    let
        labels t =
            case t of
                Lam _ n _ body ->
                    n :: labels body

                _ ->
                    []

        original =
            labels def.body

        weaken =
            Term.shiftAbove 0 1

        -- Apply the actual checked definition to a reconstructed value.
        -- This checks the injection even if the original body ignores its
        -- argument. No new global or reduction rule enters the environment.
        change index pending ty fn =
            case ( pending, ty ) of
                ( [], _ ) ->
                    Ok ( ty, fn )

                ( selected :: remaining, Pi q name domain cod ) ->
                    let
                        intro arg constructed rest =
                            let
                                next =
                                    Term.substitute 0 [ constructed ] (Term.shiftAbove 1 1 cod)
                            in
                            change (index + 1) rest next (App (weaken fn) constructed)
                                |> Result.map (\( t, b ) -> ( Pi q name arg t, Lam q (Term.listGet index original |> Maybe.withDefault name) arg b ))

                        fromProduct parts =
                            intro (product parts.fields)
                                (apply selected.ctor.name
                                    (List.map weaken parts.parameters ++ unpack (List.map weaken parts.fields) (Var 0))
                                )
                                remaining
                    in
                    if index == selected.position then
                        components selected domain |> Result.andThen fromProduct

                    else
                        intro domain (Var 0) pending

                _ ->
                    Err "The index constraint is outside the function's argument telescope."

        validate ( ty, body ) =
            K.checkBody env ty body
                |> Result.andThen (\() -> K.normalizeInCtx K.defaultFuel env [] body)
                |> Result.andThen
                    (\normal ->
                        K.checkBody env ty normal
                            |> Result.andThen (\() -> K.convertInCtx env [] body normal)
                            |> Result.map
                                (\() ->
                                    ( { def | ty = ty, body = normal }
                                    , Just (Adapter def.name ty body normal)
                                    )
                                )
                    )
                |> Result.mapError K.errorToString
    in
    case shapes env def of
        [] ->
            Ok ( def, Nothing )

        constrained ->
            change 0 constrained def.ty (Global def.name) |> Result.andThen validate


{-| Keep the ordinary calling convention except for the argument whose
representation changed. The supplied term must reduce to the constructor.
-}
argument : K.VerifiedEnv -> List ( String, Quantity, Term ) -> Term -> Term -> Term -> Result String Term
argument env locals fn domain term =
    let
        ( head, previous ) =
            K.unrollApp fn

        selected =
            case head of
                Global name ->
                    K.lookupDef name env
                        |> Maybe.andThen
                            (\def ->
                                shapes env def
                                    |> List.filter (\s -> s.position == List.length previous)
                                    |> List.head
                            )

                _ ->
                    Nothing

        repackage constraint parts normal =
            let
                ( ctor, all ) =
                    K.unrollApp normal

                fields =
                    List.drop (List.length parts.parameters) all
            in
            if ctor == Global constraint.ctor.name && List.length fields == List.length parts.fields then
                Ok (pack (List.map2 Tuple.pair parts.fields fields))

            else
                Err "I cannot recover the fields of this indexed argument."
    in
    case selected of
        Just constraint ->
            components constraint domain
                |> Result.andThen
                    (\parts ->
                        K.normalizeInCtx K.defaultFuel env locals term
                            |> Result.mapError K.errorToString
                            |> Result.andThen (repackage constraint parts)
                    )

        Nothing ->
            Ok term

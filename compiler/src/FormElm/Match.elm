module FormElm.Match exposing (Definition, arguments, bind, definition, enter, select)

{-| An equation may refer to its own result on an immediate recursive
field. Replace that call with the matching recursor hypothesis. There is
no recursive global in the environment under construction.
-}

import FormElm.Eliminate as Eliminate exposing (Binder)
import FormElm.Kernel as K exposing (Quantity(..), Term(..))
import FormElm.Names as Names
import FormElm.Surface as S exposing (STerm(..))
import Set


type alias Definition =
    { name : String
    , parameters : List Binder
    , uses : List Use
    }


type alias Use =
    { inputs : List Term, result : Term, depth : Int }


definition : String -> Term -> STerm -> Definition
definition name ty body =
    let
        arity term =
            case term of
                SFunction names inner ->
                    List.length names + arity inner

                SLam _ _ _ inner ->
                    1 + arity inner

                _ ->
                    0
    in
    Definition name (List.take (arity body) (Tuple.first (Eliminate.telescope ty))) []


select : Names.Scope -> K.IndDecl -> List S.Branch -> Result String (List ( K.CtorDecl, S.Branch ))
select names family arms =
    let
        constructors =
            List.map .name family.ctors

        resolve remaining seen rev =
            case remaining of
                [] ->
                    Ok (List.reverse rev)

                arm :: rest ->
                    if arm.ctor == "_" then
                        if not (List.isEmpty rest) then
                            Err "Put the wildcard last. Any branch below it is unreachable."

                        else if Set.size seen == List.length constructors then
                            Err "Every constructor is covered. Remove the unreachable wildcard."

                        else
                            Ok (List.reverse (arm :: rev))

                    else
                        Names.resolve names False arm.ctor
                            |> Result.andThen
                                (\key ->
                                    if Set.member key seen then
                                        Err ("Duplicate case for " ++ arm.ctor ++ ".")

                                    else if not (List.member key constructors) then
                                        Err (arm.ctor ++ " is not a constructor of " ++ Names.display family.name ++ ".")

                                    else
                                        resolve rest (Set.insert key seen) ({ arm | ctor = key } :: rev)
                                )

        pair available ctor acc =
            case List.filter (\a -> a.ctor == ctor.name || a.ctor == "_") available |> List.head of
                Just arm ->
                    Result.map ((::) ( ctor, arm )) acc

                Nothing ->
                    Err ("Missing case for " ++ Names.local ctor.name ++ ".")
    in
    resolve arms Set.empty []
        |> Result.andThen (\available -> List.foldr (pair available) (Ok []) family.ctors)


bind : S.Branch -> Eliminate.Branch -> Result String (List Binder)
bind arm branch =
    let
        visible =
            List.filter (\( q, _, _ ) -> q /= QZero) branch.fields |> List.length

        supplied =
            List.length arm.names

        explicit =
            supplied == List.length branch.fields

        used =
            List.filter ((/=) "_") arm.names

        field ( q, _, ty ) ( remaining, rev ) =
            let
                hidden =
                    ( remaining, ( q, "_", ty ) :: rev )
            in
            if q == QZero && not explicit then
                hidden

            else
                case remaining of
                    name :: more ->
                        ( more, ( q, name, ty ) :: rev )

                    [] ->
                        hidden
    in
    if not explicit && supplied /= visible && arm.ctor /= "_" then
        Err (Names.local arm.ctor ++ " needs " ++ String.fromInt visible ++ " field names. Use _ to ignore a field.")

    else if List.length used /= Set.size (Set.fromList used) then
        Err "Give each field a different name."

    else
        List.foldl field ( arm.names, [] ) branch.fields
            |> Tuple.second
            |> List.reverse
            |> (\fields -> Ok (fields ++ branch.hypotheses ++ branch.assumptions))


{-| At each direct recursive field, specialize the original arguments at
the new indices and replace the scrutinee with that field. References into
the surrounding context are identified by level so names cannot capture
them in a nested branch.
-}
enter : Int -> Eliminate.Plan -> Eliminate.Branch -> Definition -> Definition
enter depth split branch def =
    let
        count =
            List.length def.parameters

        size =
            List.length branch.fields + List.length branch.hypotheses + List.length branch.assumptions

        outer =
            depth - size

        spine t args =
            case t of
                App f a ->
                    spine f (a :: args)

                _ ->
                    ( t, args )

        recursive i ( _, _, ty ) =
            case spine (K.shiftAbove 0 (size - i) ty) [] of
                ( Global family, args ) ->
                    if family == split.family.name then
                        Just ( i, List.drop (List.length split.params) args )

                    else
                        Nothing

                _ ->
                    Nothing

        use j ( field, indices ) =
            let
                update p =
                    let
                        variable =
                            Var (outer - 1 - p)
                    in
                    if variable == split.major then
                        Var (size - 1 - field)

                    else
                        List.map2 Tuple.pair split.indices indices
                            |> List.filter (\( original, _ ) -> original == variable)
                            |> List.head
                            |> Maybe.map Tuple.second
                            |> Maybe.withDefault (Var (depth - 1 - p))
            in
            Use (List.map update (List.range 0 (count - 1)))
                (Var (size - 1 - List.length branch.fields - j))
                depth

        uses =
            List.indexedMap recursive branch.fields |> List.filterMap identity |> List.indexedMap use
    in
    case split.major of
        Var i ->
            if outer - 1 - i < count && outer >= count then
                { def | uses = uses ++ def.uses }

            else
                def

        _ ->
            def


arguments :
    K.VerifiedEnv
    -> List ( String, Quantity, Term )
    -> (Term -> Result String Term)
    -> (Term -> STerm -> Result String Term)
    -> Definition
    -> List STerm
    -> Result String Term
arguments env locals infer elab def supplied =
    let
        implicit =
            List.length supplied == List.length (List.filter (\( q, _, _ ) -> q /= QZero) def.parameters)

        matches pending values args rev =
            case ( pending, values ) of
                ( [], [] ) ->
                    List.isEmpty args

                ( ( q, _, domain ) :: more, value :: rest ) ->
                    let
                        expected =
                            K.substitute 0 (List.reverse rev) domain

                        typed =
                            case infer value of
                                Ok actual ->
                                    K.convertInCtx env locals actual expected == Ok ()

                                Err _ ->
                                    False
                    in
                    if not typed then
                        False

                    else if implicit && q == QZero then
                        matches more rest args (value :: rev)

                    else
                        case args of
                            arg :: tail ->
                                elab expected arg == Ok value && matches more rest tail (value :: rev)

                            [] ->
                                False

                _ ->
                    False

        try uses =
            case uses of
                [] ->
                    Err ("Recursive calls to " ++ def.name ++ " must use a direct recursive field and keep the other arguments unchanged.")

                use :: rest ->
                    let
                        shift =
                            K.shiftAbove 0 (List.length locals - use.depth)
                    in
                    if matches def.parameters (List.map shift use.inputs) supplied [] then
                        Ok (shift use.result)

                    else
                        try rest
    in
    try def.uses

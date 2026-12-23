module FormElm.Kernel.Termination exposing (View, check)

{-| Infer decreases from the checked core, including recursor fields
and calls inside a higher-order traversal. A case result carries a
known origin only if all its branches return that same input or a
child of it. The result of a recursive call is never a child by fiat.
-}

import Dict exposing (Dict)
import FormElm.Descent as Descent exposing (Call, Origin(..))
import FormElm.Kernel.Term as Term exposing (Term(..))


type alias View =
    { application : Term -> ( Term, List Term )
    , occurs : String -> Term -> Bool
    , branches : String -> Maybe (List ( Int, Int ))
    , inline : String -> Maybe Term
    }


type alias Context =
    { view : View
    , arities : Dict String Int
    , caller : String
    , locals : List Origin
    , forwarded : Dict Int ( Int, List Term )
    }


type alias Trace =
    { origin : Origin, calls : List Call }


check : View -> List ( String, Term ) -> Result String (Dict String (List Int))
check view functions =
    let
        start i domains t =
            case t of
                Lam _ _ ty body ->
                    start (i + 1) (ty :: domains) body

                _ ->
                    ( i, domains, t )

        opened =
            List.map (\( n, body ) -> ( n, start 0 [] body )) functions

        arities =
            Dict.fromList (List.map (\( n, ( size, _, _ ) ) -> ( n, size )) opened)

        trace ( name, ( size, domains, body ) ) previous =
            let
                input i ty =
                    case view.application ty of
                        ( Global family, _ ) ->
                            case view.branches family of
                                Just _ ->
                                    Same (size - 1 - i)

                                Nothing ->
                                    Unknown

                        _ ->
                            Unknown

                ctx =
                    Context view arities name (List.indexedMap input domains) Dict.empty
            in
            previous
                |> Result.andThen
                    (\before ->
                        ensureClosed ctx domains
                            |> Result.andThen (\_ -> walk ctx body)
                            |> Result.map (\result -> result.calls ++ before)
                    )
    in
    List.foldl trace (Ok []) opened |> Result.andThen Descent.check


contains : Context -> Term -> Bool
contains ctx t =
    List.any (\key -> ctx.view.occurs key t) (Dict.keys ctx.arities)


ensureClosed : Context -> List Term -> Result String ()
ensureClosed ctx terms =
    if List.any (contains ctx) terms then
        Err ("Recursive reference in an annotation or motive of '" ++ ctx.caller ++ "'.")

    else
        Ok ()


many : Context -> List Term -> Result String (List Trace)
many ctx terms =
    List.foldr (\t acc -> Result.map2 (::) (walk ctx t) acc) (Ok []) terms


unknown : List Trace -> Trace
unknown results =
    Trace Unknown (List.concatMap .calls results)


walk : Context -> Term -> Result String Trace
walk ctx term =
    case term of
        Var i ->
            local ctx i []

        Global name ->
            call ctx name []

        Sort _ ->
            Ok (Trace Unknown [])

        Pi _ _ _ _ ->
            ensureClosed ctx [ term ] |> Result.map (\_ -> Trace Unknown [])

        Lam _ _ ty body ->
            ensureClosed ctx [ ty ]
                |> Result.andThen (\_ -> walk { ctx | locals = Unknown :: ctx.locals } body)
                |> Result.map (\inside -> Trace Unknown inside.calls)

        App _ _ ->
            let
                ( head, args ) =
                    ctx.view.application term
            in
            case head of
                Global name ->
                    call ctx name args

                Var i ->
                    local ctx i args

                Rec r ->
                    if List.any (isCallback ctx) args then
                        split ctx r args

                    else
                        many ctx (head :: args) |> Result.map unknown

                Lam _ _ _ _ ->
                    expanded ctx head args

                _ ->
                    many ctx (head :: args) |> Result.map unknown

        Let _ ty value body ->
            ensureClosed ctx [ ty ]
                |> Result.andThen (\_ -> walk ctx value)
                |> Result.andThen
                    (\bound ->
                        walk { ctx | locals = bound.origin :: ctx.locals } body
                            |> Result.map (\result -> Trace result.origin (bound.calls ++ result.calls))
                    )

        Rec r ->
            split ctx r []

        QuotType _ _ ->
            ensureClosed ctx [ term ] |> Result.map (\_ -> Trace Unknown [])

        QuotMk a r x ->
            many ctx [ a, r, x ] |> Result.map unknown

        QuotLift a r b f h x ->
            many ctx [ a, r, b, f, h, x ] |> Result.map unknown

        QuotSound a r x y proof ->
            many ctx [ a, r, x, y, proof ] |> Result.map unknown


{-| Applied recursors can thread a callback through the recursive
hypotheses. Check every branch with the same actual arguments. An IH
may only be used at those arguments, at the correct binder depth.
-}
split : Context -> Term.RecApp -> List Term -> Result String Trace
split ctx r args =
    let
        depth =
            List.length ctx.locals

        branch major ( fields, hypotheses ) minor =
            let
                origins =
                    List.repeat fields (Descent.child major.origin) ++ List.repeat hypotheses Unknown

                keep i =
                    Dict.insert (depth + fields + i) ( depth, args )

                scoped =
                    if List.isEmpty args then
                        ctx

                    else
                        { ctx | forwarded = List.foldl keep ctx.forwarded (List.range 0 (hypotheses - 1)) }
            in
            walkBranch scoped origins (List.map (Term.shiftAbove 0 (fields + hypotheses)) args) minor

        combine major prior results =
            let
                origin =
                    case results of
                        [] ->
                            Unknown

                        first :: more ->
                            List.foldl (\t -> Descent.common t.origin) first.origin more
            in
            Trace origin (major.calls ++ prior ++ List.concatMap .calls results)
    in
    ensureClosed ctx (r.motive :: r.params ++ r.indices)
        |> Result.andThen (\_ -> walk ctx r.major)
        |> Result.andThen
            (\major ->
                case ctx.view.branches r.indName of
                    Nothing ->
                        Err ("Unknown family " ++ r.indName)

                    Just constructors ->
                        if List.length constructors /= List.length r.minors then
                            Err ("Wrong number of branches for " ++ r.indName)

                        else
                            Result.map2 (combine major)
                                (strictCalls ctx args)
                                (List.map2 (branch major) constructors r.minors
                                    |> List.foldr (Result.map2 (::)) (Ok [])
                                )
            )


walkBranch : Context -> List Origin -> List Term -> Term -> Result String Trace
walkBranch ctx fields args minor =
    case ( fields, minor ) of
        ( [], _ ) ->
            apply ctx minor args []

        ( origin :: rest, Lam _ _ ty body ) ->
            ensureClosed ctx [ ty ]
                |> Result.andThen (\_ -> walkBranch { ctx | locals = origin :: ctx.locals } rest args body)

        _ ->
            if List.isEmpty args then
                walk ctx minor |> Result.map (\t -> Trace Unknown t.calls)

            else
                Err "Cannot verify the arguments of this recursive branch."


local : Context -> Int -> List Term -> Result String Trace
local ctx i args =
    let
        depth =
            List.length ctx.locals
    in
    case Dict.get (depth - 1 - i) ctx.forwarded of
        Nothing ->
            if List.isEmpty args then
                Ok (Trace (Term.listGet i ctx.locals |> Maybe.withDefault Unknown) [])

            else
                many ctx args |> Result.map unknown

        Just ( base, expected ) ->
            let
                count =
                    List.length expected
            in
            if List.take count args == List.map (Term.shiftAbove 0 (depth - base)) expected then
                many ctx (List.drop count args) |> Result.map unknown

            else
                Err "A higher-order traversal changes or leaks its recursive callback."


call : Context -> String -> List Term -> Result String Trace
call ctx name args =
    case Dict.get name ctx.arities of
        Just arity ->
            let
                record values =
                    let
                        arguments =
                            List.take arity (List.map .origin values ++ List.repeat arity Unknown)
                    in
                    Trace Unknown (Call ctx.caller name arguments :: List.concatMap .calls values)
            in
            many ctx args |> Result.map record

        Nothing ->
            if List.any (isCallback ctx) args then
                case ctx.view.inline name of
                    Just ((Lam _ _ _ _) as definition) ->
                        expanded ctx definition args

                    _ ->
                        many ctx args |> Result.map unknown

            else
                many ctx args |> Result.map unknown


isCallback : Context -> Term -> Bool
isCallback ctx arg =
    case ctx.view.application arg of
        ( Global name, supplied ) ->
            case Dict.get name ctx.arities of
                Just count ->
                    List.length supplied < count

                Nothing ->
                    False

        ( Lam _ _ _ _, [] ) ->
            contains ctx arg

        _ ->
            False


{-| Follow callbacks through transparent, already checked definitions.
Check all strict argument computations before substitution. This includes
arguments captured by a partial call, even if the callback is ignored.
-}
strictCalls : Context -> List Term -> Result String (List Call)
strictCalls ctx args =
    let
        before arg =
            if isCallback ctx arg then
                case ctx.view.application arg of
                    ( Lam _ _ ty _, _ ) ->
                        ensureClosed ctx [ ty ] |> Result.map (\_ -> Trace Unknown [])

                    ( _, captured ) ->
                        many ctx captured |> Result.map unknown

            else
                walk ctx arg
    in
    List.foldr (\x rest -> Result.map2 (::) (before x) rest) (Ok []) args
        |> Result.map (List.concatMap .calls)


expanded : Context -> Term -> List Term -> Result String Trace
expanded ctx fn args =
    strictCalls ctx args
        |> Result.andThen
            (\checks ->
                apply ctx fn args []
                    |> Result.map (\result -> Trace result.origin (checks ++ result.calls))
            )


apply : Context -> Term -> List Term -> List Term -> Result String Trace
apply ctx body remaining given =
    case ( body, remaining ) of
        ( Lam _ _ ty rest, x :: xs ) ->
            ensureClosed ctx [ ty ]
                |> Result.andThen (\_ -> apply ctx rest xs (x :: given))

        _ ->
            let
                applied =
                    Term.substitute 0 (List.reverse given) body
            in
            walk ctx (List.foldl (\arg f -> App f arg) applied remaining)

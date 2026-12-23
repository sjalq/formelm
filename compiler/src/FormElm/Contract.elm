module FormElm.Contract exposing (Proof, Spec, application, elaborate, prove, splitApp)

{-| A contract checks a signature against the actual definition. Its
predicate is a proposition in the argument telescope. At each use we close
the instantiated proposition over the caller's variables and path evidence,
then check the resulting proof in the kernel. Proof search is untrusted.
-}

import Dict
import FormElm.Elab as Elab
import FormElm.Kernel as K
import FormElm.Kernel.Term as Term exposing (Level(..), Quantity(..), Term(..))
import FormElm.Names as Names
import FormElm.Signature as Signature
import FormElm.Surface as S exposing (STerm(..), Tactic(..))
import FormElm.Tactic as Tactic
import Set


type alias Binder =
    ( Quantity, String, Term )


type alias Spec =
    { name : String
    , target : String
    , signature : Term
    , parameters : List Binder
    , goal : Term
    }


type alias Proof =
    { caller : String
    , target : String
    , line : Int
    , context : List Binder
    , arguments : List Term
    , body : Term
    }


application : Term -> List Term -> Term
application =
    List.foldl (\arg fn -> App fn arg)


splitApp : Term -> ( Term, List Term )
splitApp term =
    let
        go t args =
            case t of
                App f x ->
                    go f (x :: args)

                _ ->
                    ( t, args )
    in
    go term []


bind : (Quantity -> String -> Term -> Term -> Term) -> List Binder -> Term -> Term
bind make parameters term =
    List.foldr (\( q, n, ty ) -> make q n ty) term parameters


elaborate :
    K.VerifiedEnv
    -> Elab.ElabCtx
    -> { name : String, ty : STerm, requires : Maybe STerm }
    -> Result String Spec
elaborate env scope decl =
    let
        target =
            Dict.get decl.name scope.names.values
                |> Maybe.withDefault (Err ("Unknown function '" ++ decl.name ++ "'. Check the import and exposing list."))
                |> Result.andThen
                    (\key ->
                        K.lookupDef key env
                            |> Result.fromMaybe ("The implementation of " ++ decl.name ++ " must be certified total before a contract can use it.")
                    )

        signature def ty =
            K.sortInCtx env [] ty
                |> Result.andThen (\_ -> K.convertInCtx env [] def.ty ty)
                |> Result.mapError (\e -> "The signature must match " ++ Names.display def.name ++ ". " ++ K.errorToString e)
                |> Result.andThen (\_ -> arguments def.name ty ty scope [] Set.empty)

        arguments key ty rest ctx rev seen =
            case rest of
                Pi q n dom cod ->
                    if n /= "_" && Set.member n seen then
                        Err ("Duplicate argument '" ++ n ++ "' in the contract.")

                    else
                        arguments key ty cod (Elab.extendElabCtx n q dom ctx) (( q, n, dom ) :: rev) (Set.insert n seen)

                _ ->
                    let
                        params =
                            List.reverse rev

                        condition =
                            case decl.requires of
                                Just p ->
                                    predicate env ctx p

                                Nothing ->
                                    nonempty env params
                    in
                    if not (List.any (\( q, _, _ ) -> q /= QZero) params) then
                        Err "A contract needs at least one runtime argument."

                    else
                        condition
                            |> Result.andThen
                                (\goal ->
                                    K.sortInCtx env [] (bind Pi params goal)
                                        |> Result.mapError K.errorToString
                                        |> Result.andThen
                                            (\sort ->
                                                if sort == LProp then
                                                    Ok (Spec decl.name key ty params goal)

                                                else
                                                    Err "A precondition must be a Bool or a proposition."
                                            )
                                )
    in
    Result.map2 Tuple.pair target (Elab.elabSignature env scope Signature.Contract decl.ty |> Result.map Tuple.second)
        |> Result.andThen (\( def, ty ) -> signature def ty)


predicate : K.VerifiedEnv -> Elab.ElabCtx -> STerm -> Result String Term
predicate env ctx surface =
    Elab.elabTerm env ctx surface
        |> Result.andThen
            (\p ->
                Elab.inferCoreInElabCtx env ctx p
                    |> Result.andThen
                        (\ty ->
                            if K.convertInCtx env ctx.locals ty (Global "Bool") == Ok () then
                                Ok (application (Global "Eq") [ Global "Bool", p, Global "True" ])

                            else if K.convertInCtx env ctx.locals ty (Sort LProp) == Ok () then
                                Ok p

                            else
                                Err ("A precondition must be a Bool or a proposition. This expression has type " ++ Elab.formatCoreTerm ctx ty ++ ".")
                        )
            )


{-| Compatibility with the original nonempty convention. Any other domain
needs an explicit predicate. Recognize only the actual List family or a
single-constructor product of two lists of the same type. Compare the
argument with the empty value built from those checked constructors.
-}
nonempty : K.VerifiedEnv -> List Binder -> Result String Term
nonempty env params =
    let
        unsupported =
            Err "Write a precondition on a new line, such as `requires xs /= []`."

        notEmpty ty value nil =
            Ok (App (Global "Not") (application (Global "Eq") [ ty, value, nil ]))

        first args =
            case args of
                [] ->
                    unsupported

                ( QZero, _, _ ) :: rest ->
                    first rest

                ( _, _, dom ) :: rest ->
                    let
                        index =
                            List.length rest

                        ty =
                            Term.shiftAbove 0 (index + 1) dom
                    in
                    case splitApp ty of
                        ( Global "List", [ a ] ) ->
                            notEmpty ty (Var index) (App (Global "Nil") a)

                        ( Global family, [ a ] ) ->
                            case K.lookupInd family env of
                                Just ind ->
                                    case ind.ctors of
                                        [ ctor ] ->
                                            let
                                                lists =
                                                    List.indexedMap (\i ( q, _, t ) -> ( q, t ) == ( QMany, App (Global "List") (Var i) )) ctor.args

                                                nil =
                                                    App (Global "Nil") a
                                            in
                                            if List.isEmpty ind.indices && List.length ind.params == 1 && lists == [ True, True ] then
                                                notEmpty ty (Var index) (application (Global ctor.name) [ a, nil, nil ])

                                            else
                                                unsupported

                                        _ ->
                                            unsupported

                                Nothing ->
                                    unsupported

                        _ ->
                            unsupported
    in
    first params


prove : K.VerifiedEnv -> Elab.ElabCtx -> String -> Int -> Spec -> Term -> Result String Proof
prove env ctx caller line spec call =
    let
        ( head, args ) =
            splitApp call

        arity =
            List.length spec.parameters

        actual =
            List.take arity args

        goal =
            Term.substitute 0 actual spec.goal

        binders =
            List.reverse ctx.locals |> List.map (\( name, q, ty ) -> ( q, name, ty ))

        statement =
            bind Pi binders (application (bind Lam spec.parameters spec.goal) actual)

        check body =
            let
                closed =
                    bind Lam binders body
            in
            K.checkTheorem env "$contract" statement closed
                |> Result.mapError K.errorToString
                |> Result.map (\_ -> Proof caller spec.target line binders actual closed)

        attempt scripts =
            case scripts of
                [] ->
                    Err ("Cannot prove " ++ Elab.formatCoreTerm ctx goal)

                script :: rest ->
                    case Tactic.runInCtx env ctx goal script |> Result.andThen check of
                        Ok proof ->
                            Ok proof

                        Err _ ->
                            attempt rest
    in
    if head /= Global spec.target || List.length args < arity then
        Err "A refined function cannot escape unapplied or into a higher-order argument."

    else
        attempt (strategies ctx)


strategies : Elab.ElabCtx -> List (List Tactic)
strategies ctx =
    let
        facts =
            List.filterMap
                (\( n, _, _ ) ->
                    if String.startsWith "$path" n then
                        Just n

                    else
                        Nothing
                )
                ctx.locals

        rewrites =
            List.filterMap
                (\( n, _, ty ) ->
                    if String.startsWith "$path" n && Tuple.first (splitApp ty) == Global "Eq" then
                        Just (TRewrite False (SVar n))

                    else
                        Nothing
                )
                ctx.locals

        disprove field =
            [ TIntro [ "$eq" ], TInjection "$eq" [ "$front", "$back" ], TDiscriminate field ]

        simple =
            [ [ TRefl ]
            , [ TIntro [ "$eq" ], TDiscriminate "$eq" ]
            , disprove "$front"
            , disprove "$back"
            , [ TOmega ]
            ]

        fromPath =
            if List.isEmpty facts then
                []

            else
                List.map (\n -> [ TExact (SVar n) ]) facts
                    ++ (if List.isEmpty rewrites then
                            []

                        else
                            List.map ((++) rewrites) simple
                                ++ (if List.length rewrites > 1 then
                                        List.concatMap (\r -> List.map ((::) r) simple) rewrites

                                    else
                                        []
                                   )
                       )
    in
    simple ++ fromPath ++ [ [ TDecide ] ]

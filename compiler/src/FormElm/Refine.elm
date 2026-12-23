module FormElm.Refine exposing (Source, checkRefinements)

{-| Discharge contracts only after the entire import graph has been checked.
Walk the canonical syntax even for callers outside the certified fragment.
An opaque caller can contain a closed, provably safe call. An opaque argument
cannot supply evidence for a precondition.
-}

import Compiler.Core.Annotation as A
import Compiler.IR.Canonical as Can
import Data.Map
import Dict exposing (Dict)
import FormElm.Bridge as Bridge
import FormElm.Contract as Contract exposing (application)
import FormElm.Elab as Elab
import FormElm.Kernel as K
import FormElm.Kernel.Term as Term exposing (Level(..), Quantity(..), Term(..))
import FormElm.Names as Names


type alias Source =
    { canMod : Can.Module
    , annotations : Dict String (Can.Annotation String)
    , nodeTypes : Dict Int (Can.Type String)
    , dependent : List String
    }


type alias Scope =
    { env : K.VerifiedEnv
    , specs : Dict String Contract.Spec
    , ctx : Elab.ElabCtx
    , nodeTypes : Dict Int (Can.Type String)
    , caller : String
    }


type alias Checks =
    List (Result String Contract.Proof)


checkRefinements : K.VerifiedEnv -> Dict String Contract.Spec -> Source -> Result (List String) (List Contract.Proof)
checkRefinements env specs { canMod, annotations, nodeTypes, dependent } =
    let
        (Can.Module data) =
            canMod

        scope name =
            let
                variable v =
                    Elab.extendElabCtx ("$tv_" ++ v) QZero (Sort (LType 0))

                ctx =
                    case Dict.get name annotations of
                        Just (Can.Forall vars _) ->
                            List.foldl variable Elab.emptyElabCtx (Dict.keys vars)

                        Nothing ->
                            Elab.emptyElabCtx
            in
            Scope env specs ctx nodeTypes (Names.valueKey data.name name)

        checkDef def =
            let
                ( name, args, body ) =
                    definition def
            in
            walk (List.foldl bindPattern (scope name) args) body

        declarations decls rev =
            case decls of
                Can.SaveTheEnvironment ->
                    List.concat (List.reverse rev)

                Can.Declare def rest ->
                    declarations rest (checkDef def :: rev)

                Can.DeclareRec first others rest ->
                    declarations rest (List.concatMap checkDef (first :: others) :: rev)

        checkDependent name =
            let
                here =
                    scope name
            in
            case K.lookupDef here.caller env of
                Just def ->
                    walkCore here def.body

                Nothing ->
                    [ Err ("Missing checked body for " ++ name) ]

        collect result acc =
            case ( result, acc ) of
                ( Ok proof, Ok proofs ) ->
                    Ok (proof :: proofs)

                ( Err e, Ok _ ) ->
                    Err [ e ]

                ( Err e, Err errors ) ->
                    Err (e :: errors)

                ( Ok _, Err errors ) ->
                    Err errors
    in
    if Dict.isEmpty specs then
        Ok []

    else
        List.foldr collect (Ok []) (declarations data.decls [] ++ List.concatMap checkDependent dependent)


definition : Can.Def -> ( String, List Can.Pattern, Can.Expr )
definition def =
    case def of
        Can.Def (A.At _ n) args body ->
            ( n, args, body )

        Can.TypedDef (A.At _ n) _ args body _ ->
            ( n, List.map Tuple.first args, body )


extend : String -> Quantity -> Term -> Scope -> Scope
extend name q ty scope =
    { scope | ctx = Elab.extendElabCtx name q ty scope.ctx }


variables : Scope -> List String
variables scope =
    List.map (\( n, _, _ ) -> n) scope.ctx.locals


lift : Scope -> Can.Expr -> Result String Term
lift scope =
    Bridge.liftExpression scope.env scope.nodeTypes (variables scope)


nodeType : Scope -> Int -> Maybe Term
nodeType scope id =
    Dict.get id scope.nodeTypes
        |> Maybe.andThen (Bridge.liftCanType scope.env (variables scope) >> Result.toMaybe)


check : Scope -> Int -> Contract.Spec -> Result String Term -> Result String Contract.Proof
check scope line spec call =
    let
        location =
            if line > 0 then
                " (line " ++ String.fromInt line ++ ")"

            else
                ""
    in
    call
        |> Result.andThen (Contract.prove scope.env scope.ctx scope.caller line spec)
        |> Result.mapError
            (\err ->
                "FormElm refinement error in '"
                    ++ Names.local scope.caller
                    ++ "'"
                    ++ location
                    ++ " for '"
                    ++ Names.display spec.target
                    ++ "'. "
                    ++ err
            )


{-| Peel an entire application before visiting its head, including nested
parentheses and pipelines. Visiting an inner partial application separately
would incorrectly report an escape.
-}
spine : Can.Expr -> List Can.Expr -> ( Can.Expr, List Can.Expr )
spine ((A.At _ info) as expr) tail =
    case info.node of
        Can.Call fn args ->
            spine fn (args ++ tail)

        Can.Binop "|>" _ _ _ x fn ->
            spine fn (x :: tail)

        Can.Binop "<|" _ _ _ fn x ->
            spine fn (x :: tail)

        _ ->
            ( expr, tail )


walk : Scope -> Can.Expr -> Checks
walk scope expr =
    let
        ( A.At (A.Region (A.Position row _) _) info, args ) =
            spine expr []

        reference home n =
            case Dict.get (Names.valueKey home n) scope.specs of
                Nothing ->
                    []

                Just spec ->
                    [ check scope row spec (lift scope expr) ]

        visit =
            walk scope

        nested def =
            let
                ( _, pats, body ) =
                    definition def
            in
            walk (List.foldl bindPattern scope pats) body

        branches current arms fallback =
            case arms of
                [] ->
                    walk current fallback

                ( condition, yes ) :: rest ->
                    walk current condition
                        ++ walk (assuming current condition True) yes
                        ++ branches (assuming current condition False) rest fallback

        head =
            case info.node of
                Can.VarTopLevel home n ->
                    reference home n

                Can.VarForeign home n _ ->
                    reference home n

                Can.VarOperator _ home n _ ->
                    reference home n

                Can.Binop op home n _ left right ->
                    let
                        rightScope =
                            case ( op, Names.valueName scope.env home n ) of
                                ( "&&", "andBool" ) ->
                                    assuming scope left True

                                ( "||", "orBool" ) ->
                                    assuming scope left False

                                _ ->
                                    scope
                    in
                    reference home n ++ visit left ++ walk rightScope right

                Can.List values ->
                    List.concatMap visit values

                Can.Negate body ->
                    visit body

                Can.Tuple a b c ->
                    visit a ++ visit b ++ Maybe.withDefault [] (Maybe.map visit c)

                Can.Lambda pats body ->
                    walk (List.foldl bindPattern scope pats) body

                Can.If arms fallback ->
                    branches scope arms fallback

                Can.Let def body ->
                    nested def ++ walk (letScope scope def) body

                Can.LetRec defs body ->
                    List.concatMap nested defs ++ visit body

                Can.LetDestruct pat value body ->
                    visit value ++ walk (matching scope value pat) body

                Can.Case scrut arms ->
                    visit scrut ++ cases scope scrut arms

                Can.Record fields ->
                    List.concatMap visit (Data.Map.values fields)

                Can.Update record fields ->
                    visit record ++ List.concatMap (\(Can.FieldUpdate _ v) -> visit v) (Data.Map.values fields)

                Can.Access record _ ->
                    visit record

                _ ->
                    []
    in
    head ++ List.concatMap visit args


{-| A let-bound value has an equality with its definition. Functions
and recursive bindings need separate termination evidence.
-}
letScope : Scope -> Can.Def -> Scope
letScope scope def =
    case definition def of
        ( name, [], value ) ->
            case lift scope value of
                Ok term ->
                    case Elab.inferCoreInElabCtx scope.env scope.ctx term of
                        Ok ty ->
                            extend name QMany ty scope
                                |> fact (equality (Term.shiftAbove 0 1 ty) (Var 0) (Term.shiftAbove 0 1 term))

                        Err _ ->
                            scope

                Err _ ->
                    scope

        _ ->
            scope


equality : Term -> Term -> Term -> Term
equality ty lhs rhs =
    application (Global "Eq") [ ty, lhs, rhs ]


fact : Term -> Scope -> Scope
fact proposition scope =
    if K.sortInCtx scope.env scope.ctx.locals proposition == Ok LProp then
        extend ("$path" ++ String.fromInt (List.length scope.ctx.locals)) QZero proposition scope

    else
        scope


assuming : Scope -> Can.Expr -> Bool -> Scope
assuming scope condition truth =
    case lift scope condition of
        Ok term ->
            assumeBool term truth scope

        Err _ ->
            scope


assumeBool : Term -> Bool -> Scope -> Scope
assumeBool term truth scope =
    let
        after =
            fact
                (equality (Global "Bool")
                    term
                    (Global
                        (if truth then
                            "True"

                         else
                            "False"
                        )
                    )
                )
                scope

        under t current =
            Term.shiftAbove 0 (List.length current.ctx.locals - List.length scope.ctx.locals) t

        both a b =
            let
                next =
                    assumeBool (under a after) truth after
            in
            assumeBool (under b next) truth next
    in
    case term of
        App (Global "notBool") arg ->
            assumeBool (under arg after) (not truth) after

        App (App (Global "andBool") a) b ->
            if truth then
                both a b

            else
                after

        App (App (Global "orBool") a) b ->
            if truth then
                after

            else
                both a b

        _ ->
            after


cases : Scope -> Can.Expr -> List Can.CaseBranch -> Checks
cases scope scrut arms =
    case arms of
        [] ->
            []

        (Can.CaseBranch pat body) :: rest ->
            let
                -- Only a fully determined pattern can exclude a single
                -- value without binding any new variables, e.g. [].
                next =
                    case patternEquality scope scrut pat of
                        Just eq ->
                            fact (App (Global "Not") eq) scope

                        Nothing ->
                            scope
            in
            walk (matching scope scrut pat) body ++ cases next scrut rest


matching : Scope -> Can.Expr -> Can.Pattern -> Scope
matching scope value pat =
    let
        bound =
            bindPattern pat scope
    in
    case patternEquality bound value pat of
        Just eq ->
            fact eq bound

        Nothing ->
            bound


patternEquality : Scope -> Can.Expr -> Can.Pattern -> Maybe Term
patternEquality scope ((A.At _ info) as value) pat =
    Maybe.map3 equality
        (nodeType scope info.id)
        (Result.toMaybe (lift scope value))
        (patternTerm scope pat)


anonymous : Int -> String
anonymous id =
    "$any" ++ String.fromInt id


bindPattern : Can.Pattern -> Scope -> Scope
bindPattern (A.At _ info) scope =
    let
        bind n =
            case nodeType scope info.id of
                Just ty ->
                    extend n QMany ty scope

                Nothing ->
                    scope
    in
    case info.node of
        Can.PAnything ->
            bind (anonymous info.id)

        Can.PVar n ->
            bind n

        Can.PAlias pat n ->
            bindPattern pat (bind n)

        Can.PTuple a b c ->
            List.foldl bindPattern scope (a :: b :: Maybe.withDefault [] (Maybe.map List.singleton c))

        Can.PList elements ->
            List.foldl bindPattern scope elements

        Can.PCons x xs ->
            bindPattern xs (bindPattern x scope)

        Can.PCtor r ->
            List.foldl (\(Can.PatternCtorArg _ _ p) -> bindPattern p) scope r.args

        _ ->
            scope


patternTerm : Scope -> Can.Pattern -> Maybe Term
patternTerm scope (A.At _ info) =
    let
        local name =
            variables scope |> List.indexedMap Tuple.pair |> List.filter (\( _, n ) -> name == n) |> List.head |> Maybe.map (Tuple.first >> Var)

        params =
            nodeType scope info.id |> Maybe.map (Contract.splitApp >> Tuple.second)

        cons a =
            application (Global "Cons") [ a ]

        ctor name fields =
            Maybe.map2 (\ts values -> application (Global name) (ts ++ values))
                params
                (List.foldr (\pat -> Maybe.map2 (::) (patternTerm scope pat)) (Just []) fields)
    in
    case info.node of
        Can.PAnything ->
            local (anonymous info.id)

        Can.PVar n ->
            local n

        Can.PAlias pat _ ->
            patternTerm scope pat

        Can.PUnit ->
            Just (Global "TT")

        Can.PBool _ b ->
            Just
                (Global
                    (if b then
                        "True"

                     else
                        "False"
                    )
                )

        Can.PTuple a b Nothing ->
            ctor "MkPair" [ a, b ]

        Can.PTuple a b (Just c) ->
            ctor "MkTriple" [ a, b, c ]

        Can.PCons x xs ->
            ctor "Cons" [ x, xs ]

        Can.PList elements ->
            case params of
                Just [ a ] ->
                    List.foldr
                        (\pat -> Maybe.map2 (\x xs -> App (App (cons a) x) xs) (patternTerm scope pat))
                        (Just (App (Global "Nil") a))
                        elements

                _ ->
                    Nothing

        Can.PCtor r ->
            ctor (Names.valueName scope.env r.home r.name) (List.map (\(Can.PatternCtorArg _ _ p) -> p) r.args)

        _ ->
            Nothing


{-| Checked dependent equations have a Core body even when they have
no ordinary Elm body. Types, motives and proof statements are erased.
-}
walkCore : Scope -> Term -> Checks
walkCore scope term =
    let
        ( head, args ) =
            Contract.splitApp term

        visit =
            walkCore scope

        result =
            case head of
                Global n ->
                    case Dict.get n scope.specs of
                        Just spec ->
                            [ check scope 0 spec (Ok term) ]

                        Nothing ->
                            []

                Lam q n dom body ->
                    walkCore (extend n q dom scope) body

                Let n ty value body ->
                    visit value ++ walkCore (extend n QMany ty scope) body

                Rec rec ->
                    visit rec.major ++ List.concatMap visit rec.minors

                QuotMk _ _ value ->
                    visit value

                QuotLift _ _ _ fn _ value ->
                    visit fn ++ visit value

                _ ->
                    []
    in
    result ++ List.concatMap visit args

module FormElm.Runtime exposing (Projection, project)

{-| Project checked computational definitions to ordinary Elm. Read binder
quantities from the core, including the formal parameter of each application.
Never infer relevance from how a variable is spelled or used. A definition
without an Elm representation stays available for proofs only.

The caller parses, solves and exhaustiveness-checks the resulting module.

-}

import Compiler.Lexer.Identifier as Identifier
import Dict exposing (Dict)
import FormElm.Bounds as Bounds
import FormElm.Characters as Characters
import FormElm.Elab as Elab
import FormElm.Equality as Equality
import FormElm.Machine as Machine
import FormElm.Fibre as Fibre
import FormElm.Kernel as K
import FormElm.Kernel.Term as Term exposing (Level(..), Quantity(..), Term(..))
import FormElm.Names as Names
import Set exposing (Set)


type alias Projection =
    { emitted : List String
    , adapters : List Fibre.Adapter
    , logical : List ( String, String )
    , source : String
    }


type alias Context =
    { env : K.VerifiedEnv
    , elab : Elab.ElabCtx
    , bindings : List Binding
    , taken : Set String
    , types : Dict String String
    , values : Dict String String
    }


type Binding
    = Erased
    | Parameter String
    | Value String


type alias Expr =
    { form : Form
    , text : String
    , uses : Set String
    }


type Form
    = Atom
    | Application
    | Block


project : K.VerifiedEnv -> Elab.ElabCtx -> Names.Interface -> Dict String Names.Interface -> List String -> Projection
project env elab self imports definitions =
    let
        hidden iface =
            Set.toList iface.proofOnly |> List.map (Names.valueKey iface.home)

        unavailable =
            Set.fromList
                (List.concatMap hidden (Dict.values imports)
                    ++ List.map (Names.valueKey self.home) definitions
                    ++ List.map Tuple.first (K.listTheorems env)
                )

        values =
            spellings elab.names.values |> Dict.filter (\k _ -> not (Set.member k unavailable))

        ctx =
            { env = env
            , elab = elab
            , bindings = []
            , taken = Set.fromList (Dict.keys elab.names.values)
            , types = spellings elab.names.types
            , values = values
            }

        add name ( scope, projection ) =
            let
                key =
                    Names.valueKey self.home name

                render def =
                    Bounds.check def
                        |> Result.andThen (Fibre.adapt env)
                        |> Result.andThen (\( target, adapter ) -> encode scope name target |> Result.map (Tuple.pair adapter))
            in
            case K.lookupDef key env |> Result.fromMaybe "Missing checked definition." |> Result.andThen render of
                Err reason ->
                    ( scope, { projection | logical = ( name, reason ) :: projection.logical } )

                Ok ( adapter, source ) ->
                    ( { scope | values = Dict.insert key name scope.values }
                    , { projection
                        | emitted = name :: projection.emitted
                        , adapters = Maybe.map (\a -> a :: projection.adapters) adapter |> Maybe.withDefault projection.adapters
                        , source = projection.source ++ "\n\n" ++ source ++ "\n"
                      }
                    )
    in
    List.foldl add ( ctx, Projection [] [] [] "" ) definitions |> Tuple.second


spellings : Dict String (Result String String) -> Dict String String
spellings names =
    let
        insert aliasName resolved found =
            case resolved of
                Err _ ->
                    found

                Ok key ->
                    case Dict.get key found of
                        Just old ->
                            if String.length old <= String.length aliasName then
                                found

                            else
                                Dict.insert key aliasName found

                        Nothing ->
                            Dict.insert key aliasName found
    in
    Dict.foldl insert Dict.empty names


encode : Context -> String -> K.DefDecl -> Result String String
encode ctx name def =
    K.sortInCtx ctx.env [] def.ty
        |> Result.mapError K.errorToString
        |> Result.andThen
            (\level ->
                if level == LProp then
                    Err "A proposition has no runtime value."

                else
                    Result.map2
                        (\ty body -> name ++ " : " ++ ty ++ "\n" ++ body)
                        (signature ctx 0 def.ty)
                        (equation ctx name def.ty def.body [])
            )


equation : Context -> String -> Term -> Term -> List String -> Result String String
equation ctx name ty body rev =
    case ( ty, body ) of
        ( Pi QZero _ _ cod, Lam QZero label domain rest ) ->
            equation (bind Erased QZero label domain ctx) name cod rest rev

        ( Pi q original _ cod, Lam _ label domain rest ) ->
            let
                n =
                    prefer ctx original (prefer ctx label (fresh "v" ctx))
            in
            equation (bind (Value n) q label domain ctx) name cod rest (n :: rev)

        _ ->
            let
                args =
                    List.reverse rev

                output b =
                    String.join " " (name :: List.map (argument b) args) ++ " =\n" ++ indent b.text

                callOn subject field =
                    args
                        |> List.map
                            (\a ->
                                variable
                                    (if a == subject then
                                        field

                                     else
                                        a
                                    )
                            )
                        |> List.foldl (\a f -> call f a) (literal name)
            in
            case body of
                Rec r ->
                    case r.major of
                        Var i ->
                            case Term.listGet i ctx.bindings of
                                Just (Value subject) ->
                                    recursion ctx (Just (callOn subject)) r |> Result.map output

                                _ ->
                                    Err "The case subject was erased."

                        _ ->
                            expression ctx body |> Result.map output

                _ ->
                    expression ctx body |> Result.map output


prefer : Context -> String -> String -> String
prefer ctx name fallback =
    let
        ( end, _ ) =
            Identifier.chompLower name 0 (String.length name) 1
    in
    if end > 0 && end == String.length name && not (Identifier.isReservedWord name || Set.member name ctx.taken) then
        name

    else
        fallback


indent : String -> String
indent text =
    String.lines text
        |> List.map
            (\s ->
                if s == "" then
                    ""

                else
                    "    " ++ s
            )
        |> String.join "\n"


parens : String -> String
parens text =
    "(" ++ text ++ ")"


fresh : String -> Context -> String
fresh prefix ctx =
    let
        loop i =
            let
                name =
                    prefix ++ String.fromInt i
            in
            if Set.member name ctx.taken then
                loop (i + 1)

            else
                name
    in
    if Set.member prefix ctx.taken then
        loop (List.length ctx.bindings)

    else
        prefix


bind : Binding -> Quantity -> String -> Term -> Context -> Context
bind binding q label domain ctx =
    { ctx
        | bindings = binding :: ctx.bindings
        , elab = Elab.extendElabCtx label q domain ctx.elab
        , taken =
            case binding of
                Parameter name ->
                    Set.insert name ctx.taken

                Value name ->
                    Set.insert name ctx.taken

                _ ->
                    ctx.taken
    }


signature : Context -> Int -> Term -> Result String String
signature ctx precedence ty =
    case ty of
        Pi QZero name domain codomain ->
            let
                binding =
                    case domain of
                        Sort LProp ->
                            Erased

                        Sort _ ->
                            Parameter (prefer ctx name (fresh "t" ctx))

                        _ ->
                            Erased
            in
            signature (bind binding QZero name domain ctx) precedence codomain

        Pi q name domain codomain ->
            Result.map2 (\a b -> parenthesize (precedence > 0) (a ++ " -> " ++ b))
                (signature ctx 1 domain)
                (signature (bind Erased q name domain ctx) 0 codomain)

        Var i ->
            case Term.listGet i ctx.bindings of
                Just (Parameter n) ->
                    Ok n

                _ ->
                    Err "A runtime type depends on an erased value."

        _ ->
            case K.unrollApp ty of
                ( Global name, args ) ->
                    case K.lookupInd name ctx.env of
                        Just family ->
                            if family.resultLevel == LProp then
                                Err "Proofs have no Elm type."

                            else
                                traverse
                                    (signature ctx
                                        (if name == "Pair" || name == "Triple" then
                                            0

                                         else
                                            2
                                        )
                                    )
                                    (List.take (List.length family.params) args)
                                    |> Result.andThen (applyType ctx precedence name)

                        Nothing ->
                            Err ("No Elm representation for " ++ Names.display name ++ ".")

                _ ->
                    Err "This type has no ordinary Elm representation."


parenthesize : Bool -> String -> String
parenthesize needed text =
    if needed then
        parens text

    else
        text


applyType : Context -> Int -> String -> List String -> Result String String
applyType ctx precedence name args =
    case name of
        "Unit" ->
            Ok "()"

        "Pair" ->
            Ok (tuple args)

        "Triple" ->
            Ok (tuple args)

        _ ->
            spelling ctx.types name
                |> Result.map
                    (\elmName ->
                        if List.isEmpty args then
                            elmName

                        else
                            parenthesize (precedence > 1) (String.join " " (elmName :: args))
                    )


spelling : Dict String String -> String -> Result String String
spelling names key =
    Dict.get key names
        |> Result.fromMaybe ("No runtime name in scope for " ++ Names.display key ++ ".")


tuple : List String -> String
tuple terms =
    "( " ++ String.join ", " terms ++ " )"


traverse : (a -> Result String b) -> List a -> Result String (List b)
traverse f =
    List.foldr (\a acc -> Result.map2 (::) (f a) acc) (Ok [])


literal : String -> Expr
literal s =
    Expr Atom s Set.empty


call : Expr -> Expr -> Expr
call fn arg =
    Expr Application
        (parenthesize (fn.form == Block) fn.text ++ " " ++ parenthesize (arg.form /= Atom) arg.text)
        (Set.union fn.uses arg.uses)


variable : String -> Expr
variable n =
    Expr Atom n (Set.singleton n)


argument : Expr -> String -> String
argument body n =
    if Set.member n body.uses then
        n

    else
        "_"


expression : Context -> Term -> Result String Expr
expression ctx term =
    case Machine.literal term of
        Just n ->
            Ok (literal (parenthesize (n < 0) (String.fromInt n)))

        Nothing ->
            case Characters.render term of
                Just raw ->
                    Ok (literal raw)

                Nothing ->
                    case term of
                        App (Global "notBool") inner ->
                            comparison ctx term "/=" inner

                        _ ->
                            comparison ctx term "==" term


comparison : Context -> Term -> String -> Term -> Result String Expr
comparison ctx term op test =
    case Equality.operands ctx.env test of
        Just ( left, right ) ->
            Result.map2
                (\x y ->
                    Expr Block
                        (parenthesize (x.form == Block) x.text ++ " " ++ op ++ " " ++ parenthesize (y.form == Block) y.text)
                        (Set.union x.uses y.uses)
                )
                (expression ctx left)
                (expression ctx right)

        Nothing ->
            if Equality.isMember ctx.env term then
                spelling ctx.values Equality.memberName |> Result.map literal

            else
                expressionHelp ctx term


expressionHelp : Context -> Term -> Result String Expr
expressionHelp ctx term =
    case term of
        Var i ->
            case Term.listGet i ctx.bindings of
                Just (Value n) ->
                    Ok (variable n)

                _ ->
                    Err "A runtime expression refers to an erased variable."

        Global key ->
            global ctx key

        App fn arg ->
            Elab.inferCoreInElabCtx ctx.env ctx.elab fn
                |> Result.andThen
                    (\ty ->
                        case ty of
                            Pi QZero _ _ _ ->
                                expression ctx fn

                            Pi _ _ domain _ ->
                                Result.map2 call
                                    (expression ctx fn)
                                    (Fibre.argument ctx.env ctx.elab.locals fn domain arg |> Result.andThen (expression ctx))

                            _ ->
                                Err "Missing function type for runtime application."
                    )

        Lam QZero name ty body ->
            expression (bind Erased QZero name ty ctx) body

        Lam q name ty body ->
            let
                n =
                    prefer ctx name (fresh "v" ctx)
            in
            expression (bind (Value n) q name ty ctx) body
                |> Result.map
                    (\b ->
                        Expr Block
                            ("\\" ++ argument b n ++ " ->\n" ++ indent b.text)
                            (Set.remove n b.uses)
                    )

        Let name ty value body ->
            let
                n =
                    prefer ctx name (fresh "v" ctx)
            in
            expression (bind (Value n) QMany name ty ctx) body
                |> Result.andThen
                    (\b ->
                        if Set.member n b.uses then
                            expression ctx value |> Result.map (\v -> share n v b)

                        else
                            Ok b
                    )

        Rec r ->
            case ( r.indName, r.minors ) of
                ( "Bool", [ no, yes ] ) ->
                    Result.map3
                        (\c t f ->
                            Expr Block
                                ("if " ++ c.text ++ " then\n" ++ indent t.text ++ "\n\nelse\n" ++ indent f.text)
                                (Set.union c.uses (Set.union t.uses f.uses))
                        )
                        (expression ctx r.major)
                        (expression ctx yes)
                        (expression ctx no)

                _ ->
                    recursion ctx Nothing r

        _ ->
            Err "This expression has no ordinary Elm representation."


global : Context -> String -> Result String Expr
global ctx key =
    case key of
        "TT" ->
            Ok (literal "()")

        "Nil" ->
            Ok (literal "[]")

        "Cons" ->
            Ok (literal "(::)")

        "MkPair" ->
            Ok (literal "Tuple.pair")

        "MkTriple" ->
            let
                a =
                    fresh "first" ctx

                b =
                    fresh "second" ctx

                c =
                    fresh "third" ctx
            in
            Ok (literal ("(\\" ++ String.join " " [ a, b, c ] ++ " -> " ++ tuple [ a, b, c ] ++ ")"))

        "andBool" ->
            Ok (literal "(&&)")

        "orBool" ->
            Ok (literal "(||)")

        _ ->
            case Machine.spelling key of
                Just op ->
                    Ok (literal op)

                Nothing ->
                    if key == Characters.value "equal" || key == Characters.value "equalLetters" then
                        Ok (literal "(==)")

                    else if key == Characters.value "splitOn" then
                        Result.map2
                            (\split fromChar -> literal ("(\\c -> " ++ split ++ " (" ++ fromChar ++ " c))"))
                            (spelling ctx.values Characters.split)
                            (spelling ctx.values (Characters.value "fromChar"))

                    else
                        spelling ctx.values key |> Result.map literal


share : String -> Expr -> Expr -> Expr
share name value body =
    Expr Block
        ("let\n" ++ indent (name ++ " =\n" ++ indent value.text) ++ "\nin\n" ++ body.text)
        (Set.union value.uses (Set.remove name body.uses))


recursion : Context -> Maybe (String -> Expr) -> Term.RecApp -> Result String Expr
recursion ctx direct r =
    let
        loop =
            fresh "walk" ctx

        subject =
            fresh "subject" ctx

        nested =
            { ctx | taken = Set.insert loop (Set.insert subject ctx.taken) }

        recurse =
            Maybe.withDefault (\x -> call (variable loop) (variable x)) direct

        assemble arms major =
            let
                cases target =
                    "case " ++ target ++ " of\n" ++ indent (String.join "\n\n" (List.map .text arms))

                uses =
                    List.foldl (.uses >> Set.union) Set.empty arms
            in
            if Set.member loop uses then
                Expr Block
                    ("let\n"
                        ++ indent (loop ++ " " ++ subject ++ " =\n" ++ indent (cases subject))
                        ++ "\nin\n"
                        ++ (call (variable loop) major).text
                    )
                    (Set.union major.uses (Set.remove loop uses))

            else
                Expr Block (cases (parenthesize (major.form == Block) major.text)) (Set.union major.uses uses)
    in
    case K.lookupInd r.indName ctx.env of
        Nothing ->
            Err "Unknown recursor."

        Just family ->
            if Fibre.restricted r then
                Err "An indexed case needs its constructor fields at the function boundary."

            else if family.resultLevel == LProp || List.isEmpty family.ctors || List.length r.minors /= List.length family.ctors then
                Err "This elimination needs a logical witness."

            else
                Result.map2 assemble
                    (List.map2 (branch nested recurse family) family.ctors r.minors |> traverse identity)
                    (expression ctx r.major)


branch : Context -> (String -> Expr) -> K.IndDecl -> K.CtorDecl -> Term -> Result String Expr
branch ctx recurse family ctor minor =
    let
        fields scope args term names recs =
            case args of
                [] ->
                    hypotheses scope (List.reverse recs) term
                        |> Result.andThen (arm ctx ctor.name (List.reverse names))

                ( q, _, ty ) :: rest ->
                    case term of
                        Lam _ label domain body ->
                            let
                                n =
                                    prefer scope label (fresh "field" scope)

                                binding =
                                    if q == QZero then
                                        Erased

                                    else
                                        Value n

                                nextNames =
                                    if q == QZero then
                                        names

                                    else
                                        n :: names

                                nextRecs =
                                    case K.isDirectRecArgWithParams family ty of
                                        Just _ ->
                                            binding :: recs

                                        Nothing ->
                                            recs
                            in
                            fields (bind binding q label domain scope) rest body nextNames nextRecs

                        _ ->
                            Err "Expected a constructor field in the recursor branch."

        hypotheses scope recs term =
            case recs of
                [] ->
                    expression scope term

                field :: rest ->
                    case ( field, term ) of
                        ( Erased, Lam QZero n ty body ) ->
                            hypotheses (bind Erased QZero n ty scope) rest body

                        ( Value x, Lam q n ty body ) ->
                            let
                                result =
                                    fresh "result" scope

                                use b =
                                    if Set.member result b.uses then
                                        share result (recurse x) b

                                    else
                                        b
                            in
                            hypotheses (bind (Value result) q n ty scope) rest body |> Result.map use

                        _ ->
                            Err "Expected a recursive result in the recursor branch."
    in
    fields ctx ctor.args minor [] []


arm : Context -> String -> List String -> Expr -> Result String Expr
arm ctx name fields body =
    let
        args =
            List.map (argument body) fields

        pattern =
            case name of
                "TT" ->
                    Ok "()"

                "Nil" ->
                    Ok "[]"

                "Cons" ->
                    Ok (String.join " :: " args)

                "MkPair" ->
                    Ok (tuple args)

                "MkTriple" ->
                    Ok (tuple args)

                _ ->
                    spelling ctx.values name |> Result.map (\c -> String.join " " (c :: args))
    in
    pattern
        |> Result.map (\pat -> Expr Block (pat ++ " ->\n" ++ indent body.text) (List.foldl Set.remove body.uses fields))

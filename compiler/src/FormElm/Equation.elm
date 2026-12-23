module FormElm.Equation exposing (parse)

{-| Reuse the compiler's layout and pattern grammar. Translate only
expressions that have a checking rule in the dependent elaborator.
-}

import Compiler.Core.Annotation as A
import Compiler.IR.Source as Src
import Compiler.Lexer.Primitives as P
import Compiler.Parse.Error as E
import Compiler.Parse.Expression as Expression
import FormElm.Kernel.Term as Term
import FormElm.LevelSyntax as LevelSyntax
import FormElm.Levels as Levels
import FormElm.Literal as Literal
import FormElm.Surface as S exposing (STerm(..))


type alias Error =
    { line : Int, message : String }


parse : Int -> String -> Result Error STerm
parse line text =
    let
        fresh name =
            if String.contains name text then
                fresh (name ++ "_")

            else
                name

        prefix =
            fresh "formelmHole_"

        source =
            String.trim text |> Literal.holes prefix
    in
    P.fromByteString Expression.expression E.Start source
        |> Result.mapError (\_ -> { line = line, message = "I expected an Elm expression. Align the branches under the first pattern and indent their bodies." })
        |> Result.andThen (Tuple.first >> Src.c1Value >> expression line prefix)


traverse : (a -> Result Error b) -> List a -> Result Error (List b)
traverse f =
    List.foldr (\item -> Result.map2 (::) (f item)) (Ok [])


expression : Int -> String -> Src.Expr -> Result Error STerm
expression start prefix (A.At (A.Region (A.Position row _) _) node) =
    let
        line =
            start + row - 1

        go =
            expression start prefix

        invalid msg =
            Err { line = line, message = msg }

        arm ( pat, body ) =
            Result.map2 (\( ctor, names ) term -> S.Branch ctor names term)
                (pattern start (Src.c2Value pat))
                (go (Src.c1Value body))

        conditional branch rest =
            let
                ( test, yes ) =
                    Src.c1Value branch
            in
            Result.map3
                (\b t f -> SCase b [ S.Branch "True" [] t, S.Branch "False" [] f ])
                (go (Src.c2Value test))
                (go (Src.c2Value yes))
                rest

        binding entry rest =
            case Src.c2Value entry of
                A.At _ (Src.Define (A.At _ name) [] body Nothing) ->
                    Result.map2 (SBind name) (go (Src.c1Value body)) rest

                _ ->
                    invalid "A local value in a dependent equation needs a name and a body."

        field item =
            let
                ( name, value ) =
                    Src.c2EolValue item

                (A.At _ n) =
                    Src.c1Value name
            in
            Result.map (Tuple.pair n) (go (Src.c1Value value))

        operator ( _, op ) =
            case Src.c2Value op of
                A.At _ name ->
                    name

        combine op left right =
            case op of
                "|>" ->
                    Ok (SApp right left)

                "<|" ->
                    Ok (SApp left right)

                "::" ->
                    Ok (SCons left right)

                "==" ->
                    Ok (SEq left right)

                "/=" ->
                    Ok (SNotEqual left right)

                "&&" ->
                    Ok (SApp (SApp (SVar "andBool") left) right)

                "||" ->
                    Ok (SApp (SApp (SVar "orBool") left) right)

                _ ->
                    if List.member op [ "++", "+", "-", "*", "<", "<=", ">", ">=" ] then
                        Ok (SInfix op left right)

                    else
                        invalid ("I cannot use '" ++ op ++ "' as a computation here.")

        chain first more last =
            let
                -- Each level uses Elm's associativity and precedence.
                level op =
                    if op == "|>" || op == "<|" then
                        0

                    else if op == "||" then
                        2

                    else if op == "&&" then
                        3

                    else if op == "::" || op == "++" then
                        5

                    else if op == "*" then
                        7

                    else if op == "+" || op == "-" then
                        6

                    else
                        4

                reduce left stack remaining =
                    case ( stack, remaining ) of
                        ( [], [] ) ->
                            Ok left

                        ( ( lhs, op ) :: tail, [] ) ->
                            combine op lhs left |> Result.andThen (\e -> reduce e tail [])

                        ( _, ( next, right ) :: rest ) ->
                            let
                                takeRight () =
                                    go right |> Result.andThen (\r -> reduce r (( left, next ) :: stack) rest)
                            in
                            case stack of
                                ( lhs, op ) :: tail ->
                                    if level op == level next && (level op == 4 || (level op == 0 && next /= op)) then
                                        invalid "Use parentheses to show how these operators group."

                                    else if level op > level next || (level op == level next && List.member op [ "|>", "+", "-", "*" ]) then
                                        combine op lhs left |> Result.andThen (\e -> reduce e tail remaining)

                                    else
                                        takeRight ()

                                [] ->
                                    takeRight ()

                pairs =
                    List.map2 Tuple.pair (List.map operator (first :: more)) (List.map Tuple.first more ++ [ last ])
            in
            go (Tuple.first first) |> Result.andThen (\lhs -> reduce lhs [] pairs)
    in
    case node of
        Src.Var _ "Prop" ->
            Ok (SSort Term.LProp)

        Src.Var _ "Type" ->
            Ok (SSort (Term.LType 0))

        Src.Var _ name ->
            if String.startsWith prefix name then
                Ok (SHole (String.dropLeft (String.length prefix) name))

            else
                Ok (SVar name)

        Src.VarQual _ home name ->
            Ok (SVar (home ++ "." ++ name))

        Src.Chr value ->
            Ok (SLiteral (Literal.Character value))

        Src.Str value _ ->
            Ok (SLiteral (Literal.Text value))

        Src.Int n digits ->
            if n >= 0 && String.fromInt n == digits then
                Ok (SInt n)

            else
                invalid "Expected an exact integer in decimal."

        Src.Negate inner ->
            go inner |> Result.map SNegate

        Src.Unit ->
            Ok (SVar "TT")

        Src.Parens inner ->
            go (Src.c2Value inner)

        Src.List items _ ->
            traverse (Src.c2EolValue >> go) items |> Result.map SList

        Src.Tuple a b [] ->
            Result.map2 SPair (go (Src.c2Value a)) (go (Src.c2Value b))

        Src.Tuple a b [ c ] ->
            Result.map3 STriple (go (Src.c2Value a)) (go (Src.c2Value b)) (go (Src.c2Value c))

        Src.Call (A.At _ (Src.Var _ "Type")) first [] ->
            case Src.c1Value first of
                A.At _ (Src.Int n digits) ->
                    if n >= 0 && n < Levels.limit && String.fromInt n == digits then
                        Ok (SSort (Term.LType n))

                    else
                        invalid "Expected a universe level in decimal."

                _ ->
                    go (Src.c1Value first)
                        |> Result.andThen
                            (\term ->
                                case LevelSyntax.expression term of
                                    Just expr ->
                                        Ok (SLevel expr)

                                    Nothing ->
                                        invalid "Expected a universe level such as Type u, Type (u + 1) or Type (max u v)."
                            )

        Src.Call fn first rest ->
            Result.map2 (List.foldl (\arg f -> SApp f arg))
                (go fn)
                (traverse (Src.c1Value >> go) (first :: rest))

        Src.Binops first more last ->
            chain first more last

        Src.Lambda args body ->
            Result.map2 SFunction
                (traverse (Src.c1Value >> binder start) (Src.c1Value args))
                (go (Src.c1Value body))

        Src.Case value arms ->
            Result.map2 SCase (go (Src.c2Value value)) (traverse arm arms)

        Src.If first rest otherwise ->
            List.foldr conditional (go (Src.c1Value otherwise)) (first :: rest)

        Src.Let defs _ body ->
            List.foldr binding (go body) defs

        Src.Access record (A.At _ name) ->
            Result.map (\r -> SFieldAccess r name) (go record)

        Src.Record fields ->
            traverse field (Src.c1Value fields) |> Result.map SRecord

        Src.Update record fields ->
            let
                ( first, rest ) =
                    Src.c1Value fields
            in
            Result.map2 SRecordUpdate (go (Src.c2Value record)) (traverse field (first :: rest))

        _ ->
            invalid "This Elm expression has no dependent checking rule yet."


binder : Int -> Src.Pattern -> Result Error String
binder start (A.At (A.Region (A.Position row _) _) pat) =
    case pat of
        Src.PAnything _ ->
            Ok "_"

        Src.PVar n ->
            Ok n

        Src.PParens inner ->
            binder start (Src.c2Value inner)

        _ ->
            Err { line = start + row - 1, message = "Name the field here and use a nested case to match it." }


pattern : Int -> Src.Pattern -> Result Error ( String, List String )
pattern start (A.At (A.Region (A.Position row _) _) pat) =
    let
        ctor n args =
            traverse (binder start) args |> Result.map (Tuple.pair n)
    in
    case pat of
        Src.PAnything _ ->
            Ok ( "_", [] )

        Src.PUnit _ ->
            Ok ( "TT", [] )

        Src.PCtor _ name args ->
            ctor name (List.map Src.c1Value args)

        Src.PCtorQual _ home name args ->
            ctor (home ++ "." ++ name) (List.map Src.c1Value args)

        Src.PList ( _, [] ) ->
            Ok ( "Nil", [] )

        Src.PCons ( _, x ) xs ->
            ctor "Cons" [ x, Src.c2EolValue xs ]

        Src.PTuple a b [] ->
            ctor "MkPair" [ Src.c2Value a, Src.c2Value b ]

        Src.PTuple a b [ c ] ->
            ctor "MkTriple" [ Src.c2Value a, Src.c2Value b, Src.c2Value c ]

        Src.PParens inner ->
            pattern start (Src.c2Value inner)

        _ ->
            Err { line = start + row - 1, message = "Match a constructor, [] or x :: xs. Use _ for the last catch-all." }

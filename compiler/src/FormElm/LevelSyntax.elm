module FormElm.LevelSyntax exposing (elaborate, expression, names)

{-| Level names have their own scope, inferred from a single signature.
A reference in a body or a tactic must resolve in the same scope.
-}

import FormElm.CoreRules exposing (Nat(..))
import FormElm.Kernel.Term exposing (Level)
import FormElm.Sort as Sorts
import FormElm.Surface exposing (STerm(..))
import FormElm.Universe as Universe exposing (Expr(..))


variable : String -> Bool
variable name =
    case String.uncons name of
        Just ( c, _ ) ->
            Char.isLower c && not (String.contains "." name)

        Nothing ->
            False


expression : STerm -> Maybe (Expr String)
expression term =
    case term of
        SVar name ->
            if variable name then
                Just (Parameter name)

            else
                Nothing

        SInt n ->
            Sorts.digits n |> Maybe.map Constant

        SApp (SApp (SVar "max") a) b ->
            Maybe.map2 Maximum (expression a) (expression b)

        SInfix "+" a (SInt 1) ->
            Maybe.map Successor (expression a)

        _ ->
            Nothing


names : STerm -> List String
names signature =
    let
        add expr acc =
            case expr of
                Constant _ ->
                    acc

                Parameter v ->
                    if List.member v acc then
                        acc

                    else
                        v :: acc

                Successor e ->
                    add e acc

                Maximum a b ->
                    acc |> add a |> add b

        visit term acc =
            let
                both a b =
                    acc |> visit a |> visit b

                fields entries =
                    List.foldl (Tuple.second >> visit) acc entries
            in
            case term of
                SLevel e ->
                    add e acc

                SNegate a ->
                    visit a acc

                SInfix _ a b ->
                    both a b

                SPi _ _ a b ->
                    both a b

                SLam _ _ a b ->
                    both a b

                SFunction _ a ->
                    visit a acc

                SApp a b ->
                    both a b

                SLet _ a b c ->
                    both a b |> visit c

                SBind _ a b ->
                    both a b

                SCase a arms ->
                    List.foldl (.body >> visit) (visit a acc) arms

                SList items ->
                    List.foldl visit acc items

                SCons a b ->
                    both a b

                SPair a b ->
                    both a b

                STriple a b c ->
                    both a b |> visit c

                SEq a b ->
                    both a b

                SNotEqual a b ->
                    both a b

                SAnd a b ->
                    both a b

                SOr a b ->
                    both a b

                SRecord entries ->
                    fields entries

                SFieldAccess a _ ->
                    visit a acc

                SRecordUpdate _ entries ->
                    fields entries

                _ ->
                    acc
    in
    visit signature [] |> List.reverse


elaborate : List String -> Expr String -> Result String Level
elaborate scope expr =
    let
        index v i remaining =
            case remaining of
                [] ->
                    Err ("Unknown universe '" ++ v ++ "'. Bind it in the signature with Type " ++ v ++ ".")

                next :: rest ->
                    if v == next then
                        Ok (Parameter i)

                    else
                        index v (Succ i) rest

        resolve e =
            case e of
                Constant n ->
                    Ok (Constant n)

                Parameter v ->
                    index v Zero scope

                Successor inner ->
                    Result.map Successor (resolve inner)

                Maximum a b ->
                    Result.map2 Maximum (resolve a) (resolve b)
    in
    resolve expr |> Result.map (Universe.normalize >> Sorts.fromNormal)

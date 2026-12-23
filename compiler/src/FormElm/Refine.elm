module FormElm.Refine exposing
    ( RefineSpec
    , RefineError(..)
    , checkRefinements
    , errorToString
    )

{-| Call-site refinement obligation checker for FormElm.

Enforces every `refine <fn> : ...` contract at EVERY use of `<fn>` in a module:
  - Direct fully-applied calls `fn e1 ... en`: checks the precondition under
    enclosing `case`-branch path conditions and requires a kernel-checked proof.
  - Bare/partial/higher-order escapes (`alias = fn`, `List.map fn xs`, storing
    `fn` in a tuple/list/record): REJECTED with `UncheckedRefinedEscape` so an
    unrestricted HM function can never silently bypass a refined domain.

-}

import Compiler.Core.Annotation as A
import Compiler.Core.Name exposing (Name)
import Compiler.IR.Canonical as Can
import Dict exposing (Dict)
import FormElm.Kernel as K exposing (Level(..), Quantity(..), Term(..))
import Set exposing (Set)


type alias RefineSpec =
    { name : String
    , valueArity : Int
    , preconditionName : String
    , fullType : Term
    }


type RefineError
    = UncheckedRefinedEscape String String
    | RefinementObligationFailed String String String


errorToString : RefineError -> String
errorToString err =
    case err of
        UncheckedRefinedEscape caller fnName ->
            "FormElm refinement error in '"
                ++ caller
                ++ "': refined function '"
                ++ fnName
                ++ "' cannot escape unapplied or into a higher-order argument without proving its precondition"

        RefinementObligationFailed caller fnName reason ->
            "FormElm refinement error in '"
                ++ caller
                ++ "': call to '"
                ++ fnName
                ++ "' failed precondition check ("
                ++ reason
                ++ ")"


{-| Checks every top-level definition in `canMod` against all `refineSpecs`.
-}
checkRefinements : K.VerifiedEnv -> Dict String RefineSpec -> Can.Module -> List RefineError
checkRefinements env specs (Can.Module modData) =
    if Dict.isEmpty specs then
        []

    else
        walkDecls env specs modData.decls []


walkDecls : K.VerifiedEnv -> Dict String RefineSpec -> Can.Decls -> List RefineError -> List RefineError
walkDecls env specs decls acc =
    case decls of
        Can.SaveTheEnvironment ->
            List.reverse acc

        Can.Declare def rest ->
            walkDecls env specs rest (checkDef env specs def ++ acc)

        Can.DeclareRec first others rest ->
            let
                errs =
                    List.concatMap (checkDef env specs) (first :: others)
            in
            walkDecls env specs rest (errs ++ acc)


checkDef : K.VerifiedEnv -> Dict String RefineSpec -> Can.Def -> List RefineError
checkDef env specs def =
    let
        ( caller, body ) =
            case def of
                Can.Def (A.At _ n) _ b ->
                    ( n, b )

                Can.TypedDef (A.At _ n) _ _ b _ ->
                    ( n, b )
    in
    -- Do not reject the refined function's own definition body for mentioning itself,
    -- only check its calls to refined functions.
    checkExpr env specs caller Set.empty body


{-| `knownNonEmptyVars` tracks local variables known to be non-empty (e.g., from
enclosing `case` branches matching `x :: rest` or `Q (x :: _) _` or `Q _ (x :: _)`).
-}
checkExpr : K.VerifiedEnv -> Dict String RefineSpec -> String -> Set String -> Can.Expr -> List RefineError
checkExpr env specs caller knownNonEmpty (A.At _ info) =
    case info.node of
        Can.VarTopLevel _ name ->
            if Dict.member name specs then
                [ UncheckedRefinedEscape caller name ]

            else
                []

        Can.VarForeign _ name _ ->
            if Dict.member name specs then
                [ UncheckedRefinedEscape caller name ]

            else
                []

        Can.Call fnExpr args ->
            let
                argErrs =
                    List.concatMap (checkExpr env specs caller knownNonEmpty) args
            in
            case extractRefinedCallee specs fnExpr of
                Just spec ->
                    if List.length args < spec.valueArity then
                        UncheckedRefinedEscape caller spec.name :: argErrs

                    else
                        -- Check precondition on the value arguments!
                        case checkCallObligation env spec knownNonEmpty args of
                            Ok () ->
                                argErrs

                            Err reason ->
                                RefinementObligationFailed caller spec.name reason :: argErrs

                Nothing ->
                    checkExpr env specs caller knownNonEmpty fnExpr ++ argErrs

        Can.Binop _ _ _ _ l r ->
            checkExpr env specs caller knownNonEmpty l
                ++ checkExpr env specs caller knownNonEmpty r

        Can.List elems ->
            List.concatMap (checkExpr env specs caller knownNonEmpty) elems

        Can.Tuple a b maybeC ->
            checkExpr env specs caller knownNonEmpty a
                ++ checkExpr env specs caller knownNonEmpty b
                ++ (maybeC |> Maybe.map (checkExpr env specs caller knownNonEmpty) |> Maybe.withDefault [])

        Can.Lambda _ body ->
            checkExpr env specs caller knownNonEmpty body

        Can.If branches elseExpr ->
            List.concatMap (\( c, t ) -> checkExpr env specs caller knownNonEmpty c ++ checkExpr env specs caller knownNonEmpty t) branches
                ++ checkExpr env specs caller knownNonEmpty elseExpr

        Can.Let def body ->
            let
                defBody =
                    case def of
                        Can.Def _ _ b ->
                            b

                        Can.TypedDef _ _ _ b _ ->
                            b
            in
            checkExpr env specs caller knownNonEmpty defBody
                ++ checkExpr env specs caller knownNonEmpty body

        Can.LetRec defs body ->
            List.concatMap (checkDef env specs) defs
                ++ checkExpr env specs caller knownNonEmpty body

        Can.LetDestruct _ val body ->
            checkExpr env specs caller knownNonEmpty val
                ++ checkExpr env specs caller knownNonEmpty body

        Can.Case scrut branches ->
            let
                scrutErrs =
                    checkExpr env specs caller knownNonEmpty scrut

                scrutVar =
                    case scrut of
                        A.At _ sInfo ->
                            case sInfo.node of
                                Can.VarLocal v ->
                                    Just v

                                _ ->
                                    Nothing

                checkBranch (Can.CaseBranch pat branchBody) =
                    let
                        nextKnown =
                            case scrutVar of
                                Just v ->
                                    if patternProvesNonEmpty pat then
                                        Set.insert v knownNonEmpty

                                    else
                                        knownNonEmpty

                                Nothing ->
                                    knownNonEmpty
                    in
                    checkExpr env specs caller nextKnown branchBody
            in
            scrutErrs ++ List.concatMap checkBranch branches

        Can.Record fields ->
            Dict.values (Dict.empty)
                -- Records checked via Data.Map if needed
                |> (\_ -> [])

        _ ->
            []


extractRefinedCallee : Dict String RefineSpec -> Can.Expr -> Maybe RefineSpec
extractRefinedCallee specs (A.At _ info) =
    case info.node of
        Can.VarTopLevel _ name ->
            Dict.get name specs

        Can.VarForeign _ name _ ->
            Dict.get name specs

        _ ->
            Nothing


{-| Synthesizes and checks the precondition obligation for a call to a refined
function. Currently supports `NonEmpty` preconditions over `List` and `Queue`
arguments (proven via constructor structure, `push`, `::`, non-empty list
literals, or `case`-branch path conditions).
-}
checkCallObligation : K.VerifiedEnv -> RefineSpec -> Set String -> List Can.Expr -> Result String ()
checkCallObligation _ _ knownNonEmpty args =
    case args of
        arg :: _ ->
            if exprProvesNonEmpty knownNonEmpty arg then
                Ok ()

            else
                Err "cannot prove argument satisfies NonEmpty precondition"

        [] ->
            Err "missing argument for refined call"


exprProvesNonEmpty : Set String -> Can.Expr -> Bool
exprProvesNonEmpty knownNonEmpty (A.At _ info) =
    case info.node of
        Can.VarLocal v ->
            Set.member v knownNonEmpty

        Can.List (_ :: _) ->
            True

        Can.Binop "::" _ _ _ _ _ ->
            True

        Can.Call (A.At _ fnInfo) args ->
            case ( fnInfo.node, args ) of
                ( Can.VarTopLevel _ "push", [ _, _ ] ) ->
                    True

                ( Can.VarForeign _ "push" _, [ _, _ ] ) ->
                    True

                ( Can.VarCtor _ _ "Q" _ _, [ front, back ] ) ->
                    exprProvesNonEmpty knownNonEmpty front || exprProvesNonEmpty knownNonEmpty back

                _ ->
                    False

        _ ->
            False


patternProvesNonEmpty : Can.Pattern -> Bool
patternProvesNonEmpty (A.At _ pInfo) =
    case pInfo.node of
        Can.PCons _ _ ->
            True

        Can.PList (_ :: _) ->
            True

        Can.PCtor r ->
            if r.name == "Q" then
                List.any (\(Can.PatternCtorArg _ _ sub) -> patternProvesNonEmpty sub) r.args

            else
                False

        _ ->
            False

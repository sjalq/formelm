module FormElm.Names exposing
    ( Interface
    , Scope
    , display
    , empty
    , fromDependency
    , fromSource
    , importedFamilies
    , local
    , matchesBuiltinNat
    , resolve
    , sameAlias
    , proofNames
    , scope
    , valueSpelling
    , typeKey
    , typeName
    , valueKey
    , valueName
    )

{-| Elm has separate type and value namespaces. Give a declaration a stable
kernel identity before lifting its body. Only surface syntax uses a scope.
A proof's import aliases must never change the identity in the certificate.
-}

import Compiler.Core.Annotation as A
import Compiler.Elm.ModuleName as Module exposing (Canonical(..))
import Compiler.IR.Canonical as Can
import Compiler.IR.Canonical.Interface as I
import Compiler.IR.Source as Src
import Dict exposing (Dict)
import FormElm.Characters as Characters
import FormElm.Interfaces as Interfaces
import FormElm.Kernel as K
import FormElm.Kernel.Term as Term
import FormElm.Sort as Sorts
import FormElm.Machine as Machine
import FormElm.Surface as S
import Set exposing (Set)


typeKey : Canonical -> String -> String
typeKey home name =
    Module.toComparableCanonical home ++ ":type:" ++ name


valueKey : Canonical -> String -> String
valueKey home name =
    Module.toComparableCanonical home ++ ":value:" ++ name


{-| A record alias and its constructor have separate keys. A pattern
must refer to the value in the same package and module as the type.
-}
sameAlias : String -> String -> Bool
sameAlias tipe ctor =
    case String.split ":" tipe of
        [ package, home, "type", name ] ->
            ctor == String.join ":" [ package, home, "value", name ]

        _ ->
            False


local : String -> String
local name =
    case String.split ":" (Sorts.base name) of
        [ _, _, _, short ] ->
            short

        _ ->
            Sorts.base name


display : String -> String
display name =
    case String.split ":" (Sorts.base name) of
        [ "formelm/standard", "FormElm.Integer", "type", "Whole" ] ->
            "Int"

        [ "formelm/standard", "FormElm.Integer", _, short ] ->
            "Int." ++ short

        [ "formelm/standard", "FormElm.Text", "type", "Letter" ] ->
            "Char"

        [ "formelm/standard", "FormElm.Text", "type", "Text" ] ->
            "String"

        [ _, modName, _, short ] ->
            modName ++ "." ++ short

        _ ->
            Sorts.base name


{-| Only an exact, local Peano declaration can implement the primitive.
The bridge records this association as a checked transparent type alias.
-}
matchesBuiltinNat : Canonical -> Can.Union -> Bool
matchesBuiltinNat home (Can.Union u) =
    case ( u.vars, u.alts ) of
        ( [], [ Can.Ctor zero, Can.Ctor succ ] ) ->
            zero.name
                == "Zero"
                && List.isEmpty zero.args
                && succ.name
                == "Succ"
                && succ.args
                == [ Can.TType home "Nat" [] ]

        _ ->
            False


isPeano : K.VerifiedEnv -> Canonical -> Bool
isPeano env home =
    case K.lookupDef (typeKey home "Nat") env of
        Just def ->
            def.body == Term.Global "Nat" && def.transparent

        Nothing ->
            False


typeName : K.VerifiedEnv -> Canonical -> String -> String
typeName env home name =
    primitiveType (name == "Nat" && isPeano env home) home name


primitiveType : Bool -> Canonical -> String -> String
primitiveType peano home name =
    if home == Module.basics && name == "Int" then
        Machine.tipe

    else if home == Module.char && name == "Char" then
        Characters.character

    else if home == Module.string && name == "String" then
        Characters.string

    else if home == Module.basics && name == "Never" then
        "Empty"

    else if
        (peano && name == "Nat")
            || List.member ( home, name )
                [ ( Module.basics, "Bool" )
                , ( Module.list, "List" )
                , ( Module.maybe, "Maybe" )
                , ( Module.result, "Result" )
                , ( Module.platform, "Program" )
                , ( Module.cmd, "Cmd" )
                , ( Module.sub, "Sub" )
                ]
    then
        name

    else
        typeKey home name


valueName : K.VerifiedEnv -> Canonical -> String -> String
valueName env home name =
    primitiveValue ((name == "Zero" || name == "Succ") && isPeano env home) home name


primitiveValue : Bool -> Canonical -> String -> String
primitiveValue peano home name =
    if
        (peano && (name == "Zero" || name == "Succ"))
            || (home == Module.basics && (name == "True" || name == "False"))
            || (home == Module.maybe && (name == "Just" || name == "Nothing"))
            || (home == Module.result && (name == "Ok" || name == "Err"))
    then
        name

    else if home == Module.basics then
        case name of
            "not" ->
                "notBool"

            "and" ->
                "andBool"

            "or" ->
                "orBool"

            "max" ->
                Machine.value "maximum"

            "min" ->
                Machine.value "minimum"

            "negate" ->
                Machine.value "negate"

            "identity" ->
                "Basics.identity"

            "always" ->
                "Basics.always"

            _ ->
                valueKey home name

    else if home == Module.tuple then
        case name of
            "first" ->
                "tupleFirst"

            "second" ->
                "tupleSecond"

            "pair" ->
                "tuplePair"

            _ ->
                valueKey home name

    else
        Interfaces.modelValue home name |> Maybe.withDefault (valueKey home name)


type Role
    = Type
    | Value
    | Constructor String
    | RecordConstructor


type alias Entry =
    { name : String, key : String, role : Role }


type alias Interface =
    { home : Canonical
    , all : List Entry
    , public : List Entry
    , proofOnly : Set String
    }


proofNames : S.Module -> List String
proofNames surface =
    List.filterMap
        (\decl ->
            case decl of
                S.TheoremDecl d ->
                    Just d.name

                S.DepDefDecl d ->
                    Just d.name

                _ ->
                    Nothing
        )
        surface.decls


fromSource : Can.Module -> List String -> S.Module -> Src.Exposing -> Interface
fromSource (Can.Module data) values surface exports =
    let
        proofs =
            proofNames surface

        all =
            entries data.name (proofs ++ values) data.unions data.aliases

        public =
            List.filter (exposes exports) all
    in
    { home = data.name
    , all = all
    , public = public
    , proofOnly = Set.intersect (Set.fromList proofs) (Set.fromList (List.map .name public))
    }


fromDependency : String -> I.Interface -> Interface
fromDependency name (I.Interface data) =
    let
        home =
            Canonical data.home name

        exposed get =
            Dict.toList >> List.filterMap (\( n, t ) -> Maybe.map (Tuple.pair n) (get t)) >> Dict.fromList

        public =
            entries home (Dict.keys data.values) (exposed I.toPublicUnion data.unions) (exposed I.toPublicAlias data.aliases)
    in
    { home = home, all = public, public = public, proofOnly = Set.empty }


entries : Canonical -> List String -> Dict String Can.Union -> Dict String Can.Alias -> List Entry
entries home values unions aliases =
    let
        peano =
            Dict.get "Nat" unions |> Maybe.map (matchesBuiltinNat home) |> Maybe.withDefault False

        tipe n =
            Entry n (primitiveType peano home n) Type

        value role n =
            Entry n (primitiveValue peano home n) role

        union ( n, Can.Union data ) =
            tipe n :: List.map (\(Can.Ctor c) -> value (Constructor n) c.name) data.alts

        alias ( n, Can.Alias _ body ) =
            case body of
                Can.TRecord _ Nothing ->
                    [ tipe n, value RecordConstructor n ]

                _ ->
                    [ tipe n ]
    in
    List.map (value Value) values
        ++ List.concatMap union (Dict.toList unions)
        ++ List.concatMap alias (Dict.toList aliases)


exposes : Src.Exposing -> Entry -> Bool
exposes exposure entry =
    let
        matches ( _, item ) =
            case ( item, entry.role ) of
                ( Src.Lower (A.At _ n), Value ) ->
                    n == entry.name

                ( Src.Upper (A.At _ n) ( _, Src.Public _ ), Constructor family ) ->
                    n == family

                ( Src.Upper (A.At _ n) _, Type ) ->
                    n == entry.name

                ( Src.Upper (A.At _ n) _, RecordConstructor ) ->
                    n == entry.name

                _ ->
                    False
    in
    case exposure of
        Src.Open _ _ ->
            True

        Src.Explicit (A.At _ items) ->
            List.any matches items


type alias Scope =
    { types : Dict String (Result String String)
    , values : Dict String (Result String String)
    , integerModel : Bool
    }


empty : Scope
empty =
    -- Elm makes List available directly in the initial type environment.
    Scope (Dict.singleton "List" (Ok "List")) Dict.empty False


importedFamilies : K.VerifiedEnv -> Canonical -> Dict String Interface -> List Src.Import -> Dict String Int
importedFamilies env home dependencies imports =
    let
        visible =
            scope False dependencies imports (Interface home [] [] Set.empty)

        indexed name key acc =
            case Result.toMaybe key |> Maybe.andThen (\k -> K.lookupInd k env) of
                Just ind ->
                    if List.isEmpty ind.indices then
                        acc

                    else
                        Dict.insert name (List.length ind.params) acc

                Nothing ->
                    acc
    in
    Dict.foldl indexed Dict.empty visible.types


scope : Bool -> Dict String Interface -> List Src.Import -> Interface -> Scope
scope inProof dependencies imports self =
    let
        (Canonical pkg modName) =
            self.home

        insert isLocal prefix entry names =
            let
                spelling =
                    prefix ++ entry.name

                add =
                    Dict.update spelling
                        (\old ->
                            if isLocal || old == Nothing || old == Just (Ok entry.key) then
                                Just (Ok entry.key)

                            else
                                Just (Err ("Ambiguous name '" ++ spelling ++ "'. Qualify it with its module name or import alias."))
                        )
            in
            case entry.role of
                Type ->
                    { names | types = add names.types }

                _ ->
                    { names | values = add names.values }

        addImport (Src.Import ( _, A.At _ raw ) alias ( _, exposed )) names =
            case Dict.get raw dependencies of
                Nothing ->
                    names

                Just other ->
                    let
                        prefix =
                            Maybe.map Src.c2Value alias |> Maybe.withDefault raw

                        qualified =
                            if inProof && modName == raw ++ ".Proofs" && other.home == Canonical pkg raw then
                                other.all

                            else
                                other.public
                    in
                    names
                        |> (\s -> List.foldl (insert False (prefix ++ ".")) s qualified)
                        |> (\s -> List.foldl (insert False "") s (List.filter (exposes exposed) other.public))

        -- The checked binary model is available to proofs as Int.*.
        -- An explicit module or alias owns its entire qualifier.
        usesInt (Src.Import ( _, A.At _ raw ) alias _) =
            (Maybe.map Src.c2Value alias |> Maybe.withDefault raw) == "Int"

        initial =
            { empty | integerModel = inProof && not (List.any usesInt imports) }
    in
    List.foldl (insert True "") (List.foldl addImport initial imports) self.all


{-| Prefer a short constructor name in an editable proof. A qualified
import may be the only unambiguous way to refer to it here.
-}
valueSpelling : Scope -> String -> String
valueSpelling names key =
    let
        short =
            local key
    in
    if resolve names False short == Ok (Sorts.base key) then
        short

    else
        names.values
            |> Dict.toList
            |> List.filter (\( _, value ) -> value == Ok (Sorts.base key))
            |> List.head
            |> Maybe.map Tuple.first
            |> Maybe.withDefault short


resolve : Scope -> Bool -> String -> Result String String
resolve names asType spelling =
    let
        preferred =
            if asType then
                names.types

            else
                names.values

        fallback =
            if asType then
                names.values

            else
                names.types

        builtin =
            if names.integerModel && String.startsWith "Int." spelling then
                case String.dropLeft 4 spelling of
                    "Digits" ->
                        "formelm/standard:FormElm.Integer:type:Digits"

                    name ->
                        Machine.value name

            else
                spelling
    in
    if String.contains ":" spelling then
        Err ("Invalid source name '" ++ spelling ++ "'")

    else
        case Dict.get spelling preferred of
            Just found ->
                found

            Nothing ->
                Dict.get spelling fallback |> Maybe.withDefault (Ok builtin)

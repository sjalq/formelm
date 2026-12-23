module FormElm.Signature exposing (Kind(..), infer)

{-| Elm quantifies the free type variables in a signature. In a companion
a checked family tells us the types of its indices too. Infer binders
from types only. A name in a proposition or a value is never evidence of
a missing parameter.
-}

import Dict exposing (Dict)
import FormElm.Eliminate exposing (Binder)
import FormElm.Kernel as K
import FormElm.Kernel.Term exposing (Level(..), Quantity(..), Term(..))
import FormElm.Names as Names
import FormElm.Surface exposing (STerm(..))
import Set exposing (Set)


type Kind
    = Function
    | Theorem
    | Contract


type alias Candidates =
    { order : List String, types : Dict String Term }


infer : K.VerifiedEnv -> Names.Scope -> Kind -> STerm -> Result String (List Binder)
infer env scope kind ty =
    let
        signature bound t acc =
            case t of
                SPi _ name domain rest ->
                    collect env scope bound (Sort (LType 0)) domain acc
                        |> Result.andThen (signature (Set.insert name bound) rest)

                _ ->
                    if kind == Theorem then
                        Ok acc

                    else
                        collect env scope bound (Sort (LType 0)) t acc

        bind candidates =
            let
                order =
                    if kind == Contract then
                        -- The bridge follows the solver's sorted free variables.
                        Dict.keys candidates.types

                    else
                        List.reverse candidates.order
            in
            List.filterMap (\n -> Dict.get n candidates.types |> Maybe.map (\t -> ( QZero, n, t ))) order
    in
    signature Set.empty ty (Candidates [] Dict.empty) |> Result.map bind


collect : K.VerifiedEnv -> Names.Scope -> Set String -> Term -> STerm -> Candidates -> Result String Candidates
collect env scope bound expected term acc =
    let
        tipe =
            Sort (LType 0)

        -- In an Elm type, a lower-case variable may have the same
        -- spelling as an imported value (notably Basics.e). Retain a
        -- checked type-valued definition or an actual index constant.
        declared name =
            case ( expected, Dict.get name scope.values ) of
                ( Sort _, Just (Ok global) ) ->
                    case Maybe.map .ty (K.lookupDef global env) of
                        Just (Sort _) ->
                            True

                        _ ->
                            False

                ( _, Just _ ) ->
                    True

                _ ->
                    K.lookupDef name env /= Nothing

        gather domain expr result =
            result |> Result.andThen (collect env scope bound domain expr)

        aliasArgs ty args result =
            case ( ty, args ) of
                ( Pi _ _ ((Sort _) as domain) more, arg :: rest ) ->
                    aliasArgs more rest (gather domain arg result)

                _ ->
                    result

        family head args =
            case head of
                SApp f x ->
                    family f (x :: args)

                SVar name ->
                    let
                        key =
                            Names.resolve scope True name |> Result.toMaybe |> Maybe.withDefault name

                        add ( ( _, _, domain ), value ) result =
                            case domain of
                                Sort _ ->
                                    gather domain value result

                                Global _ ->
                                    gather domain value result

                                _ ->
                                    result
                    in
                    case K.lookupInd key env of
                        Just ind ->
                            if List.isEmpty ind.indices || String.contains ":type:" key then
                                List.map2 Tuple.pair (ind.params ++ ind.indices) args
                                    |> List.foldl add (Ok acc)

                            else
                                Ok acc

                        Nothing ->
                            case ( key, expected, args ) of
                                ( "Succ", Global "Nat", [ n ] ) ->
                                    gather expected n (Ok acc)

                                _ ->
                                    -- An imported Elm type alias is a checked
                                    -- definition whose parameters are types.
                                    -- Its body may be a record or a function.
                                    if String.contains ":type:" key then
                                        case K.lookupDef key env of
                                            Just def ->
                                                aliasArgs def.ty args (Ok acc)

                                            Nothing ->
                                                Ok acc

                                    else
                                        Ok acc

                _ ->
                    Ok acc
    in
    case term of
        SVar name ->
            if Set.member name bound || not (startsLower name) || declared name then
                Ok acc

            else
                case Dict.get name acc.types of
                    Nothing ->
                        Ok { order = name :: acc.order, types = Dict.insert name expected acc.types }

                    Just earlier ->
                        if earlier == expected then
                            Ok acc

                        else
                            Err ("The arguments disagree on the type of '" ++ name ++ "'. Give it an explicit binder.")

        SPi _ name domain rest ->
            gather tipe domain (Ok acc)
                |> Result.andThen (collect env scope (Set.insert name bound) tipe rest)

        SApp _ _ ->
            family term []

        SPair a b ->
            gather tipe a (Ok acc) |> gather tipe b

        STriple a b c ->
            gather tipe a (Ok acc) |> gather tipe b |> gather tipe c

        SRecord fields ->
            List.foldl (Tuple.second >> gather tipe) (Ok acc) fields

        _ ->
            Ok acc


startsLower : String -> Bool
startsLower name =
    case String.uncons name of
        Just ( first, _ ) ->
            Char.isLower first && not (String.contains "." name)

        Nothing ->
            False

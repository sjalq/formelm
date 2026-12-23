module FormElm.Interfaces exposing (coreIfaces, modelValue, sequenceName, standalone)

import Compiler.Core.Index as Index
import Compiler.Elm.ModuleName as ModuleName
import Compiler.Elm.Package as Pkg
import Compiler.IR.Canonical as Can
import Compiler.IR.Canonical.Interface as I
import Compiler.IR.Source.Binop as Binop
import Dict exposing (Dict)


{-| Minimal built-in `elm/core` interfaces (`Basics`, `List`, `Maybe`, `Tuple`)
so standalone `.felm` files can be verified directly via `eco verify` without
requiring pre-downloaded packages.
-}
coreIfaces : Dict ModuleName.Raw I.Interface
coreIfaces =
    let
        boolUnion =
            Can.Union
                { vars = []
                , alts =
                    [ Can.Ctor { name = "True", index = Index.first, numArgs = 0, args = [] }
                    , Can.Ctor { name = "False", index = Index.second, numArgs = 0, args = [] }
                    ]
                , numAlts = 2
                , opts = Can.Enum
                }

        boolType =
            Can.TType ModuleName.basics "Bool" []

        notAnnotation =
            Can.Forall Dict.empty (Can.tLambda boolType boolType)

        boolBinopAnnotation =
            Can.Forall Dict.empty (Can.tLambda boolType (Can.tLambda boolType boolType))

        a =
            Can.TVar "a"

        b =
            Can.TVar "b"

        binaryVars =
            Dict.fromList [ ( "a", () ), ( "b", () ) ]

        pair =
            Can.TTuple a b Nothing

        numeric =
            Can.TVar "number"

        both var result =
            let
                t =
                    Can.TVar var
            in
            Can.Forall (Dict.singleton var ()) (Can.tLambda t (Can.tLambda t result))

        comparable =
            both "comparable" (Can.TVar "comparable")

        comparison op name var =
            ( op, I.Binop { name = name, annotation = both var boolType, associativity = Binop.Non, precedence = 4 } )

        arithmetic op name =
            ( op, I.Binop { name = name, annotation = both "number" numeric, associativity = Binop.Left, precedence = 6 } )

        pipeline op name assoc first second =
            ( op
            , I.Binop
                { name = name
                , annotation = Can.Forall binaryVars (Can.tLambda first (Can.tLambda second b))
                , associativity = assoc
                , precedence = 0
                }
            )

        basicsIface =
            I.Interface
                { home = Pkg.core
                , values =
                    Dict.fromList
                        [ ( "identity", Can.Forall (Dict.singleton "a" ()) (Can.tLambda a a) )
                        , ( "always", Can.Forall binaryVars (Can.tLambda a (Can.tLambda b a)) )
                        , ( "max", comparable )
                        , ( "min", comparable )
                        , ( "negate", Can.Forall (Dict.singleton "number" ()) (Can.tLambda numeric numeric) )
                        , ( "not", notAnnotation )
                        , ( "and", boolBinopAnnotation )
                        , ( "or", boolBinopAnnotation )
                        ]
                , unions = Dict.fromList [ ( "Bool", I.OpenUnion boolUnion ), ( "Int", I.ClosedUnion opaqueUnion ) ]
                , aliases = Dict.empty
                , binops =
                    Dict.fromList
                        [ pipeline "|>" "apR" Binop.Left a (Can.tLambda a b)
                        , pipeline "<|" "apL" Binop.Right (Can.tLambda a b) a
                        , ( "++", I.Binop { name = "append", annotation = both "appendable" (Can.TVar "appendable"), associativity = Binop.Right, precedence = 5 } )
                        , arithmetic "+" "add"
                        , arithmetic "-" "sub"
                        , comparison "==" "eq" "a"
                        , comparison "/=" "neq" "a"
                        , comparison "<" "lt" "comparable"
                        , comparison ">" "gt" "comparable"
                        , comparison "<=" "le" "comparable"
                        , comparison ">=" "ge" "comparable"
                        , ( "&&", I.Binop { name = "and", annotation = boolBinopAnnotation, associativity = Binop.Right, precedence = 3 } )
                        , ( "||", I.Binop { name = "or", annotation = boolBinopAnnotation, associativity = Binop.Right, precedence = 2 } )
                        ]
                }

        listType item =
            Can.TType ModuleName.list "List" [ item ]

        consAnnotation =
            Can.Forall (Dict.singleton "a" ())
                (Can.tLambda (Can.TVar "a") (Can.tLambda (listType (Can.TVar "a")) (listType (Can.TVar "a"))))

        listUnion =
            Can.Union
                { vars = [ "a" ]
                , alts = []
                , numAlts = 0
                , opts = Can.Normal
                }

        listIface =
            I.Interface
                { home = Pkg.core
                , values = Dict.singleton "cons" consAnnotation
                , unions = Dict.singleton "List" (I.ClosedUnion listUnion)
                , aliases = Dict.empty
                , binops =
                    Dict.singleton "::"
                        (I.Binop { name = "cons", annotation = consAnnotation, associativity = Binop.Right, precedence = 5 })
                }

        maybeUnion =
            Can.Union
                { vars = [ "a" ]
                , alts =
                    [ Can.Ctor { name = "Just", index = Index.first, numArgs = 1, args = [ Can.TVar "a" ] }
                    , Can.Ctor { name = "Nothing", index = Index.second, numArgs = 0, args = [] }
                    ]
                , numAlts = 2
                , opts = Can.Normal
                }

        maybeIface =
            I.Interface
                { home = Pkg.core
                , values = Dict.empty
                , unions = Dict.singleton "Maybe" (I.OpenUnion maybeUnion)
                , aliases = Dict.empty
                , binops = Dict.empty
                }

        tupleIface =
            I.Interface
                { home = Pkg.core
                , values =
                    Dict.fromList
                        [ ( "pair", Can.Forall binaryVars (Can.tLambda a (Can.tLambda b pair)) )
                        , ( "first", Can.Forall binaryVars (Can.tLambda pair a) )
                        , ( "second", Can.Forall binaryVars (Can.tLambda pair b) )
                        ]
                , unions = Dict.empty
                , aliases = Dict.empty
                , binops = Dict.empty
                }

        programUnion =
            Can.Union
                { vars = [ "flags", "model", "msg" ]
                , alts = []
                , numAlts = 0
                , opts = Can.Normal
                }

        cmdUnion =
            Can.Union
                { vars = [ "msg" ]
                , alts = []
                , numAlts = 0
                , opts = Can.Normal
                }

        subUnion =
            Can.Union
                { vars = [ "msg" ]
                , alts = []
                , numAlts = 0
                , opts = Can.Normal
                }

        cmdType m =
            Can.TType ModuleName.cmd "Cmd" [ m ]

        subType m =
            Can.TType ModuleName.sub "Sub" [ m ]

        programType f m msg =
            Can.TType ModuleName.platform "Program" [ f, m, msg ]

        workerAnnotation =
            let
                f =
                    Can.TVar "flags"

                m =
                    Can.TVar "model"

                msg =
                    Can.TVar "msg"

                cfgRecord =
                    Can.TRecord
                        (Dict.fromList
                            [ ( "init", Can.FieldType 0 (Can.tLambda f (Can.TTuple m (cmdType msg) Nothing)) )
                            , ( "update", Can.FieldType 1 (Can.tLambda msg (Can.tLambda m (Can.TTuple m (cmdType msg) Nothing))) )
                            , ( "subscriptions", Can.FieldType 2 (Can.tLambda m (subType msg)) )
                            ]
                        )
                        Nothing
            in
            Can.Forall (Dict.fromList [ ( "flags", () ), ( "model", () ), ( "msg", () ) ])
                (Can.tLambda cfgRecord (programType f m msg))

        platformIface =
            I.Interface
                { home = Pkg.core
                , values = Dict.singleton "worker" workerAnnotation
                , unions = Dict.singleton "Program" (I.ClosedUnion programUnion)
                , aliases = Dict.empty
                , binops = Dict.empty
                }

        cmdIface =
            I.Interface
                { home = Pkg.core
                , values = Dict.singleton "none" (Can.Forall (Dict.singleton "msg" ()) (cmdType (Can.TVar "msg")))
                , unions = Dict.singleton "Cmd" (I.ClosedUnion cmdUnion)
                , aliases = Dict.empty
                , binops = Dict.empty
                }

        subIface =
            I.Interface
                { home = Pkg.core
                , values = Dict.singleton "none" (Can.Forall (Dict.singleton "msg" ()) (subType (Can.TVar "msg")))
                , unions = Dict.singleton "Sub" (I.ClosedUnion subUnion)
                , aliases = Dict.empty
                , binops = Dict.empty
                }

        resultUnion =
            Can.Union
                { vars = [ "error", "value" ]
                , alts =
                    [ Can.Ctor { name = "Ok", index = Index.first, numArgs = 1, args = [ Can.TVar "value" ] }
                    , Can.Ctor { name = "Err", index = Index.second, numArgs = 1, args = [ Can.TVar "error" ] }
                    ]
                , numAlts = 2
                , opts = Can.Normal
                }

        resultIface =
            I.Interface
                { home = Pkg.core
                , values = Dict.empty
                , unions = Dict.singleton "Result" (I.OpenUnion resultUnion)
                , aliases = Dict.empty
                , binops = Dict.empty
                }

        opaqueUnion =
            Can.Union { vars = [], alts = [], numAlts = 0, opts = Can.Normal }

        stringIface =
            I.Interface
                { home = Pkg.core
                , values = Dict.empty
                , unions = Dict.singleton "String" (I.ClosedUnion opaqueUnion)
                , aliases = Dict.empty
                , binops = Dict.empty
                }

        charIface =
            I.Interface
                { home = Pkg.core
                , values = Dict.empty
                , unions = Dict.singleton "Char" (I.ClosedUnion opaqueUnion)
                , aliases = Dict.empty
                , binops = Dict.empty
                }

        emptyIface =
            I.Interface
                { home = Pkg.core
                , values = Dict.empty
                , unions = Dict.empty
                , aliases = Dict.empty
                , binops = Dict.empty
                }
    in
    Dict.fromList
        [ ( "Basics", basicsIface )
        , ( "List", listIface )
        , ( "Maybe", maybeIface )
        , ( "Result", resultIface )
        , ( "String", stringIface )
        , ( "Char", charIface )
        , ( "Debug", emptyIface )
        , ( "Tuple", tupleIface )
        , ( "Platform", platformIface )
        , ( "Platform.Cmd", cmdIface )
        , ( "Platform.Sub", subIface )
        ]


{-| These names are the correspondence between the elm/core API and
the checked library. Read the standalone types from the same verified
source the bridge uses. Keep the project's own interfaces intact.
-}
sequence : List ( ModuleName.Canonical, List ( String, String ) )
sequence =
    [ ( ModuleName.list
      , List.map (\name -> ( name, name ))
            [ "all", "any", "append", "concat", "concatMap", "filter", "filterMap", "foldl", "foldr", "head", "isEmpty", "map", "map2", "reverse", "tail" ]
      )
    , ( ModuleName.maybe
      , [ ( "map", "maybeMap" )
        , ( "map2", "maybeMap2" )
        , ( "andThen", "maybeThen" )
        , ( "withDefault", "maybeDefault" )
        ]
      )
    , ( ModuleName.result
      , [ ( "map", "resultMap" )
        , ( "map2", "resultMap2" )
        , ( "map3", "resultMap3" )
        , ( "mapError", "resultMapError" )
        , ( "andThen", "resultThen" )
        , ( "fromMaybe", "fromMaybe" )
        , ( "toMaybe", "toMaybe" )
        , ( "withDefault", "resultDefault" )
        ]
      )
    ]


sequenceName : String -> String
sequenceName name =
    "formelm/standard:FormElm.Sequence:value:" ++ name


modelValue : ModuleName.Canonical -> String -> Maybe String
modelValue home name =
    let
        find ( pkg, functions ) =
            if home == pkg then
                List.filterMap
                    (\( elm, checked ) ->
                        if name == elm then
                            Just (sequenceName checked)

                        else
                            Nothing
                    )
                    functions

            else
                []
    in
    List.concatMap find sequence |> List.head


standalone : Dict ModuleName.Raw I.Interface -> Dict ModuleName.Raw I.Interface
standalone library =
    case Dict.get "FormElm.Sequence" library of
        Nothing ->
            coreIfaces

        Just (I.Interface model) ->
            let
                include ( elm, checked ) values =
                    case Dict.get checked model.values of
                        Just annotation ->
                            Dict.insert elm annotation values

                        Nothing ->
                            values

                install ( ModuleName.Canonical _ name, functions ) ifaces =
                    Dict.update name
                        (Maybe.map
                            (\(I.Interface iface) ->
                                I.Interface { iface | values = List.foldl include iface.values functions }
                            )
                        )
                        ifaces
            in
            List.foldl install coreIfaces sequence

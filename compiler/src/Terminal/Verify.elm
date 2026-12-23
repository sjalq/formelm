module Terminal.Verify exposing
    ( run
    , Flags(..)
    , ReportMode(..)
    , verifyPathsForMake
    )

{-| The `eco verify` command: checks FormElm `.felm` (and `.elm`) files with
`FormElm.Verify` and prints the kernel-verified theorem and refinement report.

With `--erase=<path>`, also writes the proof-erased plain `.elm` source to
`<path>` so ordinary Elm tools can inspect or compile it directly.

-}

import Builder.File as File
import Compiler.Core.Index as Index
import Compiler.Elm.ModuleName as ModuleName
import Compiler.Elm.Package as Pkg
import Compiler.IR.Canonical as Can
import Compiler.IR.Canonical.Interface as I
import Compiler.IR.Source.Binop as Binop
import Compiler.Reporting.Doc as D
import Dict exposing (Dict)
import FormElm.Certificate as Certificate
import FormElm.Parse as FParse
import FormElm.Report as FReport
import FormElm.Verify as Verify
import System.Exit as Exit
import System.IO as IO exposing (FilePath)
import Task exposing (Task)


type ReportMode
    = Diagnostics
    | Evidence


type Flags
    = Flags
        { eraseOutput : Maybe FilePath
        , reportMode : Maybe ReportMode
        , certificate : Maybe FilePath
        , strict : Bool
        }


run : List FilePath -> Flags -> Task Never ()
run paths (Flags flags) =
    case paths of
        [] ->
            IO.writeLn IO.stderr "Usage: eco verify <file1.elm> <file2.felm> ... [--erase=<out.elm>] [--strict] [--report=json|evidence] [--certificate=<path>]"
                |> Task.andThen (\_ -> Exit.exitFailure)

        _ ->
            readAllSources paths []
                |> Task.andThen
                    (\readRes ->
                        case readRes of
                            Err err ->
                                IO.writeLn IO.stderr err
                                    |> Task.andThen (\_ -> Exit.exitFailure)

                            Ok sources ->
                                let
                                    enforce =
                                        if flags.strict then
                                            Verify.requireStrict

                                        else
                                            Ok
                                in
                                case Verify.verifySources Pkg.dummyName coreIfaces sources |> Result.andThen enforce of
                                    Err errs ->
                                        renderErrors (flags.reportMode /= Nothing) sources errs
                                            |> Task.andThen (\_ -> Exit.exitFailure)

                                    Ok reports ->
                                        let
                                            erase =
                                                case ( flags.eraseOutput, List.reverse sources ) of
                                                    ( Just outPath, ( lastPath, lastSrc ) :: _ ) ->
                                                        case FParse.parseFile lastPath lastSrc of
                                                            Ok parsed ->
                                                                File.writeUtf8 outPath parsed.erasedElm

                                                            Err err ->
                                                                IO.writeLn IO.stderr (FParse.errorToString err)
                                                                    |> Task.andThen (\_ -> Exit.exitFailure)

                                                    _ ->
                                                        Task.succeed ()

                                            certificate =
                                                case flags.certificate of
                                                    Just path ->
                                                        File.writeUtf8 path (Certificate.export reports)

                                                    Nothing ->
                                                        Task.succeed ()
                                        in
                                        erase
                                            |> Task.andThen (\_ -> certificate)
                                            |> Task.andThen (\_ -> printReports flags.reportMode reports)
                    )


printReports : Maybe ReportMode -> List Verify.VerifyReport -> Task Never ()
printReports mode reports =
    case mode of
        Just Diagnostics ->
            IO.writeLn IO.stdout "[]"

        Just Evidence ->
            IO.writeLn IO.stdout (Certificate.evidence reports)

        Nothing ->
            List.foldl
                (\rep acc -> acc |> Task.andThen (\_ -> IO.writeLn IO.stdout (Verify.formatReport rep)))
                (Task.succeed ())
                reports



renderErrors : Bool -> List ( FilePath, String ) -> List String -> Task Never ()
renderErrors isJson sources errs =
    let
        srcDict =
            Dict.fromList sources

        defaultPath =
            List.reverse sources |> List.head |> Maybe.map Tuple.first |> Maybe.withDefault "<unknown>"

        toDiag errStr =
            let
                matchedPath =
                    sources
                        |> List.filter (\( p, _ ) -> String.startsWith (p ++ ": ") errStr)
                        |> List.head
                        |> Maybe.map Tuple.first
                        |> Maybe.withDefault defaultPath

                srcText =
                    Dict.get matchedPath srcDict |> Maybe.withDefault ""
            in
            ( srcText, FReport.classifyError matchedPath srcText errStr )

        items =
            List.map toDiag errs
    in
    if isJson then
        IO.writeLn IO.stdout (FReport.encodeDiagnosticsJson (List.map Tuple.second items))

    else
        D.toAnsi IO.stderr (FReport.renderAllToDoc items)
            |> Task.andThen (\_ -> IO.writeLn IO.stderr "")


{-| Called by `eco make` when any entry path is a `.felm` file. Resolves
sibling `.elm` imports in the same directory, verifies all proofs/refinements,
and exits with failure if verification fails.
-}
verifyPathsForMake : List FilePath -> Task Never ()
verifyPathsForMake paths =
    let
        felmPaths =
            List.filter (String.endsWith ".felm") paths
    in
    if List.isEmpty felmPaths then
        Task.succeed ()

    else
        readAllSources felmPaths []
            |> Task.andThen
                (\res ->
                    case res of
                        Err err ->
                            IO.writeLn IO.stderr err
                                |> Task.andThen (\_ -> Exit.exitFailure)

                        Ok felmSources ->
                            loadSiblingElmImports felmSources
                                |> Task.andThen
                                    (\allSources ->
                                        case Verify.verifySources Pkg.dummyName coreIfaces allSources of
                                            Ok reports ->
                                                List.foldl
                                                    (\rep acc -> acc |> Task.andThen (\_ -> IO.writeLn IO.stdout (Verify.formatReport rep)))
                                                    (Task.succeed ())
                                                    reports

                                            Err errs ->
                                                renderErrors False allSources errs
                                                    |> Task.andThen (\_ -> Exit.exitFailure)
                                    )
                )


loadSiblingElmImports : List ( FilePath, String ) -> Task Never (List ( FilePath, String ))
loadSiblingElmImports felmSources =
    let
        extractImportedNames src =
            String.lines src
                |> List.filter (String.startsWith "import ")
                |> List.filterMap
                    (\line ->
                        String.dropLeft 7 line
                            |> String.words
                            |> List.head
                            |> Maybe.andThen
                                (\modName ->
                                    if Dict.member modName coreIfaces || modName == "Html" || modName == "Platform" then
                                        Nothing

                                    else
                                        Just modName
                                )
                    )

        dirOf path =
            case List.reverse (String.split "/" path) of
                _ :: revRest ->
                    String.join "/" (List.reverse revRest)

                [] ->
                    ""

        candidatePaths =
            List.concatMap
                (\( p, src ) ->
                    let
                        dir =
                            dirOf p
                    in
                    List.map
                        (\m ->
                            let
                                rel =
                                    String.replace "." "/" m ++ ".elm"
                            in
                            if String.isEmpty dir then
                                rel

                            else
                                dir ++ "/" ++ rel
                        )
                        (extractImportedNames src)
                )
                felmSources

        tryReadOne path accTask =
            accTask
                |> Task.andThen
                    (\acc ->
                        File.readUtf8OrError path
                            |> Task.map (\s -> ( path, s ) :: acc)
                            |> Task.onError (\_ -> Task.succeed acc)
                    )
    in
    List.foldl tryReadOne (Task.succeed []) candidatePaths
        |> Task.map (\elmDeps -> List.reverse elmDeps ++ felmSources)


readAllSources : List FilePath -> List ( FilePath, String ) -> Task Never (Result String (List ( FilePath, String )))
readAllSources paths acc =
    case paths of
        [] ->
            Task.succeed (Ok (List.reverse acc))

        path :: rest ->
            File.readUtf8OrError path
                |> Task.map Ok
                |> Task.onError (\_ -> Task.succeed (Err ("Could not read '" ++ path ++ "'")))
                |> Task.andThen
                    (\res ->
                        case res of
                            Err err ->
                                Task.succeed (Err err)

                            Ok src ->
                                readAllSources rest (( path, src ) :: acc)
                    )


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

        basicsIface =
            I.Interface
                { home = Pkg.core
                , values =
                    Dict.fromList
                        [ ( "identity", Can.Forall (Dict.singleton "a" ()) (Can.tLambda a a) )
                        , ( "always", Can.Forall binaryVars (Can.tLambda a (Can.tLambda b a)) )
                        , ( "not", notAnnotation )
                        , ( "and", boolBinopAnnotation )
                        , ( "or", boolBinopAnnotation )
                        ]
                , unions = Dict.singleton "Bool" (I.OpenUnion boolUnion)
                , aliases = Dict.empty
                , binops =
                    Dict.fromList
                        [ ( "&&", I.Binop { name = "and", annotation = boolBinopAnnotation, associativity = Binop.Right, precedence = 3 } )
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

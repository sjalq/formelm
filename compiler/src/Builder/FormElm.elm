module Builder.FormElm exposing
    ( Failure
    , Options
    , Snapshot
    , Verified
    , prepareExposed
    , preparePaths
    , verify
    )

{-| Resolve a companion against the same package interfaces and source
directories as an Elm build. Read implementations afresh, including on
interface cache hits. The builder consumes the checked runtime sources.
-}

import Builder.BackgroundWriter as BW
import Builder.Deps.Details as Details
import Builder.Deps.Registry as Registry
import Builder.Elm.Outline as Outline
import Builder.File as File
import Builder.Reporting as Reporting
import Builder.Reporting.Exit as Exit
import Builder.Reporting.Exit.Help as Help
import Builder.Stuff as Stuff
import Compiler.Elm.ModuleName as Module
import Compiler.Elm.Package as Pkg
import Compiler.IR.Canonical.Interface as I
import Compiler.IR.Source as Src
import Compiler.Parse.Module as Parse
import Compiler.Reporting.Doc as D
import Data.Map
import Data.NonEmptyList as NE
import Dict exposing (Dict)
import FormElm.Verify as Verify
import Set exposing (Set)
import System.IO exposing (FilePath)
import Task exposing (Task)
import Utils.Main as Utils
import Utils.Task.Extra as Task


type alias Options =
    { project : Maybe FilePath
    , standalone : Bool
    , localPackages : List ( Pkg.Name, FilePath )
    , kernelPackage : Maybe Pkg.Name
    , buildDir : Maybe String
    , strict : Bool
    , proofFuel : Maybe Int
    , searchSteps : Maybe Int
    }


type alias Checking =
    { strict : Bool, proofFuel : Maybe Int, searchSteps : Maybe Int }


type alias Failure =
    { sources : List ( String, String )
    , messages : List String
    , accepts : FilePath -> String -> Bool
    }


type alias Project =
    { home : Pkg.Name
    , kind : Parse.ProjectType
    , dirs : List FilePath
    , foreigns : Dict Module.Raw Details.Foreign
    , ifaces : Dict Module.Raw I.Interface
    , standalone : Bool
    }


type alias Node =
    { path : FilePath
    , input : Verify.Input
    , name : Module.Raw
    , imports : List Module.Raw
    }


type alias Walk =
    { known : Dict Module.Raw Node
    , done : Set Module.Raw
    , order : List Node
    }


type alias Snapshot =
    { byPath : Dict FilePath String
    , paths : Dict Module.Raw FilePath
    }


empty : Snapshot
empty =
    Snapshot Dict.empty Dict.empty


type alias Verified =
    { reports : List Verify.VerifyReport
    , snapshot : Snapshot
    , last : String
    }


problem : String -> String -> String -> Failure
problem label source message =
    Failure [ ( label, source ) ] [ label ++ ": " ++ message ] (\_ _ -> False)


at : Node -> String -> Task Failure a
at node message =
    Task.fail (problem node.input.label node.input.source message)


{-| The caller can explicitly select a project for a companion outside
the source tree. Standalone mode needs no registry or package cache.
-}
verify : Options -> Dict Module.Raw I.Interface -> List FilePath -> Task Never (Result Failure Verified)
verify options builtins files =
    let
        configError message =
            Task.fail (problem "elm.json" "" message)

        project root =
            Task.io (File.exists (Utils.fpCombine root "elm.json"))
                |> Task.andThen
                    (\exists ->
                        if not exists then
                            configError ("No elm.json in " ++ root)

                        else
                            Task.io (Stuff.resolveBundledPackages options.localPackages)
                                |> Task.andThen
                                    (\locals ->
                                        BW.withScope
                                            (\scope ->
                                                Stuff.withRootLockBuildDir root
                                                    options.buildDir
                                                    (Details.load Reporting.silent scope root options.buildDir Nothing False False locals Registry.NormalQuiet)
                                            )
                                            |> Task.eio (\err -> problem (Utils.fpCombine root "elm.json") "" (D.toString (Help.reportToDoc (Exit.makeToReport (Exit.MakeBadDetails err)))))
                                    )
                                |> Task.andThen (fromDetails root options.kernelPackage >> Task.io)
                    )

        standalone =
            if List.isEmpty options.localPackages && options.kernelPackage == Nothing && options.buildDir == Nothing then
                Task.succeed (Project Pkg.dummyName Parse.Application [] Dict.empty builtins True)

            else
                configError "A package or build option requires an Elm project. Pass --project=DIR."

        resolve =
            case ( options.standalone, options.project ) of
                ( True, Just _ ) ->
                    configError "Choose either --project=DIR or --standalone."

                ( True, Nothing ) ->
                    standalone

                ( False, Just path ) ->
                    Task.io (Utils.dirCanonicalizePath path)
                        |> Task.andThen
                            (\absolute ->
                                project
                                    (if Utils.fpTakeFileName absolute == "elm.json" then
                                        Utils.fpTakeDirectory absolute

                                     else
                                        absolute
                                    )
                            )

                ( False, Nothing ) ->
                    Task.io (findProject (List.reverse files))
                        |> Task.andThen
                            (\root ->
                                case root of
                                    Just dir ->
                                        project dir

                                    Nothing ->
                                        standalone
                            )
    in
    resolve |> Task.andThen (\prj -> check (Checking options.strict options.proofFuel options.searchSteps) prj files) |> Task.run


findProject : List String -> Task Never (Maybe FilePath)
findProject paths =
    let
        search rest dir =
            File.exists (Utils.fpCombine dir "elm.json")
                |> Task.andThen
                    (\exists ->
                        let
                            parent =
                                Utils.fpTakeDirectory dir
                        in
                        if exists then
                            Task.succeed (Just dir)

                        else if dir == parent || String.isEmpty parent then
                            findProject rest

                        else
                            search rest parent
                    )
    in
    case paths of
        [] ->
            Stuff.findRoot

        path :: rest ->
            Utils.dirCanonicalizePath path |> Task.andThen (Utils.fpTakeDirectory >> search rest)


fromDetails : FilePath -> Maybe Pkg.Name -> Details.Details -> Task Never Project
fromDetails root kernelPackage (Details.Details d) =
    let
        ( home, kind, srcDirs ) =
            case d.outline of
                Details.ValidApp appDirs ->
                    case kernelPackage of
                        Just name ->
                            ( name, Parse.KernelApplication name, NE.toList appDirs )

                        Nothing ->
                            ( Pkg.dummyName, Parse.Application, NE.toList appDirs )

                Details.ValidPkg pkg _ _ ->
                    ( pkg, Parse.Package pkg, [ Outline.RelativeSrcDir "src" ] )

        absolute dir =
            case dir of
                Outline.RelativeSrcDir path ->
                    Utils.dirCanonicalizePath (Utils.fpCombine root path)

                Outline.AbsoluteSrcDir path ->
                    Utils.dirCanonicalizePath path

        interface raw (Details.Foreign pkg others) ifaces =
            case ( others, Data.Map.get Module.toComparableCanonical (Module.Canonical pkg raw) d.extras.interfaces ) of
                ( [], Just (I.Public iface) ) ->
                    Dict.insert raw iface ifaces

                _ ->
                    ifaces
    in
    Task.mapM absolute srcDirs
        |> Task.map
            (\dirs ->
                Project home kind dirs d.foreigns (Dict.foldl interface Dict.empty d.foreigns) False
            )


preparePaths : FilePath -> Maybe Pkg.Name -> Details.Details -> List FilePath -> Task Never (Result Failure Snapshot)
preparePaths root kernelPkg details paths =
    if List.any (String.endsWith ".felm") paths then
        fromDetails root kernelPkg details
            |> Task.andThen (\prj -> check (Checking False Nothing Nothing) prj paths |> Task.map .snapshot |> Task.run)

    else
        Task.succeed (Ok empty)


prepareExposed : FilePath -> Maybe Pkg.Name -> Details.Details -> List Module.Raw -> Task Never (Result Failure Snapshot)
prepareExposed root kernelPkg details names =
    let
        exposedPath name =
            let
                stem =
                    Utils.fpCombine (Utils.fpCombine root "src") (Module.toFilePath name)
            in
            File.exists (stem ++ ".felm")
                |> Task.map
                    (\found ->
                        stem
                            ++ (if found then
                                    ".felm"

                                else
                                    ".elm"
                               )
                    )
    in
    Task.mapM exposedPath names |> Task.andThen (preparePaths root kernelPkg details)


read : Project -> FilePath -> Task Failure Node
read project label =
    File.readUtf8OrError label
        |> Task.mapError (\_ -> problem label "" ("Could not read '" ++ label ++ "'"))
        |> Task.andThen
            (\source ->
                case Verify.parseProject project.kind label source of
                    Err message ->
                        Task.fail (problem label source message)

                    Ok input ->
                        let
                            (Src.Module data) =
                                input.modul
                        in
                        Task.io (Utils.dirCanonicalizePath label)
                            |> Task.map (\path -> Node path input (Src.getName input.modul) (List.map Src.getImportName data.imports))
            )


{-| The path suffix is only used when the file is outside an Elm project.
For example, passing lib/Math/Laws.felm can expose lib/Math/Core.elm.
-}
standaloneDir : Node -> FilePath
standaloneDir node =
    let
        suffix =
            "/" ++ Module.toFilePath node.name ++ Utils.fpTakeExtension node.path
    in
    if String.endsWith suffix node.path then
        String.dropRight (String.length suffix) node.path

    else
        Utils.fpTakeDirectory node.path


candidates : Project -> Module.Raw -> Task Failure (List FilePath)
candidates project name =
    let
        both dir =
            let
                stem =
                    Utils.fpCombine dir (Module.toFilePath name)
            in
            [ stem ++ ".elm", stem ++ ".felm" ]
    in
    Task.io (Utils.filterM File.exists (List.concatMap both project.dirs))


check : Checking -> Project -> List FilePath -> Task Failure Verified
check checking initial labels =
    let
        checkRoots roots =
            let
                project =
                    if initial.standalone then
                        { initial | dirs = List.map standaloneDir roots |> Set.fromList |> Set.toList }

                    else
                        initial

                register node task =
                    task |> Task.andThen (registerRoot project node)
            in
            List.foldl register (Task.succeed Dict.empty) roots
                |> Task.andThen (\known -> walk project [] roots (Walk known Set.empty []))
                |> Task.andThen (\visited -> finish checking project roots (List.reverse visited.order))
    in
    Task.mapM (read initial) labels |> Task.andThen checkRoots


registerRoot : Project -> Node -> Dict Module.Raw Node -> Task Failure (Dict Module.Raw Node)
registerRoot project node known =
    let
        beside =
            Utils.fpDropExtension node.path
                ++ (if String.endsWith ".elm" node.path then
                        ".felm"

                    else
                        ".elm"
                   )

        inside dir =
            String.startsWith (Utils.fpAddTrailingPathSeparator dir) node.path
    in
    if Dict.member node.name known || Dict.member node.name project.foreigns || Dict.member node.name project.ifaces then
        at node ("Duplicate module '" ++ node.name ++ "'")

    else
        candidates project node.name
            |> Task.andThen (Task.mapM (Utils.dirCanonicalizePath >> Task.io))
            |> Task.andThen
                (\paths ->
                    if List.length paths > 1 || List.any ((/=) node.path) paths then
                        at node ("Ambiguous module '" ++ node.name ++ "' at " ++ String.join ", " (node.path :: paths))

                    else if not project.standalone && List.any inside project.dirs && List.isEmpty paths then
                        at node ("Module name '" ++ node.name ++ "' does not match its source path")

                    else
                        Task.io (File.exists beside)
                            |> Task.andThen
                                (\both ->
                                    if both then
                                        at node ("Ambiguous module '" ++ node.name ++ "'. Both .elm and .felm exist.")

                                    else
                                        Task.succeed (Dict.insert node.name node known)
                                )
                )


walk : Project -> List Module.Raw -> List Node -> Walk -> Task Failure Walk
walk project stack pending state =
    case pending of
        [] ->
            Task.succeed state

        node :: rest ->
            visit project stack node state |> Task.andThen (walk project stack rest)


visit : Project -> List Module.Raw -> Node -> Walk -> Task Failure Walk
visit project stack node state =
    if Set.member node.name state.done then
        Task.succeed state

    else if List.member node.name stack then
        at node ("Cyclic imports: " ++ String.join " -> " (List.reverse (node.name :: stack)))

    else
        let
            follow dep task =
                task |> Task.andThen (dependency project (node.name :: stack) node dep)
        in
        List.foldl follow (Task.succeed state) node.imports
            |> Task.map (\st -> { st | done = Set.insert node.name st.done, order = node :: st.order })


dependency : Project -> List Module.Raw -> Node -> Module.Raw -> Walk -> Task Failure Walk
dependency project stack parent name state =
    let
        descend node =
            if node.name /= name then
                at node ("Expected module '" ++ name ++ "', but the file declares '" ++ node.name ++ "'")

            else if String.endsWith ".elm" parent.input.label && String.endsWith ".felm" node.input.label then
                at parent ("Ordinary Elm cannot import " ++ name ++ ".felm. Import the Elm module from its proof companion instead.")

            else
                visit project stack node { state | known = Dict.insert name node state.known }

        foreignOk =
            Dict.member name project.ifaces
    in
    case Dict.get name state.known of
        Just node ->
            descend node

        Nothing ->
            if Set.member name state.done then
                Task.succeed state

            else
                candidates project name
                    |> Task.andThen
                        (\paths ->
                            case paths of
                                [] ->
                                    if foreignOk then
                                        Task.succeed { state | done = Set.insert name state.done }

                                    else if Dict.member name project.foreigns then
                                        at parent ("Ambiguous or inaccessible package module '" ++ name ++ "'")

                                    else
                                        at parent ("Unresolved imports for " ++ parent.name ++ ": " ++ name)

                                [ path ] ->
                                    if foreignOk || Dict.member name project.foreigns then
                                        at parent ("Ambiguous local and package module '" ++ name ++ "'")

                                    else
                                        read project path |> Task.andThen descend

                                _ ->
                                    at parent ("Ambiguous module '" ++ name ++ "': " ++ String.join ", " paths)
                        )


finish : Checking -> Project -> List Node -> List Node -> Task Failure Verified
finish checking project roots nodes =
    let
        configure input =
            { input
                | proofFuel = Maybe.withDefault input.proofFuel checking.proofFuel
                , searchSteps = Maybe.withDefault input.searchSteps checking.searchSteps
            }

        inputs =
            List.map (.input >> configure) nodes

        enforce =
            if checking.strict then
                Verify.requireStrict

            else
                Ok

        verifyInputs modules =
            Verify.verifyProject project.home project.ifaces modules |> Result.andThen enforce

        -- Reuse the exact source snapshot, interfaces, module order and
        -- budgets of this run. Only the hole's module is reparsed. A
        -- trial never writes a certificate or replaces an input file.
        accepts path source =
            let
                replace input =
                    if input.label == path then
                        Verify.parseProject input.projectType path source
                            |> Result.map configure
                            |> Result.mapError List.singleton

                    else
                        Ok input

                collect input rest =
                    Result.map2 (::) (replace input) rest
            in
            case List.foldr collect (Ok []) inputs |> Result.andThen verifyInputs of
                Ok _ ->
                    True

                Err _ ->
                    False
    in
    case verifyInputs inputs of
        Err messages ->
            Task.fail (Failure (List.map (\i -> ( i.label, i.source )) inputs) messages accepts)

        Ok reports ->
            let
                remember node report =
                    [ ( node.path, report.erasedElm ), ( node.input.label, report.erasedElm ) ]

                snapshot =
                    Snapshot
                        (List.map2 remember nodes reports |> List.concat |> Dict.fromList)
                        (List.map (\n -> ( n.name, n.path )) nodes |> Dict.fromList)
            in
            case List.reverse roots |> List.head |> Maybe.andThen (\root -> Dict.get root.path snapshot.byPath) of
                Just last ->
                    Task.succeed (Verified reports snapshot last)

                Nothing ->
                    Task.fail (Failure [] [ "Expected an Elm or FormElm entry point." ] accepts)

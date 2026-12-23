module Terminal.Verify exposing
    ( run
    , Flags(..)
    , ReportMode(..)
    )

{-| The `eco verify` command: checks FormElm `.felm` (and `.elm`) files with
`FormElm.Verify` and prints the kernel-verified theorem and refinement report.

With `--erase=<path>`, also writes the proof-erased plain `.elm` source to
`<path>` so ordinary Elm tools can inspect or compile it directly.

-}

import Builder.File as File
import Builder.FormElm as Project
import Compiler.Reporting.Doc as D
import Dict
import FormElm.Certificate as Certificate
import FormElm.Interfaces exposing (coreIfaces)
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
        , options : Project.Options
        }


run : List FilePath -> Flags -> Task Never ()
run paths (Flags flags) =
    case paths of
        [] ->
            IO.writeLn IO.stderr "Usage: eco verify <file1.elm> <file2.felm> ... [--erase=<out.elm>] [--strict] [--proof-fuel=N] [--search-steps=N] [--report=json|evidence] [--certificate=<path>]"
                |> Task.andThen (\_ -> Exit.exitFailure)

        _ ->
            Project.verify flags.options coreIfaces paths
                |> Task.andThen
                    (\result ->
                        case result of
                            Err error ->
                                renderErrors (flags.reportMode /= Nothing) error.sources error.messages
                                    |> Task.andThen (\_ -> Exit.exitFailure)

                            Ok verified ->
                                let
                                    write target contents =
                                        case target of
                                            Just path ->
                                                File.writeUtf8 path (contents ())

                                            Nothing ->
                                                Task.succeed ()
                                in
                                write flags.eraseOutput (\_ -> verified.last)
                                    |> Task.andThen (\_ -> write flags.certificate (\_ -> Certificate.export verified.reports))
                                    |> Task.andThen (\_ -> printReports flags.reportMode verified.reports)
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

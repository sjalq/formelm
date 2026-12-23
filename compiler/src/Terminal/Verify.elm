module Terminal.Verify exposing
    ( run
    , Flags(..)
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
import Dict exposing (Dict)
import FormElm.Parse as FParse
import FormElm.Verify as Verify
import System.Exit as Exit
import System.IO as IO exposing (FilePath)
import Task exposing (Task)


type Flags
    = Flags { eraseOutput : Maybe FilePath }


run : List FilePath -> Flags -> Task Never ()
run paths (Flags flags) =
    case paths of
        [] ->
            IO.writeLn IO.stderr "Usage: eco verify <file.felm> [--erase=<out.elm>]"
                |> Task.andThen (\_ -> Exit.exitFailure)

        _ ->
            verifyFiles paths flags.eraseOutput True


verifyFiles : List FilePath -> Maybe FilePath -> Bool -> Task Never ()
verifyFiles paths maybeErase allOk =
    case paths of
        [] ->
            if allOk then
                Task.succeed ()

            else
                Exit.exitFailure

        path :: rest ->
            File.readUtf8OrError path
                |> Task.map Ok
                |> Task.onError (\_ -> Task.succeed (Err "file could not be read"))
                |> Task.andThen
                    (\readRes ->
                        case readRes of
                            Err err ->
                                IO.writeLn IO.stderr ("Could not read '" ++ path ++ "': " ++ err)
                                    |> Task.andThen (\_ -> verifyFiles rest maybeErase False)

                            Ok src ->
                                case Verify.verifySource Pkg.core coreIfaces src of
                                    Ok report ->
                                        IO.writeLn IO.stdout (Verify.formatReport report)
                                            |> Task.andThen
                                                (\_ ->
                                                    case maybeErase of
                                                        Just outPath ->
                                                            case FParse.parseSource src of
                                                                Ok parsed ->
                                                                    File.writeUtf8 outPath parsed.erasedElm
                                                                        |> Task.andThen (\_ -> IO.writeLn IO.stdout ("  Wrote proof-erased Elm -> " ++ outPath))

                                                                Err _ ->
                                                                    Task.succeed ()

                                                        Nothing ->
                                                            Task.succeed ()
                                                )
                                            |> Task.andThen (\_ -> verifyFiles rest maybeErase allOk)

                                    Err errs ->
                                        IO.writeLn IO.stderr ("FormElm verification FAILED for '" ++ path ++ "':")
                                            |> Task.andThen
                                                (\_ ->
                                                    List.foldl
                                                        (\e acc -> acc |> Task.andThen (\_ -> IO.writeLn IO.stderr ("  - " ++ e)))
                                                        (Task.succeed ())
                                                        errs
                                                )
                                            |> Task.andThen (\_ -> verifyFiles rest maybeErase False)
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

        basicsIface =
            I.Interface
                { home = Pkg.core
                , values = Dict.empty
                , unions = Dict.singleton "Bool" (I.OpenUnion boolUnion)
                , aliases = Dict.empty
                , binops = Dict.empty
                }

        listType a =
            Can.TType ModuleName.list "List" [ a ]

        consAnnotation =
            Can.Forall (Dict.singleton "a" ())
                (Can.tLambda (Can.TVar "a") (Can.tLambda (listType (Can.TVar "a")) (listType (Can.TVar "a"))))

        listIface =
            I.Interface
                { home = Pkg.core
                , values = Dict.singleton "cons" consAnnotation
                , unions = Dict.empty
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
        , ( "Tuple", tupleIface )
        ]

module FormElm.Verify exposing
    ( VerifyReport
    , verifySource
    , verifySources
    , verifyCanonical
    , formatReport
    )

{-| End-to-end FormElm verification orchestrator.

Pipeline:
  1. `FormElm.Parse.parseSource` splits native FormElm declarations (`theorem`,
     `refine`, `total`, indexed GADT `type`) from ordinary Elm and produces
     line-number-preserving erased Elm source.
  2. Eco's own `Parse.Module.fromByteString` -> `Canonicalize` -> `TypeTyped` +
     `PostSolve` -> `Nitpick` checks the erased Elm module and computes exact
     per-node types (`nodeTypes`).
  3. `FormElm.Bridge.liftModule` lifts certified Elm unions and functions into
     `FormElm.Kernel.VerifiedEnv`.
  4. `FormElm.Elab` + `FormElm.Tactic` elaborate indexed GADTs, `total`
     assertions, `refine` contracts, and `theorem` proofs, submitting every
     declaration and proof term to `FormElm.Kernel` for independent checking.
  5. `FormElm.Refine.checkRefinements` enforces every `refine` contract at
     every call site (rejecting direct violations, aliases, and higher-order
     escapes).

-}

import Array
import Compiler.Canonicalize.Effects as Effects
import Compiler.Canonicalize.Error as CanError
import Compiler.Canonicalize.Module as Canonicalize
import Compiler.Core.Annotation as A
import Compiler.Core.Name exposing (Name)
import Compiler.Elm.ModuleName as ModuleName
import Compiler.Elm.Package as Pkg
import Compiler.IR.Canonical as Can
import Compiler.IR.Canonical.Interface as I
import Compiler.IR.Source as Src
import Compiler.Nitpick.Error as PatternError
import Compiler.Nitpick.PatternMatches as PatternMatches
import Compiler.Parse.Error as ParseError
import Compiler.Parse.Module as ParseModule
import Compiler.Reporting.Doc as D
import Compiler.Reporting.Render.Code as Code
import Compiler.Reporting.Render.Type.Localizer as Localizer
import Compiler.Reporting.Report as R
import Compiler.Reporting.Result as ReportingResult
import Compiler.Type.Constrain.Typed.Module as TypeTyped
import Compiler.Type.Error as TypeError
import Compiler.Type.PostSolve as PostSolve
import Compiler.Type.Solve as TypeSolve
import Compiler.Type.State.IO as TypeCheck
import Data.NonEmptyList as NE
import Data.OneOrMore as OneOrMore
import Dict exposing (Dict)
import FormElm.Bridge as Bridge
import FormElm.Elab as Elab
import FormElm.Kernel as K
import FormElm.Parse as FParse
import FormElm.Refine as Refine
import FormElm.Surface as S
import FormElm.Tactic as Tactic


type alias VerifyReport =
    { moduleName : String
    , certifiedDefs : List String
    , uncertifiedDefs : List ( String, String )
    , verifiedTheorems : List String
    , verifiedInductives : List String
    , checkedRefinements : List String
    , env : K.VerifiedEnv
    }


formatReport : VerifyReport -> String
formatReport rep =
    let
        axiomBadge =
            if K.usesQuotient rep.env then
                "quotient axiom"

            else
                "0 axioms"

        header =
            "FormElm verified module '" ++ rep.moduleName ++ "' (" ++ axiomBadge ++ "):"

        indLines =
            if List.isEmpty rep.verifiedInductives then
                []

            else
                [ "  Indexed GADTs:   " ++ String.join ", " rep.verifiedInductives ]

        defLines =
            [ "  Certified total: " ++ String.join ", " rep.certifiedDefs ]

        uncertLines =
            if List.isEmpty rep.uncertifiedDefs then
                []

            else
                [ "  Uncertified Elm: "
                    ++ String.join ", " (List.map (\( n, r ) -> n ++ " (" ++ r ++ ")") rep.uncertifiedDefs)
                ]

        thmLines =
            List.map (\t -> "  [OK] theorem " ++ t ++ "  (kernel verified)") rep.verifiedTheorems

        refLines =
            List.map (\r -> "  [OK] refine  " ++ r ++ "  (all call sites verified)") rep.checkedRefinements
    in
    String.join "\n" (header :: indLines ++ defLines ++ uncertLines ++ thmLines ++ refLines)


{-| Verifies a standalone `.felm` or `.elm` source string against `ifaces`. -}
verifySource :
    Pkg.Name
    -> Dict ModuleName.Raw I.Interface
    -> String
    -> Result (List String) VerifyReport
verifySource pkg ifaces source =
    verifySourceIn pkg ifaces K.emptyEnv Dict.empty source
        |> Result.map (\r -> r.report)


{-| Verifies an ordered list of `( label, source )` modules (e.g., pure `.elm`
modules followed by `.felm` modules that import them), threading both Eco's
`I.Interface` map, `FormElm.Kernel.VerifiedEnv`, and `RefineSpec`s across
module boundaries.
-}
verifySources :
    Pkg.Name
    -> Dict ModuleName.Raw I.Interface
    -> List ( String, String )
    -> Result (List String) (List VerifyReport)
verifySources pkg initialIfaces modules =
    let
        step ( label, src ) accRes =
            accRes
                |> Result.andThen
                    (\st ->
                        verifySourceIn pkg st.ifaces st.env st.refines src
                            |> Result.mapError (List.map (\e -> label ++ ": " ++ e))
                            |> Result.map
                                (\res ->
                                    { ifaces = Dict.insert res.report.moduleName res.iface st.ifaces
                                    , env = res.report.env
                                    , refines = res.refines
                                    , reports = res.report :: st.reports
                                    }
                                )
                    )
    in
    List.foldl step (Ok { ifaces = initialIfaces, env = K.emptyEnv, refines = Dict.empty, reports = [] }) modules
        |> Result.map (\st -> List.reverse st.reports)


verifySourceIn :
    Pkg.Name
    -> Dict ModuleName.Raw I.Interface
    -> K.VerifiedEnv
    -> Dict String Refine.RefineSpec
    -> String
    -> Result (List String) { report : VerifyReport, iface : I.Interface, refines : Dict String Refine.RefineSpec }
verifySourceIn pkg ifaces env0 refines0 source =
    case FParse.parseSource source of
        Err parseErr ->
            Err [ FParse.errorToString parseErr ]

        Ok parsed ->
            let
                projectType =
                    if pkg == Pkg.core then
                        ParseModule.Package pkg

                    else
                        ParseModule.Application

                codeSource =
                    Code.toSource parsed.erasedElm
            in
            case ParseModule.fromByteString projectType parsed.erasedElm of
                Err syntaxErr ->
                    Err [ renderEcoReport (ParseError.toReport codeSource syntaxErr) ]

                Ok srcMod ->
                    case ReportingResult.run (Canonicalize.canonicalize pkg ifaces srcMod) of
                        Err canErrs ->
                            let
                                (NE.Nonempty firstErr restErrs) =
                                    OneOrMore.destruct NE.Nonempty canErrs
                            in
                            Err (List.map (\e -> renderEcoReport (CanError.toReport codeSource e)) (firstErr :: restErrs))

                        Ok canMod ->
                            let
                                ioRes =
                                    TypeTyped.constrainWithIds canMod
                                        |> TypeCheck.andThen
                                            (\( constraint, nodeVars, _ ) ->
                                                TypeSolve.runWithIds constraint nodeVars
                                            )
                                        |> TypeCheck.unsafePerformIO
                            in
                            case ioRes of
                                Err typeErrs ->
                                    let
                                        localizer =
                                            Localizer.fromModule srcMod

                                        (NE.Nonempty firstErr restErrs) =
                                            typeErrs
                                    in
                                    Err (List.map (\e -> renderEcoReport (TypeError.toReport codeSource localizer e)) (firstErr :: restErrs))

                                Ok { annotations, nodeTypes } ->
                                    let
                                        solvedAnns =
                                            Dict.map (\_ e -> e.annotation) annotations

                                        postSolved =
                                            PostSolve.postSolve solvedAnns canMod nodeTypes

                                        nodeTypesDict =
                                            Array.toIndexedList postSolved.nodeTypes
                                                |> List.filterMap (\( i, maybeT ) -> Maybe.map (\t -> ( i, t )) maybeT)
                                                |> Dict.fromList

                                        iface =
                                            I.fromModule pkg canMod solvedAnns
                                    in
                                    case PatternMatches.check canMod of
                                        Err patErrs ->
                                            let
                                                (NE.Nonempty firstErr restErrs) =
                                                    patErrs
                                            in
                                            Err (List.map (\e -> renderEcoReport (PatternError.toReport codeSource e)) (firstErr :: restErrs))

                                        Ok () ->
                                            verifyCanonicalWith env0 refines0 (Src.getName srcMod) canMod solvedAnns nodeTypesDict parsed.surface
                                                |> Result.map (\( rep, nextRefines ) -> { report = rep, iface = iface, refines = nextRefines })


renderEcoReport : R.Report -> String
renderEcoReport (R.Report r) =
    let
        (A.Region (A.Position row _) _) =
            r.region
    in
    "ELM " ++ r.title ++ " (line " ++ String.fromInt row ++ "):\n" ++ D.toString r.doc


{-| Verifies an already-canonicalized and typed Eco module against its parsed
FormElm surface declarations.
-}
verifyCanonical :
    String
    -> Can.Module
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> S.Module
    -> Result (List String) VerifyReport
verifyCanonical modName canMod annotations nodeTypes surface =
    verifyCanonicalWith K.emptyEnv Dict.empty modName canMod annotations nodeTypes surface
        |> Result.map Tuple.first


verifyCanonicalWith :
    K.VerifiedEnv
    -> Dict String Refine.RefineSpec
    -> String
    -> Can.Module
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> S.Module
    -> Result (List String) ( VerifyReport, Dict String Refine.RefineSpec )
verifyCanonicalWith env0 refines0 modName canMod annotations nodeTypes surface =
    let
        -- 1. First elaborate and check any IndexedTypeDecl (GADTs) so they are in VerifiedEnv
        --    before lifting Elm functions or theorems.
        indexedResult =
            List.foldl
                (\decl accRes ->
                    case decl of
                        S.IndexedTypeDecl indSurf ->
                            accRes
                                |> Result.andThen
                                    (\( env, names ) ->
                                        Elab.elabIndexedType env indSurf
                                            |> Result.andThen
                                                (\indDecl ->
                                                    K.checkInductive env indDecl
                                                        |> Result.mapError K.errorToString
                                                        |> Result.map (\nextEnv -> ( nextEnv, indSurf.name :: names ))
                                                )
                                    )

                        _ ->
                            accRes
                )
                (Ok ( env0, [] ))
                surface.decls
    in
    case indexedResult of
        Err err ->
            Err [ err ]

        Ok ( envWithGadts, gadtNamesRev ) ->
            let
                -- 2. Lift the real Elm module into VerifiedEnv
                bridgeRes =
                    Bridge.liftModule envWithGadts canMod annotations nodeTypes

                -- 3. Check `total` enforcement assertions, `refine` specs, and `theorem` proofs
                stepDecl decl st =
                    case decl of
                        S.TotalDecl { name } ->
                            case Dict.get name bridgeRes.certifications of
                                Just Bridge.CertifiedTotal ->
                                    st

                                Just (Bridge.Uncertified reason) ->
                                    { st
                                        | errs =
                                            ("FormElm totality error: '" ++ name ++ "' is marked `total` but is " ++ Bridge.certificationToString (Bridge.Uncertified reason)) :: st.errs
                                    }

                                Nothing ->
                                    { st
                                        | errs =
                                            ("FormElm totality error: unknown function '" ++ name ++ "'") :: st.errs
                                    }

                        S.RefineDecl { name, ty } ->
                            if not (Dict.member name bridgeRes.certifications) && K.lookupDef name st.env == Nothing then
                                { st | errs = ("refine " ++ name ++ ": unknown function '" ++ name ++ "'") :: st.errs }

                            else
                                case Elab.elabTerm st.env Elab.emptyElabCtx ty of
                                    Err e ->
                                        { st | errs = ("refine " ++ name ++ ": " ++ e) :: st.errs }

                                    Ok cTy ->
                                        let
                                            spec =
                                                { name = name
                                                , valueArity = countValuePis cTy
                                                , preconditionName = "NonEmpty"
                                                , fullType = cTy
                                                }
                                        in
                                        { st | refines = Dict.insert name spec st.refines }

                        S.TheoremDecl { name, ty, proof } ->
                            case Elab.elabTerm st.env Elab.emptyElabCtx ty of
                                Err e ->
                                    { st | errs = ("theorem " ++ name ++ " type error: " ++ e) :: st.errs }

                                Ok coreTy ->
                                    let
                                        proofTermResult =
                                            case proof of
                                                S.TermProof sProof ->
                                                    Elab.elabTermWithExpected st.env Elab.emptyElabCtx (Just coreTy) sProof

                                                S.TacticProof tactics ->
                                                    Tactic.runTactics st.env coreTy tactics
                                    in
                                    case proofTermResult of
                                        Err e ->
                                            { st | errs = ("theorem " ++ name ++ " proof error: " ++ e) :: st.errs }

                                        Ok coreProof ->
                                            case K.checkTheorem st.env name coreTy coreProof of
                                                Ok nextEnv ->
                                                    { st | env = nextEnv, thms = name :: st.thms }

                                                Err kErr ->
                                                    { st | errs = ("theorem " ++ name ++ " kernel rejected: " ++ K.errorToString kErr) :: st.errs }

                        S.DepDefDecl { name, ty, body } ->
                            case Elab.elabTerm st.env Elab.emptyElabCtx ty of
                                Err e ->
                                    { st | errs = ("def " ++ name ++ " type error: " ++ e) :: st.errs }

                                Ok coreTy ->
                                    case Elab.elabTermWithExpected st.env Elab.emptyElabCtx (Just coreTy) body of
                                        Err e ->
                                            { st | errs = ("def " ++ name ++ " body error: " ++ e) :: st.errs }

                                        Ok coreBody ->
                                            case K.checkDef st.env { name = name, ty = coreTy, body = coreBody, transparent = True } of
                                                Ok nextEnv ->
                                                    { st | env = nextEnv }

                                                Err kErr ->
                                                    { st | errs = ("def " ++ name ++ " kernel rejected: " ++ K.errorToString kErr) :: st.errs }

                        _ ->
                            st

                stepResult =
                    List.foldl stepDecl
                        { env = bridgeRes.env, refines = refines0, thms = [], errs = [] }
                        surface.decls

                finalEnv =
                    stepResult.env

                refineSpecs =
                    stepResult.refines

                verifiedThmsRev =
                    stepResult.thms

                declErrors =
                    stepResult.errs

                -- 4. Enforce all `refine` contracts at every call site in the module
                refineErrs =
                    Refine.checkRefinements finalEnv refineSpecs canMod
                        |> List.map Refine.errorToString

                allErrors =
                    List.reverse declErrors ++ refineErrs
            in
            if not (List.isEmpty allErrors) then
                Err allErrors

            else
                let
                    certified =
                        Dict.toList bridgeRes.certifications
                            |> List.filterMap
                                (\( n, c ) ->
                                    case c of
                                        Bridge.CertifiedTotal ->
                                            Just n

                                        _ ->
                                            Nothing
                                )

                    uncertified =
                        Dict.toList bridgeRes.certifications
                            |> List.filterMap
                                (\( n, c ) ->
                                    case c of
                                        Bridge.Uncertified r ->
                                            Just ( n, Bridge.certificationToString (Bridge.Uncertified r) )

                                        _ ->
                                            Nothing
                                )
                in
                Ok
                    ( { moduleName = modName
                      , certifiedDefs = certified
                      , uncertifiedDefs = uncertified
                      , verifiedTheorems = List.reverse verifiedThmsRev
                      , verifiedInductives = List.reverse gadtNamesRev
                      , checkedRefinements = Dict.keys refineSpecs
                      , env = finalEnv
                      }
                    , refineSpecs
                    )


countValuePis : K.Term -> Int
countValuePis term =
    case term of
        K.Pi K.QMany _ _ cod ->
            1 + countValuePis cod

        K.Pi K.QOne _ _ cod ->
            1 + countValuePis cod

        K.Pi K.QZero _ _ cod ->
            countValuePis cod

        _ ->
            0

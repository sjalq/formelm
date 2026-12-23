module FormElm.Verify exposing
    ( VerifyReport
    , verifySource
    , verifySources
    , verifyProject
    , parseProject
    , Input
    , verifyCanonical
    , formatReport
    , requireStrict
    , parseElm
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
  5. `FormElm.Refine.checkRefinements` checks uses of the contracts in
     the graph after all contracts are known.

-}

import Array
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
import FormElm.Contract as Contract
import FormElm.Elab as Elab
import FormElm.Erase as Erase
import FormElm.Kernel as K
import FormElm.Names as Names
import FormElm.Parse as FParse
import FormElm.Refine as Refine
import FormElm.Signature as Signature
import FormElm.Surface as S
import FormElm.Tactic as Tactic


type alias VerifyReport =
    { moduleName : String
    , home : ModuleName.Canonical
    , recordConstructors : List String
    , erasedElm : String
    , certifiedDefs : List String
    , uncertifiedDefs : List ( String, String )
    , imports : List String
    , verifiedDefinitions : List String
    , verifiedTheorems : List String
    , verifiedInductives : List String
    , checkedRefinements : List String
    , contracts : List Contract.Spec
    , checks : List Contract.Proof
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
            (if List.isEmpty rep.uncertifiedDefs then
                "FormElm verified module '"

             else
                "FormElm partially verified module '"
            )
                ++ rep.moduleName ++ "' (" ++ axiomBadge ++ "):"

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

        depLines =
            List.map (\n -> "  [OK] def " ++ n ++ "  (kernel verified)") rep.verifiedDefinitions

        thmLines =
            List.map (\t -> "  [OK] theorem " ++ t ++ "  (kernel verified)") rep.verifiedTheorems

        refLines =
            List.map (\r -> "  [OK] refine  " ++ r ++ "  (checked within the supplied sources)") rep.checkedRefinements
    in
    String.join "\n" (header :: indLines ++ defLines ++ uncertLines ++ depLines ++ thmLines ++ refLines)


{-| Strict mode covers all supplied modules, including modules containing
proofs. An export list cannot hide an uncertified private helper.
-}
requireStrict : List VerifyReport -> Result (List String) (List VerifyReport)
requireStrict reports =
    let
        issues r =
            List.map
                (\( n, reason ) -> "Uncertified " ++ r.moduleName ++ "." ++ n ++ " (" ++ reason ++ ")")
                r.uncertifiedDefs
                ++ (if K.usesQuotient r.env then
                        [ "Quotient assumption in the dependencies of " ++ r.moduleName ]

                    else
                        []
                   )
    in
    case List.concatMap issues reports of
        [] ->
            Ok reports

        errors ->
            Err errors


initialize : Result (List String) K.VerifiedEnv
initialize =
    K.initEnv |> Result.mapError (\e -> [ "FormElm kernel initialization failed: " ++ K.errorToString e ])


{-| Verifies a standalone `.felm` or `.elm` source string against `ifaces`. -}
verifySource :
    Pkg.Name
    -> Dict ModuleName.Raw I.Interface
    -> String
    -> Result (List String) VerifyReport
verifySource pkg ifaces source =
    parseProject (defaultProject pkg) "<companion>" source
        |> Result.mapError List.singleton
        |> Result.andThen
            (\input ->
                initialize
                    |> Result.andThen (\env -> verifySourceIn pkg ifaces (Dict.map Names.fromDependency ifaces) env Dict.empty input)
            )
        |> Result.andThen (\res -> checkCalls res.report.env res.refines res.source res.report)


checkCalls : K.VerifiedEnv -> Dict String Contract.Spec -> Refine.Source -> VerifyReport -> Result (List String) VerifyReport
checkCalls env specs source report =
    Refine.checkRefinements env specs source
        |> Result.map (\checks -> { report | checks = checks })


{-| Verifies an ordered list of `( label, source )` modules (e.g., pure `.elm`
modules followed by `.felm` modules that import them), threading both Eco's
`I.Interface` map, `FormElm.Kernel.VerifiedEnv`, and contracts across
module boundaries.
-}
verifySources :
    Pkg.Name
    -> Dict ModuleName.Raw I.Interface
    -> List ( String, String )
    -> Result (List String) (List VerifyReport)
verifySources pkg initialIfaces modules =
    let
        parse ( label, source ) acc =
            Result.map2 (::)
                (parseProject (defaultProject pkg) label source
                    |> Result.mapError (\err -> [ label ++ ": " ++ err ])
                )
                acc
    in
    List.foldr parse (Ok []) modules |> Result.andThen (verifyProject pkg initialIfaces)


verifyProject : Pkg.Name -> Dict ModuleName.Raw I.Interface -> List Input -> Result (List String) (List VerifyReport)
verifyProject pkg initialIfaces modules =
    let
        step ({ label } as input) accRes =
            accRes
                |> Result.andThen
                    (\st ->
                        verifySourceIn pkg st.ifaces st.scopes st.env st.refines input
                            |> Result.mapError (List.map (\e -> label ++ ": " ++ e))
                            |> Result.andThen
                                (\res ->
                                    if Dict.member res.report.moduleName st.ifaces then
                                        Err [ label ++ ": duplicate module '" ++ res.report.moduleName ++ "'" ]

                                    else
                                        Ok
                                            { ifaces = Dict.insert res.report.moduleName res.iface st.ifaces
                                            , scopes = Dict.insert res.report.moduleName res.scope st.scopes
                                            , env = res.report.env
                                            , refines = res.refines
                                            , reports = ( label, res.source, res.report ) :: st.reports
                                            }
                                )
                    )
    in
    List.foldl step
        (Result.map (\env -> { ifaces = initialIfaces, scopes = Dict.map Names.fromDependency initialIfaces, env = env, refines = Dict.empty, reports = [] }) initialize)
        modules
        |> Result.andThen
            (\st ->
                let
                    finish ( label, source, report ) acc =
                        Result.map2 (::)
                            (checkCalls st.env st.refines source report
                                |> Result.mapError (List.map (\err -> label ++ ": " ++ err))
                            )
                            acc
                in
                List.foldl finish (Ok []) st.reports
            )


type alias CheckedSource =
    { report : VerifyReport
    , source : Refine.Source
    , iface : I.Interface
    , scope : Names.Interface
    , refines : Dict String Contract.Spec
    }


verifySourceIn :
    Pkg.Name
    -> Dict ModuleName.Raw I.Interface
    -> Dict ModuleName.Raw Names.Interface
    -> K.VerifiedEnv
    -> Dict String Contract.Spec
    -> Input
    -> Result (List String) CheckedSource
verifySourceIn pkg ifaces scopes env0 refines0 input =
    let
        (Src.Module data) =
            input.modul

        imported =
            if String.endsWith ".elm" input.label then
                Dict.empty

            else
                Names.importedFamilies env0 (ModuleName.Canonical pkg (Src.getName input.modul)) scopes data.imports

        resolve =
            if Dict.isEmpty imported then
                Ok input

            else
                -- The header pass discovers imports before their indexed
                -- arities are known. Reuse the same source snapshot.
                FParse.parseWithFamilies imported input.source
                    |> Result.mapError FParse.errorToString
                    |> Result.andThen
                        (\parsed ->
                            if parsed.erasedElm == input.parsed.erasedElm then
                                Ok { input | parsed = parsed }

                            else
                                parseRuntime input.projectType parsed.erasedElm
                                    |> Result.map (\modul -> { input | parsed = parsed, modul = modul })
                        )
    in
    resolve
        |> Result.mapError List.singleton
        |> Result.andThen (verifyResolved pkg ifaces scopes env0 refines0)


verifyResolved :
    Pkg.Name
    -> Dict ModuleName.Raw I.Interface
    -> Dict ModuleName.Raw Names.Interface
    -> K.VerifiedEnv
    -> Dict String Contract.Spec
    -> Input
    -> Result (List String) CheckedSource
verifyResolved pkg ifaces scopes env0 refines0 { parsed, modul, projectType } =
    let
        (Src.Module data) =
            modul

        runtime =
            Erase.header scopes parsed.surface modul parsed.erasedElm
                |> Result.andThen
                    (\text ->
                        if text == parsed.erasedElm then
                            Ok ( text, modul )

                        else
                            parseRuntime projectType text |> Result.map (Tuple.pair text)
                    )
    in
    case runtime of
        Err err ->
            Err [ err ]

        Ok ( erasedElm, srcMod ) ->
            let
                codeSource =
                    Code.toSource erasedElm

                imports =
                    List.map Src.getImportName data.imports

                missing =
                    List.filter (\name -> not (Dict.member name ifaces)) imports
            in
            if not (List.isEmpty missing) then
                Err [ "Unresolved imports for " ++ Src.getName srcMod ++ ": " ++ String.join ", " missing ]

            else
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
                                        let
                                            (A.At _ exports) =
                                                data.exports

                                            self =
                                                Names.fromSource canMod (Dict.keys solvedAnns) parsed.surface exports

                                            names inProof =
                                                Elab.scoped (Names.scope inProof scopes data.imports self)
                                        in
                                        verifyCanonicalWith env0 refines0 (names False) (names True) (Src.getName srcMod) canMod solvedAnns nodeTypesDict parsed.surface
                                            |> Result.map (\( rep, nextRefines ) -> { report = { rep | imports = imports, erasedElm = erasedElm }, source = Refine.Source canMod solvedAnns nodeTypesDict rep.verifiedDefinitions, iface = iface, scope = self, refines = nextRefines })


type alias Input =
    { projectType : ParseModule.ProjectType
    , label : String
    , source : String
    , parsed : FParse.ParsedSource
    , modul : Src.Module
    }


defaultProject : Pkg.Name -> ParseModule.ProjectType
defaultProject pkg =
    if pkg == Pkg.dummyName then
        ParseModule.Application

    else
        ParseModule.Package pkg


parseElm : Pkg.Name -> String -> String -> Result String ( FParse.ParsedSource, Src.Module )
parseElm pkg label source =
    parseProject (defaultProject pkg) label source |> Result.map (\input -> ( input.parsed, input.modul ))


{-| Discover dependencies and verify them from one parsed source snapshot.
-}
parseProject : ParseModule.ProjectType -> String -> String -> Result String Input
parseProject projectType label source =
    FParse.parseFile label source
        |> Result.mapError FParse.errorToString
        |> Result.andThen
            (\parsed ->
                parseRuntime projectType parsed.erasedElm
                    |> Result.map (Input projectType label source parsed)
            )


parseRuntime : ParseModule.ProjectType -> String -> Result String Src.Module
parseRuntime projectType text =
    ParseModule.fromByteString projectType text
        |> Result.mapError (ParseError.toReport (Code.toSource text) >> renderEcoReport)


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
    let
        self =
            Names.fromSource canMod (Dict.keys annotations) surface (Src.Open [] [])

        ctx =
            Elab.scoped (Names.scope False Dict.empty [] self)
    in
    initialize
        |> Result.andThen (\env -> verifyCanonicalWith env Dict.empty ctx ctx modName canMod annotations nodeTypes surface)
        |> Result.andThen (\( rep, specs ) -> checkCalls rep.env specs (Refine.Source canMod annotations nodeTypes rep.verifiedDefinitions) rep)


verifyCanonicalWith :
    K.VerifiedEnv
    -> Dict String Contract.Spec
    -> Elab.ElabCtx
    -> Elab.ElabCtx
    -> String
    -> Can.Module
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> S.Module
    -> Result (List String) ( VerifyReport, Dict String Contract.Spec )
verifyCanonicalWith env0 refines0 ctx proofCtx modName ((Can.Module moduleData) as canMod) annotations nodeTypes surface =
    let
        value =
            Names.valueKey moduleData.name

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
                                        Elab.elabIndexedType env ctx
                                            { indSurf
                                                | name = Names.typeKey moduleData.name indSurf.name
                                                , ctors = List.map (\c -> { c | name = value c.name }) indSurf.ctors
                                            }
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
                -- The erased projection of an indexed declaration has fewer
                -- fields by design. Check it against that declaration once.
                bridgeRes =
                    Bridge.liftWithIndexed gadtNamesRev envWithGadts canMod annotations nodeTypes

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

                        S.RefineDecl contract ->
                            let
                                error message =
                                    { st | errs = ("refine " ++ contract.name ++ " " ++ message) :: st.errs }
                            in
                            case Contract.elaborate st.env ctx contract of
                                Err e ->
                                    error e

                                Ok spec ->
                                    if Dict.member spec.target st.refines then
                                        error ("Duplicate contract for " ++ Names.display spec.target ++ ".")

                                    else
                                        { st | refines = Dict.insert spec.target spec st.refines }

                        S.TheoremDecl { name, ty, proof } ->
                            let
                                checkStatement ( hidden, t ) =
                                    K.sortInCtx st.env [] t
                                        |> Result.andThen
                                            (\level ->
                                                if level == K.LProp then
                                                    Ok ( hidden, t )

                                                else
                                                    Err (K.TheoremMustBeProp name)
                                            )
                                        |> Result.mapError K.errorToString
                            in
                            case Elab.elabSignature st.env proofCtx Signature.Theorem ty |> Result.andThen checkStatement of
                                Err e ->
                                    { st | errs = ("theorem " ++ name ++ " type error: " ++ e) :: st.errs }

                                Ok ( hidden, coreTy ) ->
                                    let
                                        proofTermResult =
                                            case proof of
                                                S.TermProof sProof ->
                                                    Elab.elabTermWithExpected st.env proofCtx (Just coreTy) (S.SFunction hidden sProof)

                                                S.TacticProof tactics ->
                                                    Tactic.runInCtx st.env proofCtx coreTy (S.TIntro hidden :: tactics)
                                    in
                                    case proofTermResult of
                                        Err e ->
                                            { st | errs = ("theorem " ++ name ++ " proof error: " ++ e) :: st.errs }

                                        Ok coreProof ->
                                            case K.checkTheorem st.env (value name) coreTy coreProof of
                                                Ok nextEnv ->
                                                    { st | env = nextEnv, thms = name :: st.thms }

                                                Err kErr ->
                                                    { st | errs = ("theorem " ++ name ++ " kernel rejected: " ++ K.errorToString kErr) :: st.errs }

                        S.DepDefDecl { name, ty, body } ->
                            case Elab.elabSignature st.env ctx Signature.Function ty of
                                Err e ->
                                    { st | errs = ("def " ++ name ++ " type error: " ++ e) :: st.errs }

                                Ok ( hidden, coreTy ) ->
                                    case Elab.elabDefinition st.env ctx name coreTy (S.SFunction hidden body) of
                                        Err e ->
                                            { st | errs = ("def " ++ name ++ " body error: " ++ e) :: st.errs }

                                        Ok coreBody ->
                                            case K.checkDef st.env { name = value name, ty = coreTy, body = coreBody, transparent = True } of
                                                Ok nextEnv ->
                                                    { st | env = nextEnv, defs = name :: st.defs }

                                                Err kErr ->
                                                    { st | errs = ("def " ++ name ++ " kernel rejected: " ++ K.errorToString kErr) :: st.errs }

                        _ ->
                            st

                stepResult =
                    List.foldl stepDecl
                        { env = bridgeRes.env, refines = refines0, thms = [], defs = [], errs = [] }
                        surface.decls

                finalEnv =
                    stepResult.env

                refineSpecs =
                    stepResult.refines

                verifiedThmsRev =
                    stepResult.thms

                declErrors =
                    stepResult.errs

                localSpecs =
                    Dict.diff refineSpecs refines0 |> Dict.values

                allErrors =
                    List.reverse declErrors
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

                    effectIssues =
                        case moduleData.effects of
                            Can.NoEffects ->
                                []

                            Can.Ports ports ->
                                List.map (\n -> ( n, "external port" )) (Dict.keys ports)

                            Can.Manager _ _ _ _ ->
                                [ ( modName, "effect manager" ) ]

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
                      , home = moduleData.name
                      , erasedElm = ""
                      , recordConstructors =
                            Dict.keys moduleData.aliases
                                |> List.filter (\n -> K.lookupDef (value n) bridgeRes.env /= Nothing)
                      , certifiedDefs = certified
                      , imports = []
                      , verifiedDefinitions = List.reverse stepResult.defs
                      , uncertifiedDefs = uncertified ++ effectIssues
                      , verifiedTheorems = List.reverse verifiedThmsRev
                      , verifiedInductives = List.reverse gadtNamesRev
                      , checkedRefinements = List.map .name localSpecs
                      , contracts = localSpecs
                      , checks = []
                      , env = finalEnv
                      }
                    , refineSpecs
                    )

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
import FormElm.BuiltinSources as Builtins
import FormElm.Contract as Contract
import FormElm.Elab as Elab
import FormElm.Erase as Erase
import FormElm.Fibre as Fibre
import FormElm.Interfaces as Interfaces
import FormElm.Joint as Joint
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term as Term
import FormElm.Linear as Linear
import FormElm.Names as Names
import FormElm.Parse as FParse
import FormElm.Refine as Refine
import FormElm.Runtime as Runtime
import FormElm.Schedule as Schedule
import FormElm.Signature as Signature
import FormElm.Search as Search
import FormElm.Surface as S
import FormElm.Tactic as Tactic
import Set


type alias VerifyReport =
    { moduleName : String
    , home : ModuleName.Canonical
    , recordConstructors : List String
    , erasedElm : String
    , certifiedDefs : List String
    , uncertifiedDefs : List ( String, String )
    , imports : List String
    , verifiedDefinitions : List String
    , adapters : List Fibre.Adapter
    , logicalDefinitions : List ( String, String )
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
            List.map
                (\name ->
                    case List.filter (Tuple.first >> (==) name) rep.logicalDefinitions |> List.head of
                        Just ( _, reason ) ->
                            "  [OK] def " ++ name ++ "  (proof only) " ++ reason

                        Nothing ->
                            "  [OK] def " ++ name ++ "  (kernel verified)"
                )
                rep.verifiedDefinitions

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


{-| Check the same Elm source as the compiler proofs in a separate
package. Neither the caller's interfaces nor its definition of a module
named FormElm.Integer can supply the meaning of a host operation.
-}
initialize : List ModuleName.Canonical -> Dict String I.Interface -> Result (List String) ( K.VerifiedEnv, Dict String I.Interface )
initialize local requested =
    let
        home =
            ( "formelm", "standard" )

        install source ( env, library ) =
            parseRuntime ParseModule.Application source
                |> Result.mapError List.singleton
                |> Result.andThen (solve home (Dict.union library Interfaces.coreIfaces) source)
                |> Result.andThen
                    (\solved ->
                        let
                            result =
                                Bridge.liftModel env solved.canonical solved.annotations solved.nodeTypes

                            problem ( name, status ) =
                                case status of
                                    Bridge.CertifiedTotal ->
                                        Nothing

                                    Bridge.Uncertified _ ->
                                        Just ("The standard definition '" ++ name ++ "' failed verification. " ++ Bridge.certificationToString status)
                        in
                        case List.filterMap problem (Dict.toList result.certifications) of
                            [] ->
                                let
                                    (Can.Module data) =
                                        solved.canonical

                                    (ModuleName.Canonical _ name) =
                                        data.name
                                in
                                Ok ( result.env, Dict.insert name solved.iface library )

                            errors ->
                                Err errors
                    )

        start =
            K.initEnv
                |> Result.mapError (\e -> [ "FormElm kernel initialization failed: " ++ K.errorToString e ])
                |> Result.map (\env -> ( env, Dict.empty ))

        finish ( env, library ) =
            let
                conflicts (ModuleName.Canonical package name) =
                    package == home && (name == "LinearProofs" || Dict.member name library)

                dependency name (I.Interface iface) =
                    conflicts (ModuleName.Canonical iface.home name)
            in
            if List.any conflicts local then
                Err [ "A local module named formelm/standard shadows a checked library module." ]

            else if requested == Interfaces.coreIfaces then
                Ok ( env, Interfaces.standalone library )

            else if Dict.isEmpty (Dict.filter dependency requested) then
                Ok ( env, requested )

            else
                Err [ "A dependency named formelm/standard shadows a checked library module." ]
    in
    List.foldl (\source acc -> Result.andThen (install source) acc) start Builtins.all
        |> Result.andThen finish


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
                initialize [ ModuleName.Canonical pkg (Src.getName input.modul) ] ifaces
                    |> Result.andThen (\( env, available ) -> verifySourceIn pkg available (Dict.map Names.fromDependency available) env Dict.empty input)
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
        (Result.map (\( env, available ) -> { ifaces = available, scopes = Dict.map Names.fromDependency available, env = env, refines = Dict.empty, reports = [] }) (initialize (List.map (.modul >> Src.getName >> ModuleName.Canonical pkg) modules) initialIfaces))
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
        |> Result.andThen
            (\resolved ->
                withArithmetic resolved.parsed.surface env0
                    (\env -> verifyResolved pkg ifaces scopes env refines0 resolved)
            )


{-| A private proof library costs nothing on the ordinary Elm path.
Try the module with the proofs already in scope first, which also
covers Nat and projects checking LinearProofs itself. On a failed
arithmetic request, install the checked companion once and retry from
the original environment. No facts from the failed pass are retained.
-}
withArithmetic :
    S.Module
    -> K.VerifiedEnv
    -> (K.VerifiedEnv -> Result (List String) a)
    -> Result (List String) a
withArithmetic surface env check =
    let
        script body =
            case body of
                S.TacticProof tactics ->
                    List.any requests tactics

                S.TermProof _ ->
                    False

        requests tactic =
            case tactic of
                S.TAuto ->
                    True

                S.TOmega ->
                    True

                S.TAt _ inner ->
                    requests inner

                S.TLet _ _ proof ->
                    script proof

                S.TInduction _ arms ->
                    List.isEmpty arms || List.any (.tactics >> List.any requests) arms

                S.TCases _ _ arms ->
                    List.any (.tactics >> List.any requests) arms

                S.TSplit arms ->
                    List.any (.tactics >> List.any requests) arms

                _ ->
                    False

        uses decl =
            case decl of
                S.TheoremDecl t ->
                    script t.proof

                _ ->
                    False

        library () =
            parseProject ParseModule.Application "LinearProofs.felm" Builtins.linear
                |> Result.mapError List.singleton
                |> Result.andThen
                    (verifyResolved ( "formelm", "standard" ) Interfaces.coreIfaces
                        (Dict.map Names.fromDependency Interfaces.coreIfaces)
                        env
                        Dict.empty
                    )
                |> Result.map (.report >> .env)
    in
    case check env of
        Err errors ->
            if List.any uses surface.decls && K.lookupTheorem Linear.standardAssociate env == Nothing then
                library () |> Result.andThen check

            else
                Err errors

        success ->
            success


verifyResolved :
    Pkg.Name
    -> Dict ModuleName.Raw I.Interface
    -> Dict ModuleName.Raw Names.Interface
    -> K.VerifiedEnv
    -> Dict String Contract.Spec
    -> Input
    -> Result (List String) CheckedSource
verifyResolved pkg ifaces scopes env0 refines0 { parsed, modul, projectType, proofFuel, searchSteps } =
    let
        (Src.Module data) =
            modul

        imports =
            List.map Src.getImportName data.imports

        (A.At _ exports) =
            data.exports

        definitions =
            Schedule.names parsed.surface

        parse emitted extra =
            Erase.header scopes emitted parsed.surface modul parsed.erasedElm
                |> Result.andThen
                    (\header ->
                        let
                            text =
                                header ++ extra
                        in
                        if text == parsed.erasedElm then
                            Ok ( text, modul )

                        else
                            parseRuntime projectType text |> Result.map (Tuple.pair text)
                    )
                |> Result.mapError List.singleton

        discover ( text, src ) =
            if List.isEmpty definitions || List.isEmpty data.values then
                Ok Schedule.empty

            else
                ReportingResult.run (Canonicalize.references pkg ifaces definitions src)
                    |> Result.mapError (canonicalErrors (Code.toSource text))
                    |> Result.map (Schedule.fromReferences definitions)

        -- A pass that omits callers can only produce checked definitions
        -- for the next pass. Only a solved, complete module can escape.
        check graph emitted ( text, src ) =
            let
                delayed =
                    Schedule.pending graph emitted
            in
            solve pkg ifaces text (Schedule.defer delayed src)
                |> Result.andThen (verifyPass graph emitted delayed)

        verifyPass graph emitted delayed base =
            let
                projected =
                    Set.fromList emitted

                canonical =
                    if Set.isEmpty projected then
                        base.canonical

                    else
                        Bridge.select (\n -> not (Set.member n projected)) base.canonical

                annotations =
                    Set.foldl Dict.remove base.annotations projected

                self =
                    Names.fromSource canonical (Dict.keys annotations) parsed.surface exports

                names inProof =
                    let
                        context =
                            Elab.scoped (Names.scope inProof scopes data.imports self)
                    in
                    { context | proofFuel = proofFuel, searchSteps = searchSteps, decisionBudget = proofFuel }

                finish pass =
                    let
                        projection =
                            if List.isEmpty pass.report.verifiedDefinitions then
                                Runtime.Projection [] [] [] ""

                            else
                                Runtime.project pass.report.env (names False) self scopes pass.report.verifiedDefinitions

                        more =
                            List.filter (\n -> not (Set.member n projected)) projection.emitted

                        next =
                            parse projection.emitted projection.source

                        commit output ( report, nextRefines ) =
                            { report =
                                { report
                                    | imports = imports
                                    , erasedElm = output.text
                                    , adapters = List.reverse projection.adapters
                                    , logicalDefinitions = projection.logical
                                }
                            , source = Refine.Source canonical annotations base.nodeTypes report.verifiedDefinitions
                            , iface = output.iface
                            , scope = { self | proofOnly = Set.diff self.proofOnly (Set.fromList projection.emitted) }
                            , refines = nextRefines
                            }
                    in
                    if not (List.isEmpty more) && not (Set.isEmpty (Schedule.callers graph)) then
                        if List.all (\n -> List.member n projection.emitted) emitted then
                            next |> Result.andThen (check graph projection.emitted)

                        else
                            Err [ "The executable dependencies changed while checking this module." ]

                    else if not (List.isEmpty pass.errors) then
                        Err pass.errors

                    else if not (Set.isEmpty delayed) then
                        Err
                            [ "Cannot compile " ++ String.join ", " (Set.toList delayed)
                                ++ ". A required definition is proof only. "
                                ++ String.join " " (List.map (\( n, reason ) -> n ++ ": " ++ reason) projection.logical)
                            ]

                    else if List.isEmpty emitted && List.isEmpty more then
                        complete pass |> Result.map (commit base)

                    else if List.isEmpty more then
                        next
                            |> Result.andThen
                                (\( actual, _ ) ->
                                    if actual == base.text then
                                        complete pass |> Result.map (commit base)

                                    else
                                        Err [ "The checked equations and their runtime projection disagree." ]
                                )

                    else
                        next
                            |> Result.andThen (\( actual, runtime ) -> solve pkg ifaces actual runtime)
                            |> Result.andThen (\output -> complete pass |> Result.map (commit output))
            in
            verifyCanonicalWith graph (K.withProofFuel proofFuel env0) refines0 (names False) (names True) (Src.getName modul)
                canonical annotations base.nodeTypes parsed.surface
                |> Result.andThen finish
    in
    case List.filter (\name -> not (Dict.member name ifaces)) imports of
        [] ->
            parse [] "" |> Result.andThen (\base -> discover base |> Result.andThen (\graph -> check graph [] base))

        missing ->
            Err [ "Unresolved imports for " ++ Src.getName modul ++ ": " ++ String.join ", " missing ]


type alias Solved =
    { text : String
    , canonical : Can.Module
    , annotations : Dict Name (Can.Annotation Name)
    , nodeTypes : Dict Int (Can.Type Name)
    , iface : I.Interface
    }


canonicalErrors : Code.Source -> OneOrMore.OneOrMore CanError.Error -> List String
canonicalErrors codeSource canErrs =
    let
        (NE.Nonempty firstErr restErrs) =
            OneOrMore.destruct NE.Nonempty canErrs
    in
    List.map (\e -> renderEcoReport (CanError.toReport codeSource e)) (firstErr :: restErrs)


solve : Pkg.Name -> Dict ModuleName.Raw I.Interface -> String -> Src.Module -> Result (List String) Solved
solve pkg ifaces erasedElm srcMod =
    let
        codeSource =
            Code.toSource erasedElm
    in
    case ReportingResult.run (Canonicalize.canonicalize pkg ifaces srcMod) of
        Err canErrs ->
            Err (canonicalErrors codeSource canErrs)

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
                            Ok (Solved erasedElm canMod solvedAnns nodeTypesDict iface)


type alias Input =
    { proofFuel : Int
    , searchSteps : Int
    , projectType : ParseModule.ProjectType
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
                    |> Result.map (Input K.defaultFuel Search.defaultSteps projectType label source parsed)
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
    initialize [ self.home ] Dict.empty
        |> Result.andThen
            (\( initial, _ ) ->
                withArithmetic surface initial
                    (\env -> verifyCanonicalWith Schedule.empty env Dict.empty ctx ctx modName canMod annotations nodeTypes surface |> Result.andThen complete)
            )
        |> Result.andThen (\( rep, specs ) -> checkCalls rep.env specs (Refine.Source canMod annotations nodeTypes rep.verifiedDefinitions) rep)


type alias Pass =
    { report : VerifyReport
    , refines : Dict String Contract.Spec
    , errors : List String
    }


complete : Pass -> Result (List String) ( VerifyReport, Dict String Contract.Spec )
complete result =
    if List.isEmpty result.errors then
        Ok ( result.report, result.refines )

    else
        Err result.errors


verifyCanonicalWith :
    Schedule.Graph
    -> K.VerifiedEnv
    -> Dict String Contract.Spec
    -> Elab.ElabCtx
    -> Elab.ElabCtx
    -> String
    -> Can.Module
    -> Dict Name (Can.Annotation Name)
    -> Dict Int (Can.Type Name)
    -> S.Module
    -> Result (List String) Pass
verifyCanonicalWith graph env0 refines0 ctx proofCtx modName ((Can.Module moduleData) as canMod) annotations nodeTypes surface =
    let
        value =
            Names.valueKey moduleData.name

        -- Retain indexed fields when forming the dependency groups.
        -- Their erased projections can omit edges between families.
        indexedResult =
            List.foldr
                (\decl accRes ->
                    case decl of
                        S.IndexedTypeDecl indSurf ->
                            accRes
                                |> Result.andThen
                                    (\rest ->
                                        Elab.elabIndexedType env0 ctx
                                            { indSurf
                                                | name = Names.typeKey moduleData.name indSurf.name
                                                , ctors = List.map (\c -> { c | name = value c.name }) indSurf.ctors
                                            }
                                            |> Result.map (\checked -> ( indSurf.name, checked ) :: rest)
                                    )

                        _ ->
                            accRes
                )
                (Ok [])
                surface.decls
    in
    case indexedResult of
        Err err ->
            Err [ err ]

        Ok indexed ->
            let
                gadtNamesRev =
                    List.reverse (List.map Tuple.first indexed)

                -- The erased projection of an indexed declaration has fewer
                -- fields by design. Check it against that declaration once.
                clients =
                    Set.intersect (Schedule.callers graph) (Set.fromList (Dict.keys annotations))

                bridgeRes =
                    Bridge.liftWithIndexed indexed env0
                        (if Set.isEmpty clients then
                            canMod

                         else
                            Bridge.select (\n -> not (Set.member n clients)) canMod
                        )
                        annotations nodeTypes

                register name env st =
                    let
                        available =
                            name :: st.defs

                        ready =
                            Set.diff st.waiting (Schedule.pending graph available)

                        next =
                            Bridge.liftSelected ready canMod annotations nodeTypes (Bridge.BridgeResult env st.certs)
                    in
                    { st
                        | env = next.env
                        , certs = next.certifications
                        , waiting = Set.diff st.waiting ready
                        , defs = available
                    }

                -- 3. Check `total` enforcement assertions, `refine` specs, and `theorem` proofs
                stepDecl decl st =
                    case decl of
                        S.TotalDecl { name } ->
                            case Dict.get name st.certs of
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
                                theoremCtx =
                                    Elab.withLevels ty proofCtx

                                checkStatement ( hidden, t ) =
                                    K.sortInCtx st.env [] t
                                        |> Result.andThen
                                            (\level ->
                                                if level == Term.LProp then
                                                    Ok ( hidden, t )

                                                else
                                                    Err (TheoremMustBeProp name)
                                            )
                                        |> Result.mapError K.errorToString
                            in
                            case Elab.elabSignature st.env theoremCtx Signature.Theorem ty |> Result.andThen checkStatement of
                                Err e ->
                                    { st | errs = ("theorem " ++ name ++ " type error: " ++ e) :: st.errs }

                                Ok ( hidden, coreTy ) ->
                                    let
                                        proofTermResult =
                                            case proof of
                                                S.TermProof sProof ->
                                                    Elab.elabTermWithExpected st.env theoremCtx (Just coreTy) (S.SFunction hidden sProof)

                                                S.TacticProof tactics ->
                                                    Tactic.runInCtx st.env theoremCtx coreTy (S.TIntro hidden :: tactics)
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
                            case Elab.checkDefinition st.env ctx (value name) name ty body of
                                Ok nextEnv ->
                                    register name nextEnv st

                                Err message ->
                                    { st | errs = ("def " ++ name ++ " " ++ message) :: st.errs }

                        _ ->
                            st

                assertion decl =
                    case decl of
                        S.TotalDecl _ ->
                            True

                        S.RefineDecl _ ->
                            True

                        _ ->
                            False

                ( assertions, definitions ) =
                    List.partition assertion surface.decls

                checkDeclarations pending st =
                    case pending of
                        [] ->
                            st

                        decl :: more ->
                            case Joint.select st.env proofCtx pending of
                                Nothing ->
                                    checkDeclarations more (stepDecl decl st)

                                Just group ->
                                    let
                                        next =
                                            case Joint.check value st.env proofCtx group of
                                                Ok checked ->
                                                    { st | env = checked, thms = List.reverse group.names ++ st.thms }

                                                Err err ->
                                                    { st | errs = err :: st.errs }
                                    in
                                    checkDeclarations (List.drop (List.length group.names) pending) next

                stepResult =
                    checkDeclarations (definitions ++ assertions)
                        { env = bridgeRes.env
                        , certs = bridgeRes.certifications
                        , waiting = clients
                        , refines = refines0
                        , thms = []
                        , defs = []
                        , errs = []
                        }

                finalEnv =
                    stepResult.env

                refineSpecs =
                    stepResult.refines

                verifiedThmsRev =
                    stepResult.thms

                projectionError name =
                    case Dict.get name bridgeRes.certifications of
                        Just (Bridge.Uncertified problem) ->
                            Just (Bridge.certificationToString (Bridge.Uncertified problem))

                        _ ->
                            case K.lookupInd (Names.typeKey moduleData.name name) bridgeRes.env of
                                Just _ ->
                                    Nothing

                                Nothing ->
                                    Just ("Missing Elm projection of indexed family '" ++ name ++ "'.")

                declErrors =
                    if Set.isEmpty stepResult.waiting || not (List.isEmpty stepResult.errs) then
                        stepResult.errs ++ List.filterMap projectionError gadtNamesRev

                    else
                        [ "Unresolved dependencies for " ++ String.join ", " (Set.toList stepResult.waiting) ]

                localSpecs =
                    Dict.diff refineSpecs refines0 |> Dict.values

                allErrors =
                    List.reverse declErrors
                certified =
                    Dict.toList stepResult.certs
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
                    Dict.toList stepResult.certs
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
                (Pass { moduleName = modName
                  , home = moduleData.name
                  , erasedElm = ""
                  , recordConstructors =
                        Dict.keys moduleData.aliases
                            |> List.filter (\n -> K.lookupDef (value n) bridgeRes.env /= Nothing)
                  , certifiedDefs = certified
                  , imports = []
                  , verifiedDefinitions = List.reverse stepResult.defs
                  , adapters = []
                  , logicalDefinitions = []
                  , uncertifiedDefs = uncertified ++ effectIssues
                  , verifiedTheorems = List.reverse verifiedThmsRev
                  , verifiedInductives = List.reverse gadtNamesRev
                  , checkedRefinements = List.map .name localSpecs
                  , contracts = localSpecs
                  , checks = []
                  , env = finalEnv
                  }
                refineSpecs
                allErrors
                )

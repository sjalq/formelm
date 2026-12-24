module FormElm.Certificate exposing (evidence, export)

{-| Serialize only accepted declarations, in insertion order. Local references
are de Bruijn indices, so the encoding omits binder names. Global references
are strings. Every other term is a tagged array with a fixed arity. A
consumer can reconstruct all types without the parser or tactic engine.
-}

import Compiler.Elm.ModuleName as ModuleName
import Compiler.Json.Encode as E
import Dict
import FormElm.Contract as Contract
import FormElm.Fibre as Fibre
import FormElm.Kernel as K
import FormElm.Kernel.Term as Term
import FormElm.Names as Names
import FormElm.Portable as Portable
import FormElm.Sort as Sorts
import FormElm.Verify exposing (VerifyReport)


evidence : List VerifyReport -> String
evidence reports =
    let
        logical report =
            E.object
                [ ( "module", E.string report.moduleName )
                , ( "definitions", E.list (\( n, reason ) -> E.array [ E.string n, E.string reason ]) report.logicalDefinitions )
                ]
    in
    E.encodeUgly
        (E.object
            (( "proofOnly", E.list logical (List.filter (.logicalDefinitions >> List.isEmpty >> not) reports) )
                :: header reports
            )
        )


export : List VerifyReport -> String
export reports =
    let
        history =
            case List.reverse reports of
                last :: _ ->
                    K.declarations last.env

                [] ->
                    []

        -- List.map keeps a block of foldr frames live while encoding
        -- each proof. Give a deep term the full stack and restore the
        -- original declaration order before writing the array.
        encoded =
            List.foldl (\entry acc -> declaration entry :: acc) [] history
                |> List.reverse
    in
    E.object (header reports ++ [ ( "declarations", E.array encoded ) ])
        |> E.encodeUgly


header : List VerifyReport -> List ( String, E.Value )
header reports =
    [ ( "format", E.string "formelm-core-v13" )
    , ( "integerRange", E.array [ E.int -Portable.limit, E.int Portable.limit ] )
    , ( "modules", E.list moduleReport reports )
    ]


moduleReport : VerifyReport -> E.Value
moduleReport report =
    let
        statements =
            Dict.fromList (K.listTheorems report.env)

        theorem name =
            E.object
                [ ( "name", E.string name )
                , ( "type", Dict.get (Names.valueKey report.home name) statements |> Maybe.map term |> Maybe.withDefault E.null )
                ]
    in
    E.object
        [ ( "name", E.string report.moduleName )
        , ( "identity", E.string (ModuleName.toComparableCanonical report.home) )
        , ( "recordConstructors", E.list E.string report.recordConstructors )
        , ( "imports", E.list E.string report.imports )
        , ( "certified", E.list E.string report.certifiedDefs )
        , ( "uncertified", E.list (\( n, reason ) -> E.array [ E.string n, E.string reason ]) report.uncertifiedDefs )
        , ( "indexed", E.list E.string report.verifiedInductives )
        , ( "definitions", E.list E.string report.verifiedDefinitions )
        , ( "logical", E.list (Tuple.first >> E.string) report.logicalDefinitions )
        , ( "adapters", E.list adapter report.adapters )
        , ( "theorems", E.list theorem report.verifiedTheorems )
        , ( "refinements", E.list (.target >> E.string) report.contracts )
        , ( "contracts", E.list contract report.contracts )
        , ( "checks", E.list callProof report.checks )
        , ( "assumptions"
          , E.list E.string
                (if K.usesQuotient report.env then
                    [ "quotient" ]

                 else
                    []
                )
          )
        , ( "through", E.int (List.length (K.declarations report.env)) )
        ]


adapter : Fibre.Adapter -> E.Value
adapter a =
    E.object
        [ ( "target", E.string a.target )
        , ( "type", term a.ty )
        , ( "via", term a.via )
        , ( "result", term a.result )
        ]


contract : Contract.Spec -> E.Value
contract spec =
    E.object
        [ ( "target", E.string spec.target )
        , ( "type", term spec.signature )
        , ( "parameters", telescope spec.parameters )
        , ( "goal", term spec.goal )
        ]


callProof : Contract.Proof -> E.Value
callProof check =
    E.object
        [ ( "caller", E.string check.caller )
        , ( "target", E.string check.target )
        , ( "line", E.int check.line )
        , ( "context", telescope check.context )
        , ( "arguments", E.list term check.arguments )
        , ( "body", term check.body )
        ]


inductive : K.IndDecl -> List E.Value -> E.Value
inductive d suffix =
    node "ind"
        ([ E.string d.name
         , telescope d.params
         , telescope d.indices
         , level d.resultLevel
         , E.list (\c -> E.array [ E.string c.name, telescope c.args, E.list term c.indexArgs ]) d.ctors
         ]
            ++ suffix
        )


declaration : K.Declaration -> E.Value
declaration decl =
    case decl of
        K.Inductive d ->
            inductive d []

        K.Mutual names d ->
            inductive d [ E.list E.string names ]

        K.Opaque d ->
            node "opaque" [ E.string d.name, telescope d.params, level d.resultLevel ]

        K.Definition d ->
            node "def" [ E.string d.name, term d.ty, term d.body, E.bool d.transparent ]

        K.RecursiveDefinition block d ->
            node "def"
                [ E.string d.name
                , term d.ty
                , term d.body
                , E.bool d.transparent
                , descent block
                ]

        K.Theorem name ty proof ->
            node "theorem" [ E.string name, term ty, term proof ]

        K.JointTheorem block name ty proof ->
            node "theorem" [ E.string name, term ty, term proof, descent block ]


descent : List ( String, List Int ) -> E.Value
descent =
    E.list (\( name, positions ) -> E.array [ E.string name, E.list E.int positions ])


telescope : List ( Term.Quantity, String, Term.Term ) -> E.Value
telescope =
    E.list (\( q, _, t ) -> E.array [ quantity q, term t ])


quantity : Term.Quantity -> E.Value
quantity q =
    case q of
        Term.QZero ->
            E.int 0

        Term.QOne ->
            E.int 1

        Term.QMany ->
            E.string "many"


level : Term.Level -> E.Value
level l =
    case l of
        Term.LProp ->
            E.string "Prop"

        Term.LType n ->
            E.int n

        Term.LSymbolic _ ->
            E.string (Sorts.encode l)


node : String -> List E.Value -> E.Value
node tag args =
    E.array (E.string tag :: args)


term : Term.Term -> E.Value
term t =
    case t of
        Term.Var i ->
            E.int i

        Term.Global name ->
            E.string name

        Term.Sort l ->
            node "sort" [ level l ]

        Term.Pi q _ dom cod ->
            node "pi" [ quantity q, term dom, term cod ]

        Term.Lam q _ dom body ->
            node "lam" [ quantity q, term dom, term body ]

        Term.App fn arg ->
            node "app" [ term fn, term arg ]

        Term.Let _ ty value body ->
            node "let" [ term ty, term value, term body ]

        Term.Rec r ->
            node "rec"
                [ E.string r.indName
                , level r.motiveLevel
                , E.list term r.params
                , term r.motive
                , E.list term r.minors
                , E.list term r.indices
                , term r.major
                ]

        Term.QuotType a r ->
            node "quot" (List.map term [ a, r ])

        Term.QuotMk a r x ->
            node "quotMk" (List.map term [ a, r, x ])

        Term.QuotLift a r b f h q ->
            node "quotLift" (List.map term [ a, r, b, f, h, q ])

        Term.QuotSound a r x y h ->
            node "quotSound" (List.map term [ a, r, x, y, h ])

module FormElm.Report exposing
    ( Diagnostic
    , classifyError
    , toDoc
    , renderAllToDoc
    , encodeDiagnosticsJson
    )

{-| Elm-native pretty error reporting for FormElm diagnostics.

Uses Eco's own `Compiler.Reporting.Doc` combinators to render FormElm parse,
proof, tactic, hole, kernel, totality, and refinement diagnostics in the exact
visual language of Elm (colored header bar, line-numbered source snippet,
underlined target line, plain-English explanation, and friendly `Hint:`).

Also encodes structured JSON diagnostics for `--report=json` and the Zed LSP.
-}

import Compiler.Json.Encode as E
import Compiler.Reporting.Doc as D
import FormElm.Hole as Hole


type alias Diagnostic =
    { path : String
    , title : String
    , line : Int
    , column : Int
    , severity : String
    , message : String
    , hint : Maybe String
    , site : Maybe Hole.Site
    }


{-| Parses a FormElm verification error string (paired with its source text)
into a structured `Diagnostic` with exact 1-based line number, Elm-style title,
severity (`"error"` or `"info"` for `?hole`), and actionable hint.
-}
classifyError : (String -> Bool) -> String -> String -> String -> Diagnostic
classifyError accepts path source rawMsg =
    let
        -- Strip leading "<path>: " prefix if present
        msg =
            if String.startsWith (path ++ ": ") rawMsg then
                String.dropLeft (String.length path + 2) rawMsg

            else
                rawMsg

        ( title, severity, hint ) =
            if String.startsWith "ELM " msg then
                let
                    elmTitle =
                        String.dropLeft 4 msg
                            |> String.split " (line "
                            |> List.head
                            |> Maybe.withDefault "ELM ERROR"
                in
                ( elmTitle, "error", Nothing )

            else if site /= Nothing then
                ( "FORMELM PROOF HOLE"
                , "info"
                , case Maybe.andThen (\hole -> Maybe.map (Tuple.pair hole.token) hole.suggestion) site of
                    Just ( token, text ) ->
                        Just ("Replace " ++ token ++ " with `" ++ text ++ "`. The edited project checked.")

                    Nothing ->
                        Just "Use the facts above to fill this hole. The file still needs a proof."
                )

            else if String.startsWith "FormElm parse error" msg then
                ( "FORMELM SYNTAX ERROR"
                , "error"
                , Just "Put the signature above the equation. For example, write `keep : (1 x : Bool) -> Bool` and then `keep x = x` on the next line."
                )

            else if String.startsWith "FormElm totality error" msg then
                ( "TOTALITY CHECK FAILED"
                , "error"
                , Just "Functions marked `total` must terminate structurally and avoid unsupported constructs (`Debug.todo`, mutual recursion, or non-positive types)."
                )

            else if String.startsWith "refine " msg then
                ( "INVALID REFINEMENT CONTRACT"
                , "error"
                , Just "Match the original Elm signature. Use its named arguments in a Bool or a proposition after `requires`."
                )

            else if String.startsWith "FormElm refinement error" msg then
                ( "REFINEMENT CONTRACT VIOLATION"
                , "error"
                , Just "Supply all arguments. A `case` or `if` branch can establish the precondition before you call the function."
                )

            else if String.contains "erased (0-quantity)" msg then
                ( "ERASED ARGUMENT"
                , "error"
                , Just "An argument marked 0 disappears at runtime. Use it in a type or proof, or remove the 0 if the program needs its value."
                )

            else if String.contains "linear (1-quantity)" msg then
                ( "LINEARITY ERROR"
                , "error"
                , Just "Use each argument marked 1 exactly once on every path. A function that accepts it must also use it exactly once."
                )

            else if String.startsWith "def " msg && String.contains "body error" msg then
                ( "DEFINITION ERROR"
                , "error"
                , Just "Check the equation against its signature. Use a name for each argument or put ?goal where the result belongs."
                )

            else if String.contains "kernel rejected" msg || String.contains "KernelError:" msg then
                ( "PROOF VERIFICATION FAILED"
                , "error"
                , Just "The proof term did not check against the theorem's type in the trusted kernel. Inspect the goal with `?goal`, or try `decide`, `omega`, `simp`, or `cases <var>`."
                )

            else if String.contains "proof error:" msg then
                ( "TACTIC PROOF ERROR"
                , "error"
                , Just "Inspect the remaining goal by placing `?goal` at the failing step, or try `decide` / `omega` / `simp`."
                )

            else if String.contains "type error:" msg then
                ( "THEOREM TYPE ERROR"
                , "error"
                , Just "Check that every type, constructor, and function referenced in the theorem statement is imported and certified total."
                )

            else
                ( "FORMELM VERIFICATION ERROR"
                , "error"
                , Nothing
                )

        lineNum =
            locateErrorLine source msg

        site =
            Hole.inspect accepts source lineNum msg
    in
    { path = path
    , title = title
    , line = Maybe.map .line site |> Maybe.withDefault lineNum
    , column = Maybe.map .column site |> Maybe.withDefault 1
    , site = site
    , severity = severity
    , message = msg
    , hint = hint
    }


{-| Locates the 1-based line number in `source` corresponding to `msg`. -}
locateErrorLine : String -> String -> Int
locateErrorLine source msg =
    let
        position =
            if String.contains "Hole ?" msg then
                Hole.lineSuffix msg

            else
                extractParenLineNumber msg
    in
    case position of
        Just n ->
            n

        Nothing ->
            case extractDeclTarget msg of
                Just ( kw, name ) ->
                    findDeclLine source kw name |> Maybe.withDefault 1

                Nothing ->
                    1


extractParenLineNumber : String -> Maybe Int
extractParenLineNumber msg =
    case String.indexes "(line " msg of
        idx :: _ ->
            let
                after =
                    String.dropLeft (idx + 6) msg
            in
            case String.split ")" after of
                numStr :: _ ->
                    String.toInt (String.trim numStr)

                _ ->
                    Nothing

        [] ->
            Nothing


extractDeclTarget : String -> Maybe ( String, String )
extractDeclTarget msg =
    let
        words =
            String.words msg
    in
    case words of
        "theorem" :: name :: _ ->
            Just ( "theorem", name )

        "def" :: name :: _ ->
            Just ( "def", name )

        "refine" :: name :: _ ->
            Just ( "refine", name )

        _ ->
            -- Check for `'fnName'` in totality / refinement errors
            case String.split "'" msg of
                _ :: name :: _ ->
                    Just ( "any", name )

                _ ->
                    Nothing


findDeclLine : String -> String -> String -> Maybe Int
findDeclLine source kw name =
    let
        indexed =
            String.lines source
                |> List.indexedMap (\i l -> ( i + 1, l ))

        matches ( _, line ) =
            let
                trimmed =
                    String.trimLeft line
            in
            if kw == "refine" then
                String.startsWith ("refine " ++ name) line
                    || (String.contains "." name && (String.startsWith (name ++ " ") line || String.startsWith (name ++ ":") line))

            else if kw == "any" || kw == "def" then
                String.startsWith ("def " ++ name ++ " ") line
                    || String.startsWith ("def " ++ name ++ ":") line
                    || String.startsWith ("total " ++ name) line
                    || String.startsWith (name ++ " ") line
                    || String.startsWith (name ++ ":") line

            else
                String.startsWith (kw ++ " " ++ name) trimmed
    in
    indexed
        |> List.filter matches
        |> List.head
        |> Maybe.map Tuple.first


{-| Renders a single `Diagnostic` as an Elm-style colored `Compiler.Reporting.Doc`. -}
toDoc : String -> Diagnostic -> D.Doc
toDoc source diag =
    let
        headerColor =
            if diag.severity == "info" then
                D.dullcyan

            else
                D.dullcyan

        accentColor =
            if diag.severity == "info" then
                D.cyan

            else
                D.dullred

        barWidth =
            max 4 (76 - String.length diag.title - String.length diag.path)

        header =
            headerColor
                (D.fromChars
                    ("-- "
                        ++ diag.title
                        ++ " "
                        ++ String.repeat barWidth "-"
                        ++ " "
                        ++ diag.path
                    )
                )

        snippetDoc =
            renderSnippet accentColor source diag.line diag.site

        msgLines =
            String.lines diag.message
                |> List.map
                    (\l ->
                        if String.startsWith "  |-" l then
                            D.cyan (D.fromChars l)

                        else if String.startsWith "  Left side:" l then
                            D.dullred (D.fromChars l)

                        else if String.startsWith "  Right side:" l then
                            D.green (D.fromChars l)

                        else
                            D.fromChars l
                    )
                |> D.vcat

        hintDoc =
            case diag.hint of
                Just h ->
                    [ D.toSimpleHint h ]

                Nothing ->
                    []
    in
    D.stack
        ([ header
         , snippetDoc
         , msgLines
         ]
            ++ hintDoc
        )


renderSnippet : (D.Doc -> D.Doc) -> String -> Int -> Maybe Hole.Site -> D.Doc
renderSnippet accentColor source targetLine site =
    let
        allLines =
            String.lines source

        totalLines =
            List.length allLines

        startLine =
            max 1 (targetLine - 1)

        endLine =
            min totalLines (targetLine + 1)

        gutterWidth =
            String.length (String.fromInt endLine)

        padNum n =
            let
                s =
                    String.fromInt n
            in
            String.repeat (max 0 (gutterWidth - String.length s)) " " ++ s

        renderOne lineNum =
            let
                content =
                    allLines
                        |> List.drop (lineNum - 1)
                        |> List.head
                        |> Maybe.withDefault ""

                gutter =
                    D.fromChars (padNum lineNum ++ "| ")
            in
            if lineNum == targetLine then
                let
                    ( leadSpaces, trimmedLen ) =
                        case site of
                            Just hole ->
                                ( hole.column - 1, String.length hole.token )

                            Nothing ->
                                ( String.length content - String.length (String.trimLeft content)
                                , max 1 (String.length (String.trim content))
                                )

                    underline =
                        D.fromChars (String.repeat (gutterWidth + 2 + leadSpaces) " ")
                            |> D.a (accentColor (D.fromChars (String.repeat trimmedLen "^")))
                in
                D.vcat
                    [ D.hcat [ gutter, D.fromChars content ]
                    , underline
                    ]

            else
                D.hcat [ gutter, D.fromChars content ]
    in
    if totalLines == 0 then
        D.empty

    else
        List.range startLine endLine
            |> List.map renderOne
            |> D.vcat


{-| Renders a list of `( source, Diagnostic )` pairs separated by blank lines. -}
renderAllToDoc : List ( String, Diagnostic ) -> D.Doc
renderAllToDoc items =
    items
        |> List.map (\( src, d ) -> toDoc src d)
        |> D.stack


{-| Encodes diagnostics as a compact JSON array for `--report=json` and Zed LSP. -}
encodeDiagnosticsJson : List Diagnostic -> String
encodeDiagnosticsJson diags =
    let
        optional value =
            Maybe.map E.string value |> Maybe.withDefault E.null

        details d =
            case d.site of
                Nothing ->
                    []

                Just site ->
                    [ ( "hole", E.string site.token )
                    , ( "endLine", E.int site.line )
                    , ( "endColumn", E.int (site.column + String.length site.token) )
                    , ( "goal", E.string site.goal )
                    , ( "facts", E.list E.string site.facts )
                    , ( "suggestion", optional site.suggestion )
                    ]

        encodeOne d =
            E.object
                ([ ( "path", E.string d.path )
                 , ( "title", E.string d.title )
                 , ( "line", E.int d.line )
                 , ( "column", E.int d.column )
                 , ( "severity", E.string d.severity )
                 , ( "message", E.string d.message )
                 , ( "hint", optional d.hint )
                 ]
                    ++ details d
                )
    in
    E.list encodeOne diags |> E.encodeUgly

module FormElm.Parse exposing
    ( ParsedSource
    , ParseError
    , parseSource
    , parseWithFamilies
    , parseFile
    , parseTermString
    , parseTacticsString
    , holeSites
    , hasFormElmSyntax
    , errorToString
    )

{-| Parse companion declarations and their ordinary Elm projection.
Signatures with named binders supply the types and quantities for Elm-style
equations. Ordinary Elm files bypass this grammar entirely.
-}

import Dict exposing (Dict)
import FormElm.Equation as Equation
import FormElm.Kernel.Term as Term
import FormElm.LevelSyntax as LevelSyntax
import FormElm.Levels as Levels
import FormElm.Literal as Literal
import FormElm.Portable as Portable
import FormElm.Surface as S exposing (CaseArm, Decl(..), ProofBody(..), SCtor, STerm(..), Tactic(..))
import Set exposing (Set)


type alias ParsedSource =
    { erasedElm : String
    , surface : S.Module
    , theoremNames : Set String
    , hasFormElm : Bool
    }


type alias ParseError =
    { line : Int
    , message : String
    }


errorToString : ParseError -> String
errorToString err =
    "FormElm parse error (line " ++ String.fromInt err.line ++ "): " ++ err.message


hasFormElmSyntax : String -> Bool
hasFormElmSyntax src =
    List.any isProofBlock (Tuple.first (splitTopLevelBlocks src))


isProofBlock : RawBlock -> Bool
isProofBlock block =
    isFormElmHeaderLine (List.head block.lines |> Maybe.withDefault "")
        || isContract block
        || hasDependentSignature block


{-| A parenthesized named binder cannot appear in an ordinary Elm type.
Inspect tokens so a record field, comment or identifier like Type cannot
switch an Elm declaration into the proof language.
-}
hasDependentSignature : RawBlock -> Bool
hasDependentSignature block =
    let
        containsBinder tokens =
            case tokens of
                [] ->
                    False

                _ :: rest ->
                    tryParsePiBinder block.startLine tokens /= Nothing || containsBinder rest
    in
    case splitOnce ":" (String.join "\n" block.lines) of
        Just ( name, ty ) ->
            isValueName (String.trim name)
                && String.contains ":" ty
                && String.contains "(" ty
                && (tokenize block.startLine (stripComments ty) |> Result.map containsBinder |> Result.withDefault False)

        Nothing ->
            False


isValueName : String -> Bool
isValueName name =
    isLowerIdent name && String.all (isIdentContinue False) name


{-| A qualified value cannot be defined in ordinary Elm. A signature for
one is an imported contract. The original local refine form remains valid.
-}
isContract : RawBlock -> Bool
isContract block =
    case splitOnce ":" (String.join "\n" block.lines) of
        Just ( head, _ ) ->
            let
                name =
                    String.trim head
            in
            isQualifiedValue name
                || (String.startsWith "refine " name && isQualifiedValue (String.dropLeft 7 name |> String.trim))

        Nothing ->
            False


isQualifiedValue : String -> Bool
isQualifiedValue value =
    let
        isModule name =
            case String.uncons name of
                Just ( first, _ ) ->
                    Char.isUpper first && String.all (isIdentContinue False) name

                Nothing ->
                    False
    in
    case List.reverse (String.split "." value) of
        name :: mod :: rest ->
            isValueName name && List.all isModule (mod :: rest)

        _ ->
            False


isFormElmHeaderLine : String -> Bool
isFormElmHeaderLine line =
    if String.startsWith " " line || String.startsWith "\t" line || String.isEmpty line then
        False

    else
        isKeywordDeclHeader "theorem" line
            || isKeywordDeclHeader "refine" line
            || isKeywordDeclHeader "total" line
            || isKeywordDeclHeader "def" line
            || isIndexedTypeHeader line


isKeywordDeclHeader : String -> String -> Bool
isKeywordDeclHeader kw line =
    if String.startsWith (kw ++ " ") line then
        let
            rest =
                String.dropLeft (String.length kw + 1) line |> String.trimLeft
        in
        case String.words rest of
            name :: ":" :: _ ->
                isLowerIdent name

            name :: _ ->
                case String.split ":" name of
                    n :: _ :: _ ->
                        isLowerIdent n

                    _ ->
                        False

            _ ->
                False

    else
        False


isIndexedTypeHeader : String -> Bool
isIndexedTypeHeader line =
    if String.startsWith "type " line && not (String.startsWith "type alias " line) then
        case splitOnce ":" (stripComments line) of
            Just ( prefix, _ ) ->
                not (String.contains "=" prefix) && not (String.contains "{" prefix)

            Nothing ->
                False

    else
        False


parseFile : String -> String -> Result ParseError ParsedSource
parseFile path src =
    if String.endsWith ".elm" path then
        Ok (plainSource src)

    else
        parseSource src


plainSource : String -> ParsedSource
plainSource src =
    { erasedElm = src
    , surface = S.emptyModule
    , theoremNames = Set.empty
    , hasFormElm = False
    }


parseSource : String -> Result ParseError ParsedSource
parseSource =
    parseWithFamilies Dict.empty


{-| A family applied to more arguments than its ordinary Elm parameter
count is unambiguously indexed. Plain Elm applications keep their meaning.
-}
parseWithFamilies : Dict String Int -> String -> Result ParseError ParsedSource
parseWithFamilies imported src =
    let
        ( blocks, finalState ) =
            splitTopLevelBlocks src

        local block found =
            case List.head block.lines of
                Just line ->
                    if isIndexedTypeHeader line then
                        case splitOnce ":" line |> Maybe.map (Tuple.first >> String.words) of
                            Just ("type" :: name :: params) ->
                                Dict.insert name (List.length params) found

                            _ ->
                                found

                    else
                        found

                Nothing ->
                    found

        families =
            List.foldl local imported blocks
    in
    if finalState /= LexNormal then
        Err { line = 1 + newlineCount src, message = "I reached the end of the file inside a comment or a multiline string." }

    else if not (List.any (\block -> isProofBlock block || usesIndices families block) blocks) then
        Ok (plainSource src)

    else
        processBlocks families blocks [] [] Set.empty
            |> Result.map
                (\( declsRev, erasedBlocksRev, thmNames ) ->
                    let
                        rawErased =
                            String.join "\n" (List.reverse erasedBlocksRev)

                        finalErased =
                            ensureHasElmDecl rawErased
                    in
                    { erasedElm = finalErased
                    , surface = { decls = List.reverse declsRev }
                    , theoremNames = thmNames
                    , hasFormElm = True
                    }
                )


usesIndices : Dict String Int -> RawBlock -> Bool
usesIndices families block =
    let
        indexed term =
            case term of
                SPi _ _ domain codomain ->
                    indexed domain || indexed codomain

                SApp _ _ ->
                    case unrollSApp term of
                        ( SVar name, args ) ->
                            (case Dict.get name families of
                                Just count ->
                                    List.length args > count

                                Nothing ->
                                    False
                            )
                                || List.any indexed args

                        _ ->
                            False

                SPair a b ->
                    indexed a || indexed b

                STriple a b c ->
                    indexed a || indexed b || indexed c

                SRecord fields ->
                    List.any (Tuple.second >> indexed) fields

                _ ->
                    False
    in
    if Dict.isEmpty families then
        False

    else
        case splitOnce ":" (stripComments (String.join "\n" block.lines)) of
            Just ( name, ty ) ->
                isValueName (String.trim name)
                    && (parseTermString block.startLine ty |> Result.map indexed |> Result.withDefault False)

            Nothing ->
                False


type alias RawBlock =
    { startLine : Int
    , lines : List String
    }


type LexState
    = LexNormal
    | LexBlockComment Int
    | LexTripleString


{-| Advances lexical state across one Elm line so that `theorem`/`refine`/`total`
appearing inside `"""..."""` multiline strings or nested `{- ... -}` block
comments are NEVER treated as top-level FormElm declarations.
-}
advanceLexLine : LexState -> String -> LexState
advanceLexLine state line =
    let
        go st chars =
            case ( st, chars ) of
                ( _, [] ) ->
                    st

                ( LexNormal, '-' :: '-' :: _ ) ->
                    LexNormal

                ( LexNormal, '{' :: '-' :: rest ) ->
                    go (LexBlockComment 1) rest

                ( LexNormal, '"' :: '"' :: '"' :: rest ) ->
                    go LexTripleString rest

                ( LexNormal, '"' :: rest ) ->
                    go LexNormal (skipSingleLineString rest)

                ( LexNormal, '\'' :: '\\' :: _ :: '\'' :: rest ) ->
                    go LexNormal rest

                ( LexNormal, '\'' :: _ :: '\'' :: rest ) ->
                    go LexNormal rest

                ( LexNormal, _ :: rest ) ->
                    go LexNormal rest

                ( LexBlockComment depth, '{' :: '-' :: rest ) ->
                    go (LexBlockComment (depth + 1)) rest

                ( LexBlockComment depth, '-' :: '}' :: rest ) ->
                    if depth <= 1 then
                        go LexNormal rest

                    else
                        go (LexBlockComment (depth - 1)) rest

                ( LexBlockComment depth, _ :: rest ) ->
                    go (LexBlockComment depth) rest

                ( LexTripleString, '\\' :: _ :: rest ) ->
                    go LexTripleString rest

                ( LexTripleString, '"' :: '"' :: '"' :: rest ) ->
                    go LexNormal rest

                ( LexTripleString, _ :: rest ) ->
                    go LexTripleString rest

        skipSingleLineString cs =
            case cs of
                [] ->
                    []

                '\\' :: _ :: rest ->
                    skipSingleLineString rest

                '"' :: rest ->
                    rest

                _ :: rest ->
                    skipSingleLineString rest
    in
    go state (String.toList line)


splitTopLevelBlocks : String -> ( List RawBlock, LexState )
splitTopLevelBlocks src =
    let
        indexedLines =
            String.lines src
                |> List.indexedMap (\i l -> ( i + 1, l ))

        go lexSt remaining current acc =
            case remaining of
                [] ->
                    case current of
                        Just b ->
                            ( List.reverse ({ b | lines = List.reverse b.lines } :: acc), lexSt )

                        Nothing ->
                            ( List.reverse acc, lexSt )

                ( lineNum, line ) :: rest ->
                    let
                        nextLexSt =
                            advanceLexLine lexSt line

                        startsNewBlock =
                            lexSt == LexNormal
                                && not (String.isEmpty line)
                                && not (String.startsWith " " line)
                                && not (String.startsWith "\t" line)
                                && not (String.startsWith "--" line)
                                && not (String.startsWith "{-" line)
                    in
                    if startsNewBlock then
                        case current of
                            Just b ->
                                go nextLexSt
                                    rest
                                    (Just { startLine = lineNum, lines = [ line ] })
                                    ({ b | lines = List.reverse b.lines } :: acc)

                            Nothing ->
                                go nextLexSt rest (Just { startLine = lineNum, lines = [ line ] }) acc

                    else
                        case current of
                            Just b ->
                                go nextLexSt rest (Just { b | lines = line :: b.lines }) acc

                            Nothing ->
                                go nextLexSt rest (Just { startLine = lineNum, lines = [ line ] }) acc
    in
    go LexNormal indexedLines Nothing []


blankLinesFor : List String -> String
blankLinesFor lines =
    String.join "\n" (List.map (\_ -> "") lines)


processBlocks :
    Dict String Int
    -> List RawBlock
    -> List Decl
    -> List String
    -> Set String
    -> Result ParseError ( List Decl, List String, Set String )
processBlocks families blocks declsAcc erasedAcc thmNames =
    case blocks of
        [] ->
            Ok ( declsAcc, erasedAcc, thmNames )

        block :: rest ->
            let
                firstLine =
                    List.head block.lines |> Maybe.withDefault ""
            in
            if isKeywordDeclHeader "theorem" firstLine then
                processEquation families Claim block rest declsAcc erasedAcc thmNames

            else if isKeywordDeclHeader "refine" firstLine || isContract block then
                parseRefineBlock block
                    |> Result.andThen
                        (\decl ->
                            processBlocks families rest
                                (decl :: declsAcc)
                                (blankLinesFor block.lines :: erasedAcc)
                                thmNames
                        )

            else if isKeywordDeclHeader "total" firstLine then
                let
                    strippedFirst =
                        String.dropLeft 5 firstLine |> String.trimLeft

                    name =
                        String.words strippedFirst |> List.head |> Maybe.withDefault ""

                    erasedBlock =
                        String.join "\n" (strippedFirst :: List.drop 1 block.lines)
                in
                processBlocks families rest
                    (TotalDecl { name = name } :: declsAcc)
                    (erasedBlock :: erasedAcc)
                    thmNames

            else if isKeywordDeclHeader "def" firstLine then
                processEquation families ExplicitDefinition block rest declsAcc erasedAcc thmNames

            else if hasDependentSignature block || usesIndices families block then
                processEquation families Equation block rest declsAcc erasedAcc thmNames

            else if isIndexedTypeHeader firstLine then
                parseIndexedTypeBlock families block
                    |> Result.andThen
                        (\( decl, erasedBlock ) ->
                            processBlocks families rest
                                (decl :: declsAcc)
                                (erasedBlock :: erasedAcc)
                                thmNames
                        )

            else
                processBlocks families rest
                    declsAcc
                    (String.join "\n" block.lines :: erasedAcc)
                    thmNames


{-| Elm's parser requires at least one top-level declaration after `module`/`import`
headers. For proof-only `.felm` modules (which contain only `theorem`/`refine`
declarations that erase to blank lines), append a harmless private unit stub so
Eco's parser and canonicalizer succeed cleanly.
-}
ensureHasElmDecl : String -> String
ensureHasElmDecl src =
    let
        go lexSt lines =
            case lines of
                [] ->
                    False

                line :: rest ->
                    let
                        nextSt =
                            advanceLexLine lexSt line

                        isDecl =
                            lexSt == LexNormal
                                && not (String.isEmpty line)
                                && not (String.startsWith " " line)
                                && not (String.startsWith "\t" line)
                                && not (String.startsWith "--" line)
                                && not (String.startsWith "{-" line)
                                && not (String.startsWith "module " line)
                                && not (String.startsWith "port module " line)
                                && not (String.startsWith "effect module " line)
                                && not (String.startsWith "import " line)
                    in
                    isDecl || go nextSt rest
    in
    if go LexNormal (String.lines src) then
        src

    else
        src ++ "\nformelmProofModule__ : ()\nformelmProofModule__ = ()\n"


type EquationKind
    = Claim
    | ExplicitDefinition
    | Equation


type alias EquationBody =
    { args : List String
    , source : String
    , line : Int
    , rest : List RawBlock
    , erased : String
    }


processEquation :
    Dict String Int
    -> EquationKind
    -> RawBlock
    -> List RawBlock
    -> List Decl
    -> List String
    -> Set String
    -> Result ParseError ( List Decl, List String, Set String )
processEquation families kind block rest declsAcc erasedAcc thmNames =
    let
        text =
            stripComments (String.join "\n" block.lines)

        signature =
            case kind of
                Claim ->
                    String.dropLeft 8 text

                ExplicitDefinition ->
                    String.dropLeft 4 text

                Equation ->
                    text

        line =
            block.startLine
    in
    case splitOnce ":" signature of
        Nothing ->
            Err { line = line, message = "A signature needs a name and a type separated by ':'." }

        Just ( rawName, afterColon ) ->
            let
                name =
                    String.trim rawName

                ( tySource, equation ) =
                    case splitTopLevelEquals afterColon of
                        Just ( ty, body ) ->
                            ( ty
                            , Ok
                                { args = []
                                , source = body
                                , line = line + newlineCount ty
                                , rest = rest
                                , erased = blankLinesFor block.lines
                                }
                            )

                        Nothing ->
                            ( afterColon, equationAfter name block rest )
            in
            Result.map2 Tuple.pair (parseTermString line tySource) equation
                |> Result.andThen
                    (\( ty, eq ) ->
                        checkArguments eq.line (equationArguments ty eq.args)
                            |> Result.andThen (\_ -> parseEquationBody kind name ty eq)
                            |> Result.andThen
                                (\decl ->
                                    processBlocks families eq.rest
                                        (decl :: declsAcc)
                                        (eq.erased :: erasedAcc)
                                        (if kind == Claim then
                                            Set.insert name thmNames

                                         else
                                            thmNames
                                        )
                                )
                    )


{-| Keep line breaks so a comment can never supply a binder, an equation
separator or a proof step. Block comments nest as in Elm.
-}
stripComments : String -> String
stripComments =
    scan ProofText


type View
    = ProofText
    | Positions


{-| The positions view keeps original UTF-16 offsets, including in
comments and literals. A question mark in either is never an edit site.
-}
scan : View -> String -> String
scan view input =
    let
        blank c acc =
            if view == Positions then
                List.repeat (String.length (String.fromChar c)) ' ' ++ acc

            else
                acc

        pair acc =
            if view == Positions then
                ' ' :: ' ' :: acc

            else
                acc

        literal c acc =
            if c == '\n' then
                c :: acc

            else
                blank c acc

        go depth chars acc =
            case chars of
                [] ->
                    String.fromList (List.reverse acc)

                '\n' :: rest ->
                    go (max 0 depth) rest ('\n' :: acc)

                c :: rest ->
                    if depth == -1 then
                        go depth rest (blank c acc)

                    else
                        case chars of
                            '{' :: '-' :: more ->
                                go (depth + 1) more (' ' :: blank '-' acc)

                            '-' :: '}' :: more ->
                                if depth > 0 then
                                    go (depth - 1) more (pair acc)

                                else
                                    go depth more ('}' :: '-' :: acc)

                            '-' :: '-' :: more ->
                                if depth == 0 then
                                    go -1 more (pair acc)

                                else
                                    go depth rest (blank c acc)

                            _ ->
                                if depth == 0 then
                                    case Literal.take chars of
                                        Just token ->
                                            case view of
                                                ProofText ->
                                                    go depth token.after (List.reverse (String.toList token.raw) ++ acc)

                                                Positions ->
                                                    go depth token.after (List.foldl literal acc (String.toList token.raw))

                                        Nothing ->
                                            go depth rest (c :: acc)

                                else
                                    go depth rest (blank c acc)
    in
    go 0 (String.toList input) []


holeSites : String -> List ( Int, String )
holeSites source =
    let
        masked =
            scan Positions source

        site offset =
            let
                ( name, _ ) =
                    String.dropLeft (offset + 1) masked |> String.toList |> spanSimpleIdent
            in
            ( offset, String.fromList ('?' :: name) )
    in
    List.map site (String.indexes "?" masked)


newlineCount : String -> Int
newlineCount s =
    List.length (String.indexes "\n" s)


equationAfter : String -> RawBlock -> List RawBlock -> Result ParseError EquationBody
equationAfter name signature rest =
    let
        missing =
            Err
                { line = signature.startLine
                , message = "I expected an equation for '" ++ name ++ "' directly below its signature. Start the next line with " ++ name ++ "."
                }
    in
    case rest of
        [] ->
            missing

        block :: remaining ->
            case splitTopLevelEquals (stripComments (String.join "\n" block.lines)) of
                Nothing ->
                    missing

                Just ( lhs, body ) ->
                    case String.words lhs of
                        [] ->
                            missing

                        actual :: args ->
                            if actual /= name then
                                Err
                                    { line = block.startLine
                                    , message = "The signature names '" ++ name ++ "' but the equation starts with '" ++ actual ++ "'. Use the same name on both lines."
                                    }

                            else
                                Ok
                                    { args = args
                                    , source = body
                                    , line = block.startLine + newlineCount lhs
                                    , rest = remaining
                                    , erased = blankLinesFor (signature.lines ++ block.lines)
                                    }


checkArguments : Int -> List String -> Result ParseError ()
checkArguments line args =
    case args of
        [] ->
            Ok ()

        name :: rest ->
            if name == "_" then
                checkArguments line rest

            else if not (isValueName name) then
                Err { line = line, message = "Use a name or '_' for each argument in a dependent equation. I found '" ++ name ++ "'." }

            else if List.member name rest then
                Err { line = line, message = "Two arguments are called '" ++ name ++ "'. Give each one a different name." }

            else
                checkArguments line rest


parseEquationBody : EquationKind -> String -> STerm -> EquationBody -> Result ParseError Decl
parseEquationBody kind name ty eq =
    let
        body =
            String.trimLeft eq.source

        line =
            eq.line + newlineCount eq.source - newlineCount body

        args =
            equationArguments ty eq.args

        withArguments term =
            if List.isEmpty args then
                term

            else
                SFunction args term

        isBy =
            String.startsWith "by" body
                && (String.length body == 2 || isWhitespaceChar (String.slice 2 3 body))
    in
    if kind == Claim && isBy then
        parseTacticsString line (String.dropLeft 2 body)
            |> Result.map
                (\script ->
                    let
                        tactics =
                            if List.isEmpty args then
                                script

                            else
                                TIntro args :: script
                    in
                    TheoremDecl { name = name, ty = ty, proof = TacticProof tactics }
                )

    else
        parseBody line body
            |> Result.map
                (\term ->
                    if kind == Claim then
                        TheoremDecl { name = name, ty = ty, proof = TermProof (withArguments term) }

                    else
                        DepDefDecl { name = name, ty = ty, body = withArguments term }
                )


parseBody : Int -> String -> Result ParseError STerm
parseBody line text =
    if List.any (\kw -> List.member kw (String.words text)) [ "case", "if", "let", "|>", "<|" ] then
        Equation.parse line text

    else
        parseTermString line text


{-| An equation may name all the binders, or just the runtime arguments
when all of the omitted parameters are leading erased binders. Keep the
erased names in scope for dependent annotations and proofs.
-}
equationArguments : STerm -> List String -> List String
equationArguments ty args =
    let
        leading term acc =
            case term of
                SPi Term.QZero n _ cod ->
                    leading cod (n :: acc)

                _ ->
                    ( List.reverse acc, term )

        arity term =
            case term of
                SPi _ _ _ cod ->
                    1 + arity cod

                _ ->
                    0

        ( erased, remaining ) =
            leading ty []
    in
    if not (List.isEmpty args) && List.length args == arity remaining && not (List.any (\a -> a /= "_" && List.member a args) erased) then
        erased ++ args

    else
        args


parseRefineBlock : RawBlock -> Result ParseError Decl
parseRefineBlock block =
    let
        fullText =
            String.join "\n" block.lines |> stripComments

        explicit =
            String.startsWith "refine " fullText

        withoutKw =
            if explicit then
                String.dropLeft 7 fullText |> String.trimLeft

            else
                fullText

        splitRequirement lines before =
            case lines of
                [] ->
                    ( String.join "\n" (List.reverse before), Nothing )

                line :: rest ->
                    case String.words line of
                        "requires" :: _ ->
                            let
                                predicate =
                                    String.trimLeft line |> String.dropLeft 8
                            in
                            ( String.join "\n" (List.reverse before), Just (String.join "\n" (predicate :: rest)) )

                        _ ->
                            splitRequirement rest (line :: before)
    in
    case splitOnce ":" withoutKw of
        Nothing ->
            Err { line = block.startLine, message = "Expected a signature for the refined function." }

        Just ( rawName, body ) ->
            let
                name =
                    String.trim rawName

                ( signature, requirement ) =
                    splitRequirement (String.lines body) []

                predicate =
                    case requirement of
                        Just text ->
                            parseTermString (block.startLine + newlineCount signature + 1) text |> Result.map Just

                        Nothing ->
                            if explicit then
                                Ok Nothing

                            else
                                Err { line = block.startLine, message = "Give the imported signature a precondition on the next line, such as `requires xs /= []`." }
            in
            if isQualifiedValue name || (explicit && isValueName name) then
                Result.map2 (\ty requires -> RefineDecl { name = name, ty = ty, requires = requires })
                    (parseTermString block.startLine signature)
                    predicate

            else
                Err { line = block.startLine, message = "Use an Elm function name such as Queue.peek." }


{-| Parses an indexed GADT declaration like:
    type Vec a : Nat -> Type
        = VNil : Vec a Zero
        | VCons : (0 n : Nat) -> a -> Vec a n -> Vec a (Succ n)

And lowers it to line-count-preserving plain Elm:
    type Vec a
        = VNil
        | VCons a (Vec a)
-}
parseIndexedTypeBlock : Dict String Int -> RawBlock -> Result ParseError ( Decl, String )
parseIndexedTypeBlock families block =
    let
        -- Keep every continuation, including the return family. A
        -- discarded suffix could change the proposition being checked.
        lines =
            String.join "\n" block.lines
                |> stripComments
                |> String.lines
                |> List.indexedMap (\i line -> ( block.startLine + i, String.trim line ))
                |> List.filter (\( _, line ) -> not (String.isEmpty line))

        collect ( line, text ) rev =
            if String.startsWith "=" text || String.startsWith "|" text then
                ( line, text ) :: rev

            else
                case rev of
                    ( start, previous ) :: rest ->
                        ( start, previous ++ " " ++ text ) :: rest

                    [] ->
                        [ ( line, text ) ]

        groups =
            List.foldl collect [] lines |> List.reverse

        headerRest =
            List.head groups |> Maybe.map (Tuple.second >> String.dropLeft 5 >> String.trim) |> Maybe.withDefault ""
    in
    case splitOnce ":" headerRest of
        Nothing ->
            Err { line = block.startLine, message = "Expected ':' in indexed type header" }

        Just ( lhs, rhs ) ->
            case String.words (String.trim lhs) of
                [] ->
                    Err { line = block.startLine, message = "Missing type name" }

                typeName :: paramNames ->
                    let
                        params =
                            List.map (\p -> ( Term.QZero, p, SSort (Term.LType 0) )) paramNames
                    in
                    parseIndexSignature block.startLine (String.trim rhs)
                        |> Result.andThen
                            (\( indices, resultLevel ) ->
                                let
                                    ctorLines =
                                        List.drop 1 groups
                                in
                                parseCtorLines typeName paramNames ctorLines []
                                    |> Result.map
                                        (\ctors ->
                                            let
                                                decl =
                                                    IndexedTypeDecl
                                                        { name = typeName
                                                        , params = params
                                                        , indices = indices
                                                        , resultLevel = resultLevel
                                                        , ctors = ctors
                                                        }

                                                erasedHeader =
                                                    "type " ++ String.join " " (typeName :: paramNames)

                                                erasedCtors =
                                                    List.indexedMap
                                                        (\idx c ->
                                                            let
                                                                prefix =
                                                                    if idx == 0 then
                                                                        "    = "

                                                                    else
                                                                        "    | "

                                                                runtimeArgs =
                                                                    c.args
                                                                        |> List.filter (\( q, _, _ ) -> q /= Term.QZero)
                                                                        |> List.map (\( _, _, t ) -> eraseTypeToElm families t)
                                                            in
                                                            prefix ++ String.join " " (c.name :: runtimeArgs)
                                                        )
                                                        ctors

                                                rawErasedLines =
                                                    erasedHeader :: erasedCtors

                                                padCount =
                                                    max 0 (List.length block.lines - List.length rawErasedLines)

                                                padded =
                                                    rawErasedLines ++ List.repeat padCount ""
                                            in
                                            ( decl, String.join "\n" padded )
                                        )
                            )


parseIndexSignature : Int -> String -> Result ParseError ( List ( Term.Quantity, String, STerm ), Term.Level )
parseIndexSignature lineNum sigStr =
    parseTermString lineNum sigStr
        |> Result.andThen
            (\term ->
                let
                    peel t acc =
                        case t of
                            SPi _ name dom cod ->
                                peel cod (( Term.QZero, name, dom ) :: acc)

                            SSort lvl ->
                                Ok ( List.reverse acc, lvl )

                            _ ->
                                Err { line = lineNum, message = "Indexed type signature must end in Type or Prop" }
                in
                peel term []
            )


parseCtorLines : String -> List String -> List ( Int, String ) -> List SCtor -> Result ParseError (List SCtor)
parseCtorLines typeName paramNames lines acc =
    case lines of
        [] ->
            Ok (List.reverse acc)

        ( lineNum, line ) :: rest ->
            let
                body =
                    String.dropLeft 1 line |> String.trim
            in
            case splitOnce ":" body of
                Nothing ->
                    Err { line = lineNum, message = "Expected ':' in GADT constructor: " ++ body }

                Just ( rawCtorName, ctorTyStr ) ->
                    let
                        ctorName =
                            String.trim rawCtorName
                    in
                    parseTermString lineNum ctorTyStr
                        |> Result.andThen
                            (\ctorTy ->
                                let
                                    peelArgs t argsAcc =
                                        case t of
                                            SPi q n dom cod ->
                                                peelArgs cod (( q, n, dom ) :: argsAcc)

                                            ret ->
                                                ( List.reverse argsAcc, ret )

                                    ( args, retTy ) =
                                        peelArgs ctorTy []

                                    ( retHead, retArgs ) =
                                        unrollSApp retTy
                                in
                                case retHead of
                                    SVar h ->
                                        if List.take (List.length paramNames) retArgs /= List.map SVar paramNames || List.any (\( _, n, _ ) -> List.member n paramNames) args then
                                            Err
                                                { line = lineNum
                                                , message = "Every constructor must keep the parameters of " ++ String.join " " (typeName :: paramNames) ++ ". To vary a type by constructor, put Type after the colon as an index."
                                                }

                                        else if h == typeName then
                                            let
                                                indexArgs =
                                                    List.drop (List.length paramNames) retArgs
                                            in
                                            parseCtorLines typeName
                                                paramNames
                                                rest
                                                ({ name = ctorName, args = args, indexArgs = indexArgs } :: acc)

                                        else
                                            Err { line = lineNum, message = "Constructor '" ++ ctorName ++ "' must return '" ++ typeName ++ "'" }

                                    _ ->
                                        Err { line = lineNum, message = "Constructor '" ++ ctorName ++ "' must return '" ++ typeName ++ "'" }
                            )


eraseTypeToElm : Dict String Int -> STerm -> String
eraseTypeToElm families term =
    let
        project =
            eraseTypeToElm families

        application name args =
            case ( name, args ) of
                ( "Unit", [] ) ->
                    "()"

                ( "Pair", [ a, b ] ) ->
                    "( " ++ a ++ ", " ++ b ++ " )"

                ( "Triple", [ a, b, c ] ) ->
                    "( " ++ String.join ", " [ a, b, c ] ++ " )"

                ( _, [] ) ->
                    name

                _ ->
                    "(" ++ String.join " " (name :: args) ++ ")"
    in
    case unrollSApp term of
        ( SVar h, args ) ->
            -- Drop only known indices, including compound expressions
            -- such as (Succ n) and closed values such as Zero.
            case Dict.get h families of
                Just count ->
                    application h (List.map project (List.take count args))

                Nothing ->
                    application h (List.map project args)

        ( SPair a b, [] ) ->
            application "Pair" [ project a, project b ]

        ( STriple a b c, [] ) ->
            application "Triple" [ project a, project b, project c ]

        ( SPi Term.QZero _ _ cod, [] ) ->
            project cod

        ( SPi _ _ dom cod, [] ) ->
            "(" ++ project dom ++ " -> " ++ project cod ++ ")"

        _ ->
            -- The preliminary header pass needs a parseable field. The
            -- canonical field must subsequently match the checked type.
            "()"


unrollSApp : STerm -> ( STerm, List STerm )
unrollSApp t =
    let
        go curr acc =
            case curr of
                SApp f a ->
                    go f (a :: acc)

                _ ->
                    ( curr, acc )
    in
    go t []



-- ====== LOSSLESS TOKENIZER & RECURSIVE-DESCENT TERM PARSER ======


type Tok
    = TIdent String
    | THole String
    | TLParen
    | TRParen
    | TLBracket
    | TRBracket
    | TLBrace
    | TRBrace
    | TPipe
    | TDot
    | TComma
    | TColon
    | TArrow
    | TLArrow
    | TEqEq
    | TNotEqual
    | TEq
    | TConsOp
    | TAppend
    | TForward
    | TBackward
    | TBackslash
    | TNumber Int
    | TLiteral Literal.Value
    | TSemi
    | TAndProp
    | TOrProp
    | TAndBool
    | TOrBool
    | TComparison String
    | TAddition String
    | TMultiply


tokenize : Int -> String -> Result ParseError (List Tok)
tokenize lineNum input =
    let
        chars =
            String.toList input

        go cs acc =
            case cs of
                [] ->
                    Ok (List.reverse acc)

                '-' :: '-' :: rest ->
                    go (dropUntilNewline rest) acc

                '(' :: rest ->
                    go rest (TLParen :: acc)

                ')' :: rest ->
                    go rest (TRParen :: acc)

                '[' :: rest ->
                    go rest (TLBracket :: acc)

                ']' :: rest ->
                    go rest (TRBracket :: acc)

                '{' :: rest ->
                    go rest (TLBrace :: acc)

                '}' :: rest ->
                    go rest (TRBrace :: acc)

                '|' :: '>' :: rest ->
                    go rest (TForward :: acc)

                '<' :: '|' :: rest ->
                    go rest (TBackward :: acc)

                '+' :: '+' :: rest ->
                    go rest (TAppend :: acc)

                '|' :: '|' :: rest ->
                    go rest (TOrBool :: acc)

                '|' :: rest ->
                    go rest (TPipe :: acc)

                '&' :: '&' :: rest ->
                    go rest (TAndBool :: acc)

                '/' :: '\\' :: rest ->
                    go rest (TAndProp :: acc)

                '\\' :: '/' :: rest ->
                    go rest (TOrProp :: acc)

                '\\' :: rest ->
                    go rest (TBackslash :: acc)

                '.' :: rest ->
                    go rest (TDot :: acc)

                ',' :: rest ->
                    go rest (TComma :: acc)

                ';' :: rest ->
                    go rest (TSemi :: acc)

                '-' :: '>' :: rest ->
                    go rest (TArrow :: acc)

                '<' :: '-' :: rest ->
                    go rest (TLArrow :: acc)

                '<' :: '=' :: rest ->
                    go rest (TComparison "<=" :: acc)

                '>' :: '=' :: rest ->
                    go rest (TComparison ">=" :: acc)

                '<' :: rest ->
                    go rest (TComparison "<" :: acc)

                '>' :: rest ->
                    go rest (TComparison ">" :: acc)

                '*' :: rest ->
                    go rest (TMultiply :: acc)

                '+' :: rest ->
                    go rest (TAddition "+" :: acc)

                '-' :: rest ->
                    go rest (TAddition "-" :: acc)

                '/' :: '=' :: rest ->
                    go rest (TNotEqual :: acc)

                '=' :: '=' :: rest ->
                    go rest (TEqEq :: acc)

                '=' :: rest ->
                    go rest (TEq :: acc)

                ':' :: ':' :: rest ->
                    go rest (TConsOp :: acc)

                ':' :: rest ->
                    go rest (TColon :: acc)

                '?' :: rest ->
                    let
                        ( holeChars, afterHole ) =
                            spanSimpleIdent rest

                        holeName =
                            if List.isEmpty holeChars then
                                "_"

                            else
                                String.fromList holeChars
                    in
                    go afterHole (THole holeName :: acc)

                c :: rest ->
                    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then
                        go rest acc

                    else if c == '"' || c == '\'' then
                        case Literal.take cs of
                            Just token ->
                                go token.after (TLiteral token.value :: acc)

                            Nothing ->
                                Err { line = lineNum, message = "I expected an Elm character or string literal with a closing quote and valid escapes." }

                    else if Char.isDigit c then
                        let
                            ( digits, after ) =
                                spanSimpleIdent (c :: rest)

                            token =
                                String.fromList digits

                            invalid =
                                Err { line = lineNum, message = "Invalid integer, universe level or quantity '" ++ token ++ "'." }
                        in
                        case Portable.decimal token of
                            Just n ->
                                go after (TNumber n :: acc)

                            Nothing ->
                                invalid

                    else if isIdentStart c then
                        let
                            -- Only allow '.' inside qualified module names starting with uppercase (e.g. Queue.empty),
                            -- so lowercase record access `r.field` tokenizes cleanly as TIdent "r", TDot, TIdent "field".
                            allowDot =
                                Char.isUpper c

                            ( wordChars, afterWord ) =
                                spanIdent allowDot (c :: rest)
                        in
                        go afterWord (TIdent (String.fromList wordChars) :: acc)

                    else
                        Err
                            { line = lineNum
                            , message = "Unexpected character '" ++ String.fromChar c ++ "' in FormElm term"
                            }
    in
    go chars []


dropUntilNewline : List Char -> List Char
dropUntilNewline cs =
    case cs of
        [] ->
            []

        '\n' :: rest ->
            rest

        _ :: rest ->
            dropUntilNewline rest


isIdentStart : Char -> Bool
isIdentStart c =
    Char.isAlpha c || c == '_'


isIdentContinue : Bool -> Char -> Bool
isIdentContinue allowDot c =
    Char.isAlphaNum c || c == '_' || c == '\'' || (allowDot && c == '.')


spanSimpleIdent : List Char -> ( List Char, List Char )
spanSimpleIdent cs =
    let
        go rem acc =
            case rem of
                c :: rest ->
                    if Char.isAlphaNum c || c == '_' || c == '\'' then
                        go rest (c :: acc)

                    else
                        ( List.reverse acc, rem )

                [] ->
                    ( List.reverse acc, [] )
    in
    go cs []


spanIdent : Bool -> List Char -> ( List Char, List Char )
spanIdent allowDot cs =
    let
        go rem acc =
            case rem of
                c :: rest ->
                    if isIdentContinue allowDot c then
                        go rest (c :: acc)

                    else
                        ( List.reverse acc, rem )

                [] ->
                    ( List.reverse acc, [] )
    in
    go cs []


parseTermString : Int -> String -> Result ParseError STerm
parseTermString lineNum input =
    tokenize lineNum input
        |> Result.andThen
            (\toks ->
                parseTerm lineNum toks
                    |> Result.andThen
                        (\( term, rest ) ->
                            case rest of
                                [] ->
                                    Ok term

                                _ ->
                                    Err { line = lineNum, message = "Unexpected trailing tokens in term: " ++ input }
                        )
            )


parseTerm : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseTerm lineNum toks =
    case toks of
        TBackslash :: rest ->
            parseLambda lineNum rest

        _ ->
            case tryParsePiBinder lineNum toks of
                Just (Ok ( binders, afterArrow )) ->
                    parseTerm lineNum afterArrow
                        |> Result.map
                            (\( cod, rest ) ->
                                ( List.foldr (\( q, n, dom ) acc -> SPi q n dom acc) cod binders
                                , rest
                                )
                            )

                Just (Err err) ->
                    Err err

                Nothing ->
                    parseArrow lineNum toks


parseLambda : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseLambda lineNum toks =
    let
        untyped names remaining =
            case remaining of
                TIdent name :: rest ->
                    untyped (name :: names) rest

                TArrow :: rest ->
                    checkArguments lineNum names
                        |> Result.andThen (\_ -> parseTerm lineNum rest)
                        |> Result.map (\( body, after ) -> ( SFunction (List.reverse names) body, after ))

                _ ->
                    Err { line = lineNum, message = "Expected '->' after the function arguments." }
    in
    case toks of
        TIdent name :: rest ->
            untyped [ name ] rest

        TLParen :: _ ->
            parseTypedLambda lineNum toks

        _ ->
            Err { line = lineNum, message = "A lambda needs at least one argument." }


parseTypedLambda : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseTypedLambda lineNum toks =
    case parseBinderList lineNum toks [] of
        Err err ->
            Err err

        Ok ( binders, TArrow :: rest ) ->
            parseTerm lineNum rest
                |> Result.map
                    (\( body, rem ) ->
                        ( List.foldr (\( q, n, ty ) acc -> SLam q n ty acc) body binders
                        , rem
                        )
                    )

        Ok _ ->
            Err { line = lineNum, message = "Expected '->' in lambda" }


parseBinderList : Int -> List Tok -> List ( Term.Quantity, String, STerm ) -> Result ParseError ( List ( Term.Quantity, String, STerm ), List Tok )
parseBinderList lineNum toks acc =
    case toks of
        TLParen :: rest ->
            parseOneParenBinder lineNum rest
                |> Result.andThen
                    (\( b, afterParen ) ->
                        parseBinderList lineNum afterParen (b :: acc)
                    )

        _ ->
            Ok ( List.reverse acc, toks )


tryParsePiBinder : Int -> List Tok -> Maybe (Result ParseError ( List ( Term.Quantity, String, STerm ), List Tok ))
tryParsePiBinder lineNum toks =
    case toks of
        TLParen :: TNumber 0 :: TIdent _ :: TColon :: _ ->
            Just (parsePiBindersThenArrow lineNum toks)

        TLParen :: TNumber 1 :: TIdent _ :: TColon :: _ ->
            Just (parsePiBindersThenArrow lineNum toks)

        TLParen :: TIdent _ :: TColon :: _ ->
            Just (parsePiBindersThenArrow lineNum toks)

        _ ->
            Nothing


parsePiBindersThenArrow : Int -> List Tok -> Result ParseError ( List ( Term.Quantity, String, STerm ), List Tok )
parsePiBindersThenArrow lineNum toks =
    case toks of
        TLParen :: rest ->
            parseOneParenBinder lineNum rest
                |> Result.andThen
                    (\( b, afterParen ) ->
                        case afterParen of
                            TArrow :: afterArrow ->
                                Ok ( [ b ], afterArrow )

                            _ ->
                                Err { line = lineNum, message = "Expected '->' after dependent binder" }
                    )

        _ ->
            Err { line = lineNum, message = "Expected '(' starting dependent binder" }


parseOneParenBinder : Int -> List Tok -> Result ParseError ( ( Term.Quantity, String, STerm ), List Tok )
parseOneParenBinder lineNum toks =
    let
        ( qty, afterQty ) =
            case toks of
                TNumber 0 :: r ->
                    ( Term.QZero, r )

                TNumber 1 :: r ->
                    ( Term.QOne, r )

                _ ->
                    ( Term.QMany, toks )
    in
    case afterQty of
        TIdent name :: TColon :: tyToks ->
            parseTerm lineNum tyToks
                |> Result.andThen
                    (\( ty, afterTy ) ->
                        case afterTy of
                            TRParen :: rest ->
                                Ok ( ( qty, name, ty ), rest )

                            _ ->
                                Err { line = lineNum, message = "Expected ')' closing binder '" ++ name ++ "'" }
                    )

        _ ->
            Err { line = lineNum, message = "Invalid dependent binder syntax" }


parseArrow : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseArrow lineNum toks =
    parsePipeline lineNum toks
        |> Result.andThen
            (\( lhs, rest ) ->
                case rest of
                    TArrow :: afterArrow ->
                        parseTerm lineNum afterArrow
                            |> Result.map (\( rhs, rem ) -> ( SPi Term.QMany "_" lhs rhs, rem ))

                    _ ->
                        Ok ( lhs, rest )
            )


parsePipeline : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parsePipeline lineNum toks =
    let
        mixed =
            Err { line = lineNum, message = "Use parentheses when combining |> and <|." }

        forward value remaining =
            case remaining of
                TForward :: more ->
                    parseOrProp lineNum more
                        |> Result.andThen (\( fn, rest ) -> forward (SApp fn value) rest)

                TBackward :: _ ->
                    mixed

                _ ->
                    Ok ( value, remaining )

        backward ( fn, remaining ) =
            case remaining of
                TBackward :: more ->
                    parseOrProp lineNum more |> Result.andThen backward |> Result.map (Tuple.mapFirst (SApp fn))

                TForward :: _ ->
                    mixed

                _ ->
                    Ok ( fn, remaining )
    in
    parseOrProp lineNum toks
        |> Result.andThen
            (\( first, remaining ) ->
                case remaining of
                    TBackward :: _ ->
                        backward ( first, remaining )

                    _ ->
                        forward first remaining
            )


parseOrProp : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseOrProp lineNum toks =
    parseAndProp lineNum toks
        |> Result.andThen
            (\( lhs, rest ) ->
                case rest of
                    TOrProp :: afterOp ->
                        parseOrProp lineNum afterOp
                            |> Result.map (\( rhs, rem ) -> ( SOr lhs rhs, rem ))

                    _ ->
                        Ok ( lhs, rest )
            )


parseAndProp : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseAndProp lineNum toks =
    parseOrBool lineNum toks
        |> Result.andThen
            (\( lhs, rest ) ->
                case rest of
                    TAndProp :: afterOp ->
                        parseAndProp lineNum afterOp
                            |> Result.map (\( rhs, rem ) -> ( SAnd lhs rhs, rem ))

                    _ ->
                        Ok ( lhs, rest )
            )


parseOrBool : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseOrBool lineNum toks =
    parseAndBool lineNum toks
        |> Result.andThen
            (\( lhs, rest ) ->
                case rest of
                    TOrBool :: afterOp ->
                        parseOrBool lineNum afterOp
                            |> Result.map (\( rhs, rem ) -> ( SApp (SApp (SVar "orBool") lhs) rhs, rem ))

                    _ ->
                        Ok ( lhs, rest )
            )


parseAndBool : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseAndBool lineNum toks =
    parseEq lineNum toks
        |> Result.andThen
            (\( lhs, rest ) ->
                case rest of
                    TAndBool :: afterOp ->
                        parseAndBool lineNum afterOp
                            |> Result.map (\( rhs, rem ) -> ( SApp (SApp (SVar "andBool") lhs) rhs, rem ))

                    _ ->
                        Ok ( lhs, rest )
            )


parseEq : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseEq lineNum toks =
    let
        finish op lhs rest =
            parseCons lineNum rest |> Result.map (\( rhs, rem ) -> ( op lhs rhs, rem ))
    in
    parseCons lineNum toks
        |> Result.andThen
            (\( lhs, rest ) ->
                case rest of
                    TEqEq :: more ->
                        finish SEq lhs more

                    TNotEqual :: more ->
                        finish SNotEqual lhs more

                    TComparison op :: more ->
                        finish (SInfix op) lhs more

                    _ ->
                        Ok ( lhs, rest )
            )


parseCons : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseCons lineNum toks =
    parseAdd lineNum toks
        |> Result.andThen
            (\( lhs, rest ) ->
                case rest of
                    TAppend :: more ->
                        parseCons lineNum more
                            |> Result.map (\( rhs, restTokens ) -> ( SInfix "++" lhs rhs, restTokens ))

                    TConsOp :: afterCons ->
                        parseCons lineNum afterCons
                            |> Result.map (\( rhs, rem ) -> ( SCons lhs rhs, rem ))

                    _ ->
                        Ok ( lhs, rest )
            )


parseAdd : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseAdd lineNum toks =
    let
        more ( lhs, remaining ) =
            case remaining of
                TAddition op :: after ->
                    parseProduct lineNum after
                        |> Result.andThen (\( rhs, rest ) -> more ( SInfix op lhs rhs, rest ))

                _ ->
                    Ok ( lhs, remaining )
    in
    parseProduct lineNum toks |> Result.andThen more


parseProduct : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseProduct lineNum toks =
    let
        more ( lhs, remaining ) =
            case remaining of
                TMultiply :: after ->
                    parseApp lineNum after
                        |> Result.andThen (\( rhs, rest ) -> more ( SInfix "*" lhs rhs, rest ))

                _ ->
                    Ok ( lhs, remaining )
    in
    parseApp lineNum toks |> Result.andThen more


parseApp : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseApp lineNum toks =
    parsePostfix lineNum toks
        |> Result.andThen
            (\( fn, rest ) ->
                parseAppArgs lineNum fn rest
            )


parseAppArgs : Int -> STerm -> List Tok -> Result ParseError ( STerm, List Tok )
parseAppArgs lineNum fn toks =
    case toks of
        -- As in Elm, put a compound argument in parentheses. Keep
        -- Refl Type a as two arguments. Write Refl (Type u) a for
        -- an explicit level variable.
        TIdent "Type" :: ((TIdent _ :: _) as rest) ->
            parseAppArgs lineNum (SApp fn (SSort (Term.LType 0))) rest

        _ ->
            if canStartAtom toks then
                parsePostfix lineNum toks
                    |> Result.andThen (\( arg, rest ) -> parseAppArgs lineNum (SApp fn arg) rest)

            else
                Ok ( fn, toks )


canStartAtom : List Tok -> Bool
canStartAtom toks =
    case toks of
        TIdent _ :: _ ->
            True

        TLiteral _ :: _ ->
            True

        TNumber _ :: _ ->
            True

        THole _ :: _ ->
            True

        TLParen :: _ ->
            True

        TLBracket :: _ ->
            True

        TLBrace :: _ ->
            True

        _ ->
            False


parsePostfix : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parsePostfix lineNum toks =
    parseAtom lineNum toks
        |> Result.andThen (\( atom, rest ) -> parseDotChain lineNum atom rest)


parseDotChain : Int -> STerm -> List Tok -> Result ParseError ( STerm, List Tok )
parseDotChain lineNum base toks =
    case toks of
        TDot :: TIdent fieldName :: rest ->
            parseDotChain lineNum (SFieldAccess base fieldName) rest

        _ ->
            Ok ( base, toks )


parseAtom : Int -> List Tok -> Result ParseError ( STerm, List Tok )
parseAtom lineNum toks =
    case toks of
        THole name :: rest ->
            Ok ( SHole name, rest )

        TIdent "Prop" :: rest ->
            Ok ( SSort Term.LProp, rest )

        TIdent "Type" :: TNumber n :: rest ->
            if n < Levels.limit then
                Ok ( SSort (Term.LType n), rest )

            else
                Err { line = lineNum, message = "Invalid universe level " ++ String.fromInt n ++ "." }

        TLiteral value :: rest ->
            Ok ( SLiteral value, rest )

        TNumber n :: rest ->
            Ok ( SInt n, rest )

        TAddition "-" :: rest ->
            parsePostfix lineNum rest |> Result.map (Tuple.mapFirst SNegate)

        TIdent "Type" :: ((TIdent name :: more) as rest) ->
            case LevelSyntax.expression (SVar name) of
                Just expr ->
                    Ok ( SLevel expr, more )

                Nothing ->
                    Ok ( SSort (Term.LType 0), rest )

        TIdent "Type" :: ((TLParen :: _) as rest) ->
            -- A parenthesized argument after bare Type may be an ordinary
            -- term in the enclosing application. Only consume level syntax.
            parseAtom lineNum rest
                |> Result.map
                    (\( arg, more ) ->
                        case LevelSyntax.expression arg of
                            Just expr ->
                                ( SLevel expr, more )

                            Nothing ->
                                ( SSort (Term.LType 0), rest )
                    )

        TIdent "Type" :: rest ->
            Ok ( SSort (Term.LType 0), rest )

        TIdent name :: rest ->
            Ok ( SVar name, rest )

        TLParen :: TRParen :: rest ->
            Ok ( SVar "TT", rest )

        TLParen :: rest ->
            parseTerm lineNum rest
                |> Result.andThen
                    (\( first, afterFirst ) ->
                        case afterFirst of
                            TRParen :: rem ->
                                Ok ( first, rem )

                            TComma :: secondToks ->
                                parseTerm lineNum secondToks
                                    |> Result.andThen
                                        (\( second, afterSecond ) ->
                                            case afterSecond of
                                                TRParen :: rem ->
                                                    Ok ( SPair first second, rem )

                                                TComma :: thirdToks ->
                                                    parseTerm lineNum thirdToks
                                                        |> Result.andThen
                                                            (\( third, afterThird ) ->
                                                                case afterThird of
                                                                    TRParen :: rem ->
                                                                        Ok ( STriple first second third, rem )

                                                                    _ ->
                                                                        Err { line = lineNum, message = "A tuple has two or three parts. For more, use a record." }
                                                            )

                                                _ ->
                                                    Err { line = lineNum, message = "Expected ')' closing pair" }
                                        )

                            _ ->
                                Err { line = lineNum, message = "Expected ')' or ',' in parenthesized expression" }
                    )

        TLBracket :: TRBracket :: rest ->
            Ok ( SList [], rest )

        TLBracket :: rest ->
            parseListElems lineNum rest []

        TLBrace :: TRBrace :: rest ->
            Ok ( SRecord [], rest )

        TLBrace :: TIdent recVar :: TPipe :: rest ->
            parseRecordFields lineNum rest []
                |> Result.map (\( fields, rem ) -> ( SRecordUpdate (SVar recVar) fields, rem ))

        TLBrace :: rest ->
            parseRecordFields lineNum rest []
                |> Result.map (\( fields, rem ) -> ( SRecord fields, rem ))

        _ ->
            Err { line = lineNum, message = "Expected term atom" }


parseRecordFields : Int -> List Tok -> List ( String, STerm ) -> Result ParseError ( List ( String, STerm ), List Tok )
parseRecordFields lineNum toks acc =
    case toks of
        TIdent fieldName :: TEq :: valToks ->
            parseTerm lineNum valToks
                |> Result.andThen
                    (\( val, rest ) ->
                        case rest of
                            TComma :: more ->
                                parseRecordFields lineNum more (( fieldName, val ) :: acc)

                            TRBrace :: rem ->
                                Ok ( List.reverse (( fieldName, val ) :: acc), rem )

                            _ ->
                                Err { line = lineNum, message = "Expected ',' or '}' in record" }
                    )

        _ ->
            Err { line = lineNum, message = "Expected 'field = value' in record" }


parseListElems : Int -> List Tok -> List STerm -> Result ParseError ( STerm, List Tok )
parseListElems lineNum toks acc =
    parseTerm lineNum toks
        |> Result.andThen
            (\( elem, rest ) ->
                case rest of
                    TComma :: afterComma ->
                        parseListElems lineNum afterComma (elem :: acc)

                    TRBracket :: rem ->
                        Ok ( SList (List.reverse (elem :: acc)), rem )

                    _ ->
                        Err { line = lineNum, message = "Expected ',' or ']' in list literal" }
            )



-- ====== TACTIC SCRIPT PARSER ======


{-| Parses an indented `by` tactic script supporting:
`intro`, `refl`, `exact`, `apply`, `rewrite`, `rewrite <-`, `induction`,
`cases`, `split`, `left`, `right`, `destruct <term> as <vs>`, `contradiction`,
`omega`, `generalize <term> as <var>`, `discriminate`, `injection <h> as <hs>`,
`simp`, `cong`, and `?hole`.
-}
parseTacticsString : Int -> String -> Result ParseError (List Tactic)
parseTacticsString baseLine body =
    let
        rawLines =
            String.lines body
                |> List.indexedMap (\i l -> ( baseLine + i, l ))
                |> List.filter (\( _, l ) -> not (String.isEmpty (String.trim l)) && not (String.startsWith "--" (String.trim l)))
    in
    parseTacticBlock rawLines
        |> Result.andThen
            (\( tactics, trailing ) ->
                case trailing of
                    [] ->
                        Ok tactics

                    ( row, _ ) :: _ ->
                        Err { line = row, message = "This line is outside the proof. Check the indentation of the preceding tactics." }
            )


parseTacticBlock : List ( Int, String ) -> Result ParseError ( List Tactic, List ( Int, String ) )
parseTacticBlock lines =
    case lines of
        [] ->
            Ok ( [], [] )

        ( _, first ) :: _ ->
            let
                baseIndent =
                    leadingSpaces first
            in
            parseTacticsAtIndent baseIndent lines []


parseTacticsAtIndent : Int -> List ( Int, String ) -> List Tactic -> Result ParseError ( List Tactic, List ( Int, String ) )
parseTacticsAtIndent baseIndent lines acc =
    case lines of
        [] ->
            Ok ( List.reverse acc, [] )

        ( lineNum, raw ) :: rest ->
            let
                ind =
                    leadingSpaces raw

                trimmed =
                    String.trim raw
            in
            if ind < baseIndent then
                Ok ( List.reverse acc, lines )

            else if String.startsWith "case " trimmed then
                Ok ( List.reverse acc, lines )

            else if trimmed == "let" then
                parseLocalProofs lineNum ind rest
                    |> Result.andThen
                        (\( facts, afterIn ) ->
                            parseTacticsAtIndent baseIndent afterIn (List.reverse facts ++ acc)
                        )

            else if String.startsWith "induction " trimmed then
                let
                    varName =
                        String.dropLeft (String.length "induction ") trimmed |> String.trim
                in
                parseCaseArms ind rest []
                    |> Result.andThen
                        (\( arms, afterArms ) ->
                            parseTacticsAtIndent baseIndent afterArms (TAt lineNum (TInduction varName arms) :: acc)
                        )

            else if String.startsWith "cases " trimmed then
                parseBinding lineNum (String.dropLeft (String.length "cases ") trimmed)
                    |> Result.andThen
                        (\( expression, names ) ->
                            let
                                branches equality =
                                    parseCaseArms ind rest []
                                        |> Result.andThen
                                            (\( arms, afterArms ) ->
                                                parseTacticsAtIndent baseIndent afterArms (TAt lineNum (TCases expression equality arms) :: acc)
                                            )
                            in
                            case names of
                                [] ->
                                    branches Nothing

                                [ name ] ->
                                    branches (Just name)

                                _ ->
                                    Err { line = lineNum, message = "Give the equation one name after 'as'." }
                        )

            else if trimmed == "split" then
                parseCaseArms ind rest []
                    |> Result.andThen
                        (\( arms, afterArms ) ->
                            parseTacticsAtIndent baseIndent afterArms (TAt lineNum (TSplit arms) :: acc)
                        )

            else if List.member trimmed [ "exact", "apply", "rewrite", "rewrite <-", "cong", "destruct" ] then
                case indentedArgument ind rest [] of
                    ( ( row, first ) :: more, after ) ->
                        let
                            expression =
                                String.join "\n" (first :: List.map Tuple.second more)
                        in
                        parseSingleTactic row (trimmed ++ " " ++ expression)
                            |> Result.andThen (\tac -> parseTacticsAtIndent baseIndent after (TAt row tac :: acc))

                    ( [], _ ) ->
                        Err { line = lineNum, message = "Indent the expression below '" ++ trimmed ++ "'." }

            else
                parseSingleTactic lineNum trimmed
                    |> Result.andThen (\tac -> parseTacticsAtIndent baseIndent rest (TAt lineNum tac :: acc))


{-| Only a tactic waiting for an argument starts a continuation. A complete
tactic cannot swallow the next step, case arm or hole.
-}
indentedArgument : Int -> List ( Int, String ) -> List ( Int, String ) -> ( List ( Int, String ), List ( Int, String ) )
indentedArgument indent pending reversed =
    case pending of
        (( _, raw ) as current) :: rest ->
            if leadingSpaces raw > indent then
                indentedArgument indent rest (current :: reversed)

            else
                ( List.reverse reversed, pending )

        [] ->
            ( List.reverse reversed, [] )


{-| Local proof equations share the top-level grammar. Preserve blank
lines when dedenting so a failed nested tactic points at the right row.
-}
parseLocalProofs : Int -> Int -> List ( Int, String ) -> Result ParseError ( List Tactic, List ( Int, String ) )
parseLocalProofs line indent lines =
    let
        collect start pending previous column reversed =
            case pending of
                [] ->
                    Err { line = line, message = "Close this let with an aligned 'in' and the rest of the proof." }

                ( row, raw ) :: more ->
                    if leadingSpaces raw > indent then
                        if leadingSpaces raw < column then
                            Err { line = row, message = "Align this equation with the first local name." }

                        else
                            collect start more row column
                                (String.dropLeft column raw :: (List.repeat (row - previous - 1) "" ++ reversed))

                    else if leadingSpaces raw == indent && String.trim raw == "in" then
                        let
                            blocks =
                                splitTopLevelBlocks (String.join "\n" (List.reverse reversed))
                                    |> Tuple.first
                                    |> List.map (\b -> { b | startLine = b.startLine + start - 1 })
                        in
                        parseFacts blocks |> Result.map (\facts -> ( facts, more ))

                    else
                        Err { line = row, message = "I expected 'in' aligned with 'let'." }
    in
    case lines of
        ( row, first ) :: _ ->
            if leadingSpaces first > indent then
                collect row lines (row - 1) (leadingSpaces first) []

            else
                Err { line = row, message = "Indent the first local proof below 'let'." }

        [] ->
            Err { line = line, message = "I expected an indented proof after 'let'." }


parseFacts : List RawBlock -> Result ParseError (List Tactic)
parseFacts blocks =
    case blocks of
        [] ->
            Ok []

        block :: rest ->
            let
                line =
                    block.startLine

                text =
                    String.join "\n" block.lines

                add name ty body remaining =
                    if isValueName name then
                        parseFacts remaining
                            |> Result.map ((::) (TAt line (TLet name ty body)))

                    else
                        Err { line = line, message = "A local proof needs a lowercase name." }
            in
            case splitTopLevelEquals text of
                Just ( lhs, value ) ->
                    if List.head (String.words value) == Just "by" then
                        Err { line = line, message = "Give this local proof a signature so 'by' has a goal." }

                    else
                        parseBody (line + newlineCount lhs) value
                            |> Result.andThen (\term -> add (String.trim lhs) Nothing (TermProof term) rest)

                Nothing ->
                    case splitOnce ":" text of
                        Just ( lhs, signature ) ->
                            let
                                name =
                                    String.trim lhs
                            in
                            Result.map2 Tuple.pair (parseTermString line signature) (equationAfter name block rest)
                                |> Result.andThen
                                    (\( ty, eq ) ->
                                        checkArguments eq.line (equationArguments ty eq.args)
                                            |> Result.andThen (\_ -> parseEquationBody Claim name ty eq)
                                            |> Result.andThen
                                                (\decl ->
                                                    case decl of
                                                        TheoremDecl fact ->
                                                            add name (Just ty) fact.proof eq.rest

                                                        _ ->
                                                            Err { line = line, message = "I expected a local proof." }
                                                )
                                    )

                        Nothing ->
                            Err { line = line, message = "I expected a local signature or an equation." }


parseCaseArms : Int -> List ( Int, String ) -> List CaseArm -> Result ParseError ( List CaseArm, List ( Int, String ) )
parseCaseArms parentIndent lines acc =
    case lines of
        [] ->
            Ok ( List.reverse acc, [] )

        ( lineNum, raw ) :: rest ->
            let
                ind =
                    leadingSpaces raw

                trimmed =
                    String.trim raw
            in
            if ind < parentIndent || not (String.startsWith "case " trimmed) then
                Ok ( List.reverse acc, lines )

            else
                let
                    afterCase =
                        String.dropLeft (String.length "case ") trimmed
                in
                case splitOnce "->" afterCase of
                    Nothing ->
                        Err { line = lineNum, message = "Expected '->' in tactic case arm: " ++ trimmed }

                    Just ( headStr, inlineBody ) ->
                        case String.words (String.trim headStr) of
                            [] ->
                                Err { line = lineNum, message = "Missing constructor name in tactic case arm" }

                            ctorName :: binders ->
                                let
                                    trimmedInline =
                                        String.trim inlineBody
                                in
                                if not (String.isEmpty trimmedInline) then
                                    parseInlineTactics lineNum trimmedInline
                                        |> Result.andThen
                                            (\tacs ->
                                                parseCaseArms parentIndent
                                                    rest
                                                    ({ ctorName = ctorName, binders = binders, tactics = tacs } :: acc)
                                            )

                                else
                                    parseTacticBlock rest
                                        |> Result.andThen
                                            (\( tacs, afterBody ) ->
                                                parseCaseArms parentIndent
                                                    afterBody
                                                    ({ ctorName = ctorName, binders = binders, tactics = tacs } :: acc)
                                            )


parseInlineTactics : Int -> String -> Result ParseError (List Tactic)
parseInlineTactics lineNum str =
    let
        parts =
            Literal.splitSteps str |> List.map String.trim |> List.filter (not << String.isEmpty)
    in
    List.foldr
        (\part accRes ->
            Result.map2 (::) (parseSingleTactic lineNum part |> Result.map (TAt lineNum)) accRes
        )
        (Ok [])
        parts


parseSingleTactic : Int -> String -> Result ParseError Tactic
parseSingleTactic lineNum line =
    if line == "refl" then
        Ok TRefl

    else if line == "simp" then
        Ok (TSimp [])

    else if String.startsWith "simp [" line then
        parseTermString lineNum (String.dropLeft 5 line)
            |> Result.andThen
                (\term ->
                    case term of
                        SList entries ->
                            Ok (TSimp entries)

                        _ ->
                            Err { line = lineNum, message = "Use simp [definition, lemma] or simp on its own." }
                )

    else if line == "left" then
        Ok TLeft

    else if line == "right" then
        Ok TRight

    else if line == "contradiction" then
        Ok TContradiction

    else if line == "omega" then
        Ok TOmega

    else if line == "auto" then
        Ok TAuto

    else if line == "decide" then
        Ok TDecide

    else if String.startsWith "?" line then
        let
            hName =
                String.dropLeft 1 line |> String.trim
        in
        Ok (THoleTactic (if String.isEmpty hName then "_" else hName))

    else if String.startsWith "intro " line then
        Ok (TIntro (String.words (String.dropLeft 6 line)))

    else if String.startsWith "exact " line then
        parseTermString lineNum (String.dropLeft 6 line) |> Result.map TExact

    else if String.startsWith "apply " line then
        parseTermString lineNum (String.dropLeft 6 line) |> Result.map TApply

    else if String.startsWith "rewrite <- " line then
        parseTermString lineNum (String.dropLeft 11 line) |> Result.map (TRewrite True)

    else if String.startsWith "rewrite " line then
        parseTermString lineNum (String.dropLeft 8 line) |> Result.map (TRewrite False)

    else if String.startsWith "discriminate " line then
        Ok (TDiscriminate (String.trim (String.dropLeft 13 line)))

    else if String.startsWith "cong " line then
        parseTermString lineNum (String.dropLeft 5 line) |> Result.map TCong

    else if String.startsWith "destruct " line then
        parseBinding lineNum (String.dropLeft 9 line) |> Result.map (\( term, names ) -> TDestruct term names)

    else if String.startsWith "injection " line then
        let
            rest =
                String.dropLeft 10 line |> String.trim
        in
        case splitOnce " as " rest of
            Just ( h, vars ) ->
                Ok (TInjection (String.trim h) (String.words vars))

            Nothing ->
                Ok (TInjection rest [])

    else if String.startsWith "generalize " line then
        let
            rest =
                String.dropLeft 11 line |> String.trim
        in
        case splitOnce " as " rest of
            Just ( exprStr, varName ) ->
                parseTermString lineNum exprStr
                    |> Result.map (\e -> TGeneralize e (String.trim varName))

            Nothing ->
                Err { line = lineNum, message = "Expected 'generalize <expr> as <var>'" }

    else
        Err { line = lineNum, message = "Unknown tactic: " ++ line }



-- ====== STRING HELPERS ======


leadingSpaces : String -> Int
leadingSpaces str =
    let
        go cs n =
            case cs of
                ' ' :: rest ->
                    go rest (n + 1)

                '\t' :: rest ->
                    go rest (n + 4)

                _ ->
                    n
    in
    go (String.toList str) 0


isLowerIdent : String -> Bool
isLowerIdent s =
    case String.uncons s of
        Just ( c, _ ) ->
            Char.isLower c

        Nothing ->
            False


isWhitespaceChar : String -> Bool
isWhitespaceChar s =
    s == " " || s == "\t" || s == "\n" || s == "\r"


{-| Split on the token so a string literal containing " as " remains intact.
-}
parseBinding : Int -> String -> Result ParseError ( STerm, List String )
parseBinding row input =
    let
        names tokens reversed =
            case tokens of
                [] ->
                    Ok (List.reverse reversed)

                TIdent name :: rest ->
                    names rest (name :: reversed)

                _ ->
                    Err { line = row, message = "Give each field a name or '_' after 'as'." }

        finish expression fields =
            parseTerm row (List.reverse expression)
                |> Result.andThen
                    (\( term, extra ) ->
                        if List.isEmpty extra then
                            Result.map (Tuple.pair term) (names fields [])

                        else
                            Err { line = row, message = "I expected a single expression before 'as'." }
                    )

        split tokens reversed =
            case tokens of
                [] ->
                    finish reversed []

                [ TIdent "as" ] ->
                    Err { line = row, message = "Give a name after 'as'." }

                TIdent "as" :: fields ->
                    finish reversed fields

                token :: rest ->
                    split rest (token :: reversed)
    in
    tokenize row input |> Result.andThen (\tokens -> split tokens [])


splitOnce : String -> String -> Maybe ( String, String )
splitOnce sep str =
    case String.indexes sep str of
        idx :: _ ->
            Just
                ( String.left idx str
                , String.dropLeft (idx + String.length sep) str
                )

        [] ->
            Nothing


{-| Split on the first top-level assignment outside comments and literals.
Using the source pieces directly avoids mixing character and UTF-16 offsets.
-}
splitTopLevelEquals : String -> Maybe ( String, String )
splitTopLevelEquals str =
    let
        go remaining depth rev =
            case remaining of
                [] ->
                    Nothing

                c :: rest ->
                    if List.member c [ '=', '/', '<', '>' ] && List.head rest == Just '=' then
                        go (List.drop 1 rest) depth ('=' :: c :: rev)

                    else if c == '=' && depth == 0 then
                        Just ( String.fromList (List.reverse rev), String.fromList rest )

                    else if List.member c [ '(', '[', '{' ] then
                        go rest (depth + 1) (c :: rev)

                    else if List.member c [ ')', ']', '}' ] then
                        go rest (max 0 (depth - 1)) (c :: rev)

                    else
                        case Literal.take remaining of
                            Just token ->
                                go token.after depth (List.reverse (String.toList token.raw) ++ rev)

                            Nothing ->
                                go rest depth (c :: rev)
    in
    go (String.toList str) 0 []

module FormElm.Hole exposing (Site, inspect, lineSuffix)

{-| A suggestion is a proposed source edit. The caller must reparse and
verify the changed source in the same project. Failure to do so leaves
the goal visible without a replacement.
-}

import FormElm.Parse as Parse


type alias Site =
    { token : String
    , line : Int
    , column : Int
    , facts : List String
    , goal : String
    , suggestion : Maybe String
    }


{-| Only a trailing location belongs to the tactic. The goal itself
can mention a literal containing "(line 7)".
-}
lineSuffix : String -> Maybe Int
lineSuffix text =
    let
        message =
            if String.endsWith "." text then
                String.dropRight 1 text

            else
                text
    in
    if String.endsWith ")" message then
        String.indexes " (line " message
            |> List.reverse
            |> List.head
            |> Maybe.andThen (\pos -> String.slice (pos + 7) -1 message |> String.toInt)

    else
        Nothing


inspect : (String -> Bool) -> String -> Int -> String -> Maybe Site
inspect accepts source startLine message =
    let
        at indicated ( offset, token ) =
            let
                before =
                    String.left offset source

                rows =
                    String.split "\n" before

                line =
                    List.length rows

                column =
                    1 + String.length (List.head (List.reverse rows) |> Maybe.withDefault "")
            in
            if line < startLine || not (indicated == token || (token == "?" && indicated == "?_")) then
                Nothing

            else
                Just ( line, column )

        describe name inTerm context =
            let
                facts =
                    context
                        |> List.take (List.length context - 2)
                        |> List.map String.trim

                target =
                    List.reverse context |> List.head |> Maybe.withDefault ""

                goal =
                    let
                        position =
                            " (line " ++ String.fromInt startLine ++ ")"

                        rendered =
                            String.dropLeft (String.length "  |- ") target
                    in
                    if String.endsWith position rendered then
                        String.dropRight (String.length position) rendered

                    else
                        rendered

                locate (( offset, token ) as entry) =
                    at name entry
                        |> Maybe.map
                            (\( line, column ) ->
                                let
                                    edit text =
                                        String.left offset source ++ text ++ String.dropLeft (offset + String.length token) source

                                    replacement =
                                        if String.startsWith "theorem " message then
                                            suggest (edit >> accepts) inTerm facts goal

                                        else
                                            Nothing
                                in
                                Site token line column facts goal replacement
                            )

                first entries =
                    case entries of
                        [] ->
                            Nothing

                        item :: rest ->
                            case locate item of
                                Just found ->
                                    Just found

                                Nothing ->
                                    first rest
            in
            if String.startsWith "  |- " target then
                first (Parse.holeSites source)

            else
                Nothing
    in
    case String.indexes "Hole ?" message of
        offset :: _ ->
            case String.dropLeft (offset + String.length "Hole ?") message |> String.lines of
                heading :: context ->
                    let
                        inTerm =
                            String.endsWith " in a term:" heading

                        name =
                            if inTerm then
                                String.dropRight (String.length " in a term:") heading

                            else
                                String.dropRight 1 heading
                    in
                    describe ("?" ++ name) inTerm context

                [] ->
                    Nothing

        _ ->
            Nothing


suggest : (String -> Bool) -> Bool -> List String -> String -> Maybe String
suggest accepts inTerm facts goal =
    let
        local fact =
            let
                binding =
                    if String.startsWith "(0 " fact || String.startsWith "(1 " fact then
                        String.dropLeft 3 fact |> String.dropRight 1

                    else
                        fact
            in
            case String.split " : " binding of
                name :: ty ->
                    if String.join " : " ty == goal && not (String.startsWith "$" name) then
                        Just
                            (if inTerm then
                                name

                             else
                                "exact " ++ name
                            )

                    else
                        Nothing

                _ ->
                    Nothing

        fallback =
            if inTerm then
                "by auto"

            else
                "auto"

        try candidates =
            case candidates of
                [] ->
                    Nothing

                text :: more ->
                    if accepts text then
                        Just text

                    else
                        try more
    in
    try (List.filterMap local (List.reverse facts) ++ [ fallback ])

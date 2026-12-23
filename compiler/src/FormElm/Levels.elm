module FormElm.Levels exposing (Instance, base, instance, key, limit, owner, reserved, valid)

{-| Canonical names for level instances of the standard families. Zero
retains the original prelude spelling. A level vector is sparse. Asking
for Type 500 does not need any of the intermediate universes.
-}


limit : Int
limit =
    1000000


type alias Instance =
    { family : String, member : String, levels : List Int }


owner : String -> Maybe ( String, Int )
owner member =
    let
        find families =
            case families of
                [] ->
                    Nothing

                ( family, count, ctors ) :: rest ->
                    if member == family || List.member member ctors then
                        Just ( family, count )

                    else
                        find rest
    in
    find
        [ ( "Eq", 1, [ "Refl" ] )
        , ( "List", 1, [ "Nil", "Cons" ] )
        , ( "Maybe", 1, [ "Nothing", "Just" ] )
        , ( "Result", 2, [ "Ok", "Err" ] )
        , ( "Pair", 2, [ "MkPair" ] )
        , ( "Triple", 3, [ "MkTriple" ] )
        ]


key : String -> List Int -> String
key member levels =
    if List.all ((==) 0) levels then
        member

    else
        "$u:" ++ member ++ ":" ++ String.join "," (List.map String.fromInt levels)


reserved : String -> Bool
reserved =
    String.startsWith "$u:"


valid : String -> Int -> Bool
valid family n =
    (n >= 0 && n < limit) || (n == -1 && family == "Eq")


instance : String -> Maybe Instance
instance name =
    if not (reserved name) then
        Nothing

    else
        case String.split ":" name of
            [ "$u", member, digits ] ->
                case owner member of
                    Just ( family, count ) ->
                        let
                            -- Valid levels have at most six decimal digits.
                            -- The special Prop level is written as "-1".
                            parseLevel token =
                                if String.length token <= 6 then
                                    String.toInt token

                                else
                                    Nothing

                            levels =
                                String.split "," digits |> List.filterMap parseLevel
                        in
                        if List.length levels == count && List.all (valid family) levels && key member levels == name then
                            Just (Instance family member levels)

                        else
                            Nothing

                    Nothing ->
                        Nothing

            _ ->
                Nothing


base : String -> String
base name =
    instance name |> Maybe.map .member |> Maybe.withDefault name

module FormElm.Sort exposing
    ( Instance
    , base
    , decode
    , digits
    , encode
    , fromNormal
    , instance
    , key
    , leq
    , name
    , normal
    , number
    , product
    , reserved
    , specialization
    , specialize
    , successor
    , valid
    , validArgument
    )

{-| The kernel stores closed levels as machine integers. Open levels and
arithmetic use the same binary normal form as the normalization proof.
Slots are local to each signature and never represented in generated Elm.
-}

import FormElm.CoreRules as Rules exposing (ULevel(..))
import FormElm.Integer as Integer exposing (Digits(..), Whole(..))
import FormElm.Kernel.Term exposing (Level(..))
import FormElm.Levels as Levels
import FormElm.Portable as Portable
import FormElm.Universe as Universe exposing (Normal(..))


digits : Int -> Maybe Digits
digits n =
    if n == 0 then
        Just One

    else if n < 0 || n >= Levels.limit then
        Nothing

    else
        case Portable.fromInt (n + 1) of
            Just (Positive d) ->
                Just d

            _ ->
                Nothing


number : Digits -> Int
number d =
    case d of
        One ->
            0

        _ ->
            case Portable.toInt (Positive d) of
                Just n ->
                    n - 1

                Nothing ->
                    Levels.limit


fromNormal : Normal -> Level
fromNormal form =
    case form of
        Form constant [] ->
            LType (number constant)

        _ ->
            LSymbolic form


normal : Level -> Maybe Normal
normal level =
    case level of
        LProp ->
            Nothing

        LType n ->
            digits n |> Maybe.map (Universe.Constant >> Universe.normalize)

        LSymbolic form ->
            Just form


valid : Level -> Bool
valid level =
    case level of
        LProp ->
            True

        LType n ->
            n >= 0 && n < Levels.limit

        LSymbolic (Form constant slots) ->
            let
                bounded slot =
                    case slot of
                        Nothing ->
                            True

                        Just d ->
                            Integer.noGreater (Positive d) (Positive constant)
            in
            number constant
                < Levels.limit
                && List.all bounded slots
                && (List.reverse slots |> List.head |> Maybe.withDefault Nothing)
                /= Nothing


fromRule : ULevel Normal -> Level
fromRule rule =
    case rule of
        UProp ->
            LProp

        UType form ->
            fromNormal form


successor : Level -> Level
successor level =
    case toRule level of
        Just rule ->
            fromRule (Universe.successor rule)

        Nothing ->
            level


toRule : Level -> Maybe (ULevel Normal)
toRule level =
    if level == LProp then
        Just UProp

    else
        Maybe.map UType (normal level)


product : Level -> Level -> Level
product a b =
    case Maybe.map2 Universe.product (toRule a) (toRule b) of
        Just rule ->
            fromRule rule

        Nothing ->
            LType -1


leq : Level -> Level -> Bool
leq a b =
    Maybe.map2 (Rules.uLeqWith Universe.leq) (toRule a) (toRule b)
        |> Maybe.withDefault False


name : List String -> Level -> String
name variables level =
    case level of
        LProp ->
            "Prop"

        LType n ->
            "Type " ++ String.fromInt n

        LSymbolic (Form constant slots) ->
            let
                show i d =
                    let
                        variable =
                            List.drop i variables |> List.head |> Maybe.withDefault ("u" ++ String.fromInt i)
                    in
                    if d == One then
                        variable

                    else
                        "(" ++ variable ++ " + " ++ String.fromInt (number d) ++ ")"

                terms =
                    List.indexedMap (\i -> Maybe.map (show i)) slots |> List.filterMap identity

                parts =
                    if List.member (Just constant) slots then
                        terms

                    else
                        String.fromInt (number constant) :: terms

                maximum a b =
                    "(max " ++ a ++ " " ++ b ++ ")"
            in
            case parts of
                [] ->
                    "Type " ++ String.fromInt (number constant)

                first :: rest ->
                    "Type " ++ List.foldl maximum first rest


{-| A decimal constant followed by one slot per variable up to the
last occurrence. The underscore stands for absence, distinct from zero.
Closed instances retain their original spelling.
-}
encode : Level -> String
encode level =
    case level of
        LProp ->
            "-1"

        LType n ->
            String.fromInt n

        LSymbolic (Form constant slots) ->
            let
                write =
                    number >> String.fromInt
            in
            String.join "." (write constant :: List.map (Maybe.map write >> Maybe.withDefault "_") slots)


decode : String -> Maybe Level
decode token =
    let
        parse s =
            if String.length s <= 6 then
                Portable.decimal s |> Maybe.andThen digits

            else
                Nothing

        slot s =
            if s == "_" then
                Just Nothing

            else
                Maybe.map Just (parse s)
    in
    if token == "-1" then
        Just LProp

    else
        case String.split "." token of
            head :: tail ->
                Maybe.map2 Form (parse head) (traverse slot tail)
                    |> Maybe.map fromNormal
                    |> Maybe.andThen
                        (\level ->
                            if valid level && encode level == token then
                                Just level

                            else
                                Nothing
                        )

            [] ->
                Nothing


traverse : (a -> Maybe b) -> List a -> Maybe (List b)
traverse f =
    List.foldr (\x acc -> Maybe.map2 (::) (f x) acc) (Just [])


type alias Instance =
    { family : String, member : String, levels : List Level }


reserved : String -> Bool
reserved name_ =
    Levels.reserved name_ || String.startsWith "$p:" name_


validArgument : String -> Level -> Bool
validArgument family level =
    valid level && (level /= LProp || family == "Eq")


key : String -> List Level -> String
key member levels =
    if List.all ((==) (LType 0)) levels then
        member

    else
        "$u:" ++ member ++ ":" ++ String.join "," (List.map encode levels)


instance : String -> Maybe Instance
instance global =
    if not (Levels.reserved global) then
        Nothing

    else if not (String.contains "." global) then
        let
            concrete n =
                if n == -1 then
                    LProp

                else
                    LType n
        in
        Levels.instance global
            |> Maybe.map (\i -> Instance i.family i.member (List.map concrete i.levels))

    else
        case String.split ":" global of
            [ "$u", member, vector ] ->
                case ( Levels.owner member, traverse decode (String.split "," vector) ) of
                    ( Just ( family, arity ), Just levels ) ->
                        if List.length levels == arity && List.all (validArgument family) levels && key member levels == global then
                            Just (Instance family member levels)

                        else
                            Nothing

                    _ ->
                        Nothing

            _ ->
                Nothing


specialize : String -> List Level -> String
specialize global arguments =
    if List.all ((==) (LType 0)) arguments then
        global

    else
        "$p:" ++ String.join "," (List.map encode arguments) ++ ":" ++ global


specialization : String -> Maybe ( String, List Level )
specialization global =
    if not (String.startsWith "$p:" global) then
        Nothing

    else
        case String.split ":" global of
            "$p" :: vector :: parts ->
                let
                    member =
                        String.join ":" parts
                in
                case traverse decode (String.split "," vector) of
                    Just levels ->
                        if String.isEmpty member || reserved member || List.member LProp levels || specialize member levels /= global then
                            Nothing

                        else
                            Just ( member, levels )

                    Nothing ->
                        Nothing

            _ ->
                Nothing


base : String -> String
base global =
    if Levels.reserved global then
        instance global |> Maybe.map .member |> Maybe.withDefault global

    else
        specialization global |> Maybe.map Tuple.first |> Maybe.withDefault global

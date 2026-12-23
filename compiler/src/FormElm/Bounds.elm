module FormElm.Bounds exposing (check)

{-| The model uses mathematical integers. Elm can realize these operations
exactly on the portable range. Check every intermediate before projection,
including unused let bindings and arguments. A variable has the full range
until a branch guard or a let value establishes a tighter interval.

Use core variables so the same check covers lifted and generated code,
and a nested binder can never inherit a fact about a different variable.

-}

import Dict exposing (Dict)
import FormElm.Characters as Characters
import FormElm.Kernel as K
import FormElm.Kernel.Term exposing (Term(..))
import FormElm.Machine as Machine
import FormElm.Portable exposing (limit)


type alias Range =
    { low : Int, high : Int }


full : Range
full =
    Range -limit limit


type alias Slot =
    ( Int, String )


type alias Context =
    { depth : Int
    , known : Dict Slot Range
    , sums : Dict ( Int, Int ) ( Maybe Int, Maybe Int )
    }


check : K.DefDecl -> Result String K.DefDecl
check def =
    infer { depth = 0, known = Dict.empty, sums = Dict.empty } def.body
        |> Result.map (always def)


enter : Range -> Context -> Context
enter range ctx =
    { ctx
        | depth = ctx.depth + 1
        , known =
            if range == full then
                ctx.known

            else
                Dict.insert ( ctx.depth, "" ) range ctx.known
    }


slot : Context -> Term -> Maybe Slot
slot ctx term =
    case term of
        Var i ->
            Just ( ctx.depth - 1 - i, "" )

        App (Global key) (Var i) ->
            if key == Characters.value "length" then
                Just ( ctx.depth - 1 - i, key )

            else
                Nothing

        _ ->
            Nothing


get : Context -> Slot -> Range
get ctx (( _, measure ) as key) =
    let
        fallback =
            if measure == Characters.value "length" then
                Range 0 limit

            else
                full
    in
    Dict.get key ctx.known |> Maybe.withDefault fallback


textLength : Context -> Term -> Range
textLength ctx arg =
    case arg of
        Var i ->
            get ctx ( ctx.depth - 1 - i, Characters.value "length" )

        _ ->
            case Characters.units arg of
                Just n ->
                    Range n n

                Nothing ->
                    Range 0 limit


hull : Range -> Range -> Range
hull x y =
    Range (min x.low y.low) (max x.high y.high)


narrow : Context -> Bool -> Term -> Context
narrow ctx truth test =
    let
        compare key left right =
            case ( slot ctx left, slot ctx right ) of
                ( Just i, Just j ) ->
                    let
                        x =
                            get ctx i

                        y =
                            get ctx j
                    in
                    range key i True y |> (\c -> rangeIn c key j False x)

                ( Just i, _ ) ->
                    case infer ctx right of
                        Ok y ->
                            range key i True y

                        Err _ ->
                            ctx

                ( _, Just i ) ->
                    case infer ctx left of
                        Ok x ->
                            range key i False x

                        Err _ ->
                            ctx

                _ ->
                    ctx

        range =
            rangeIn ctx

        rangeIn c key i onLeft other =
            let
                old =
                    get c i

                bound lo hi =
                    let
                        next =
                            Range (max old.low lo) (min old.high hi)
                    in
                    if next.low > next.high then
                        c

                    else
                        { c | known = Dict.insert i next c.known }

                delta =
                    if truth == (key == Machine.value "below") then
                        1

                    else
                        0
            in
            if key == Machine.value "equal" then
                if truth then
                    bound other.low other.high

                else if other.low == other.high && other.low == old.low then
                    bound (old.low + 1) limit

                else if other.low == other.high && other.high == old.high then
                    bound -limit (old.high - 1)

                else
                    c

            else if key == Machine.value "below" || key == Machine.value "noGreater" then
                if truth == onLeft then
                    bound -limit (other.high - delta)

                else
                    bound (other.low + delta) limit

            else
                c
    in
    case test of
        App (Global "notBool") inner ->
            narrow ctx (not truth) inner

        App (App (Global key) a) b ->
            if (key == "andBool" && truth) || (key == "orBool" && not truth) then
                narrow (narrow ctx truth a) truth b

            else
                compare key a b
                    |> rememberSum key truth a b
                    |> rememberSum key (not truth) b a

        _ ->
            ctx


{-| The comparison x <= ceiling - y bounds x + y even though each
operand varies. Use binder levels, so a new local cannot reuse the fact.
The comparison itself has already passed its own range check.
-}
rememberSum : String -> Bool -> Term -> Term -> Context -> Context
rememberSum key upper left right ctx =
    case ( left, right ) of
        ( Var i, App (App (Global minus) bound) (Var j) ) ->
            if (key == Machine.value "below" || key == Machine.value "noGreater") && minus == Machine.value "subtract" then
                case infer ctx bound of
                    Ok r ->
                        let
                            add previous =
                                let
                                    ( lo, hi ) =
                                        Maybe.withDefault ( Nothing, Nothing ) previous
                                in
                                if upper then
                                    Just ( lo, Just r.high )

                                else
                                    Just ( Just r.low, hi )
                        in
                        { ctx | sums = Dict.update (sumKey ctx i j) add ctx.sums }

                    Err _ ->
                        ctx

            else
                ctx

        _ ->
            ctx


sumKey : Context -> Int -> Int -> ( Int, Int )
sumKey ctx i j =
    ( ctx.depth - 1 - max i j, ctx.depth - 1 - min i j )


sumRange : Context -> Term -> Term -> Range -> Range
sumRange ctx left right total =
    case ( left, right ) of
        ( Var i, Var j ) ->
            case Dict.get (sumKey ctx i j) ctx.sums of
                Just ( lo, hi ) ->
                    Range
                        (Maybe.map (max total.low) lo |> Maybe.withDefault total.low)
                        (Maybe.map (min total.high) hi |> Maybe.withDefault total.high)

                Nothing ->
                    total

        _ ->
            total


infer : Context -> Term -> Result String Range
infer ctx term =
    let
        visit =
            infer ctx

        binary key left right x y =
            if key == Machine.count "multiply" then
                let
                    a =
                        x.low * y.low

                    b =
                        x.low * y.high

                    c =
                        x.high * y.low

                    d =
                        x.high * y.high
                in
                exact "*" (Range (min (min a b) (min c d)) (max (max a b) (max c d)))

            else if key == Machine.count "length" then
                Ok (Range 0 limit)

            else if key == Machine.value "add" then
                exact "+" (sumRange ctx left right (Range (x.low + y.low) (x.high + y.high)))

            else if key == Machine.value "subtract" then
                exact "-" (Range (x.low - y.high) (x.high - y.low))

            else if key == Machine.value "minimum" then
                Ok (Range (min x.low y.low) (min x.high y.high))

            else if key == Machine.value "maximum" then
                Ok (Range (max x.low y.low) (max x.high y.high))

            else
                Ok full

        partial name =
            if name == Machine.count "multiply" then
                Err "Give both arguments to multiplication so I can check their bounds."

            else if name == Machine.count "toInt" then
                Err "Give String.toInt its input so I can check its length."

            else if name == Machine.value "add" || name == Machine.value "subtract" then
                Err "Give both arguments to integer addition or subtraction so I can check their bounds."

            else
                Ok full
    in
    case term of
        Var i ->
            Ok (get ctx ( ctx.depth - 1 - i, "" ))

        Global key ->
            if key == Machine.value "ZeroInt" then
                Ok (Range 0 0)

            else
                partial key

        App (App (Global key) x) y ->
            Result.map2 Tuple.pair
                (visit x)
                (visit y)
                |> Result.andThen (\( a, b ) -> binary key x y a b)

        App (Global key) arg ->
            if key == Characters.value "length" then
                visit arg |> Result.map (always (textLength ctx arg))

            else if key == Characters.value "code" then
                visit arg |> Result.map (always (Range 0 0x0010FFFF))

            else if key == Machine.count "toInt" then
                -- Elm's decimal parser adds the character code before
                -- subtracting the code for zero. Fifteen digits leave
                -- room for every intermediate, including the raw code.
                if (textLength ctx arg).high <= 15 then
                    visit arg |> Result.map (always full)

                else
                    Err "Guard String.toInt with String.length of at most 15 to keep every decimal step exact."

            else if key == Machine.value "negate" then
                visit arg |> Result.map (\r -> Range -r.high -r.low)

            else if key == Machine.value "Positive" || key == Machine.value "Negative" then
                Machine.literal term
                    |> Maybe.map (\n -> Range n n)
                    |> Result.fromMaybe "This integer is outside the exact Elm range."

            else
                Result.map2 always (partial key) (visit arg)

        App fn arg ->
            Result.map2 (\_ _ -> full) (visit fn) (visit arg)

        Let _ _ value body ->
            visit value |> Result.andThen (\r -> infer (enter r ctx) body)

        Lam _ _ _ body ->
            infer (enter full ctx) body |> Result.map (always full)

        Rec r ->
            case ( r.indName, r.minors ) of
                ( "Bool", [ no, yes ] ) ->
                    visit r.major
                        |> Result.andThen
                            (\_ ->
                                Result.map2 hull
                                    (infer (narrow ctx False r.major) no)
                                    (infer (narrow ctx True r.major) yes)
                            )

                _ ->
                    List.foldl (\minor acc -> Result.map2 (\_ _ -> full) acc (visit minor)) (visit r.major) r.minors
                        |> Result.map (always full)

        Sort _ ->
            Ok full

        Pi _ _ _ _ ->
            Ok full

        _ ->
            Err "I cannot bound arithmetic in a quotient."


exact : String -> Range -> Result String Range
exact op range =
    if range.low < -limit || range.high > limit then
        Err ("Integer '" ++ op ++ "' may exceed the exact Elm range. Guard the operands so the result fits between -9007199254740991 and 9007199254740991.")

    else
        Ok range

module FormElm.Bounds exposing (check)

{-| The model uses mathematical integers. Elm can realize these operations
exactly on the portable range. Check every intermediate before projection,
including unused let bindings and arguments. A variable has the full range
until a branch guard or a let value establishes a tighter interval.

Use core variables so the same check covers lifted and generated code,
and a nested binder can never inherit a fact about a different variable.

-}

import Dict exposing (Dict)
import FormElm.Kernel as K exposing (Term(..))
import FormElm.Machine as Machine
import FormElm.Portable exposing (limit)


type alias Range =
    { low : Int, high : Int }


full : Range
full =
    Range -limit limit


type alias Context =
    { depth : Int, known : Dict Int Range }


check : K.DefDecl -> Result String K.DefDecl
check def =
    infer { depth = 0, known = Dict.empty } def.body
        |> Result.map (always def)


enter : Range -> Context -> Context
enter range ctx =
    { depth = ctx.depth + 1
    , known =
        if range == full then
            ctx.known

        else
            Dict.insert ctx.depth range ctx.known
    }


get : Context -> Int -> Range
get ctx i =
    Dict.get (ctx.depth - 1 - i) ctx.known |> Maybe.withDefault full


hull : Range -> Range -> Range
hull x y =
    Range (min x.low y.low) (max x.high y.high)


narrow : Context -> Bool -> Term -> Context
narrow ctx truth test =
    let
        compare key left right =
            case ( left, right ) of
                ( Var i, Var j ) ->
                    let
                        x =
                            get ctx i

                        y =
                            get ctx j
                    in
                    range key i True y |> (\c -> rangeIn c key j False x)

                ( Var i, _ ) ->
                    case infer ctx right of
                        Ok y ->
                            range key i True y

                        Err _ ->
                            ctx

                ( _, Var i ) ->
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
                        { c | known = Dict.insert (c.depth - 1 - i) next c.known }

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

        _ ->
            ctx


infer : Context -> Term -> Result String Range
infer ctx term =
    let
        visit =
            infer ctx

        binary key x y =
            if key == Machine.value "add" then
                exact "+" (Range (x.low + y.low) (x.high + y.high))

            else if key == Machine.value "subtract" then
                exact "-" (Range (x.low - y.high) (x.high - y.low))

            else if key == Machine.value "minimum" then
                Ok (Range (min x.low y.low) (min x.high y.high))

            else if key == Machine.value "maximum" then
                Ok (Range (max x.low y.low) (max x.high y.high))

            else
                Ok full

        partial name =
            if name == Machine.value "add" || name == Machine.value "subtract" then
                Err "Give both arguments to integer addition or subtraction so I can check their bounds."

            else
                Ok full
    in
    case term of
        Var i ->
            Ok (get ctx i)

        Global key ->
            if key == Machine.value "ZeroInt" then
                Ok (Range 0 0)

            else
                partial key

        App (App (Global key) x) y ->
            Result.map2 Tuple.pair
                (visit x)
                (visit y)
                |> Result.andThen (\( a, b ) -> binary key a b)

        App (Global key) arg ->
            if key == Machine.value "negate" then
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

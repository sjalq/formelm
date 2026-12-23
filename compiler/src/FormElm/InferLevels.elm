module FormElm.InferLevels exposing (instance)

{-| Match a signature against known arguments and the expected result.
Every occurrence u+k bounded by t imposes u <= t-k. Take the pointwise
minimum of these upper bounds, dropping absent or negative components.
The greatest candidate satisfies every solvable maximum equation, by
monotonicity. Unconstrained variables default to zero. The kernel checks
the resulting instance against the actual arguments.
-}

import FormElm.Integer exposing (Digits)
import FormElm.Kernel.Term as Term exposing (Level(..), Term(..))
import FormElm.Sort as Sorts
import FormElm.Universe exposing (Normal(..))


type alias Constraints =
    List ( Normal, Normal )


instance : String -> Int -> Term -> List (Maybe Term) -> Maybe Term -> String
instance name arity signature actual expected =
    let
        match ty terms acc =
            case ( ty, terms ) of
                ( Pi _ _ domain result, arg :: rest ) ->
                    match result rest (learn domain arg acc)

                _ ->
                    learn ty expected acc

        constraints =
            match signature actual []

        solve i =
            let
                bound ( Form _ slots, target ) =
                    Term.listGet i slots
                        |> Maybe.andThen identity
                        |> Maybe.andThen (\amount -> lower (Sorts.number amount) target)
            in
            case List.filterMap bound constraints of
                [] ->
                    LType 0

                first :: rest ->
                    List.foldl meet first rest |> Sorts.fromNormal
    in
    Sorts.specialize name (List.map solve (List.range 0 (arity - 1)))


learn : Term -> Maybe Term -> Constraints -> Constraints
learn template actual acc =
    case ( template, actual ) of
        ( Sort (LSymbolic form), Just (Sort level) ) ->
            case Sorts.normal level of
                Just target ->
                    ( form, target ) :: acc

                Nothing ->
                    acc

        ( Pi _ _ a b, Just (Pi _ _ x y) ) ->
            acc |> learn a (Just x) |> learn b (Just y)

        ( App f a, Just (App g x) ) ->
            acc |> learn f (Just g) |> learn a (Just x)

        ( Global f, Just (Global g) ) ->
            let
                args key =
                    case Sorts.instance key of
                        Just family ->
                            family.levels

                        Nothing ->
                            Sorts.specialization key |> Maybe.map Tuple.second |> Maybe.withDefault []
            in
            if Sorts.reserved f && Sorts.base f == Sorts.base g then
                List.foldl (\( a, b ) -> learn (Sort a) (Just (Sort b)))
                    acc
                    (List.map2 Tuple.pair (args f) (args g))

            else
                acc

        _ ->
            acc


trim : List (Maybe Digits) -> List (Maybe Digits)
trim slots =
    let
        drop reversed =
            case reversed of
                Nothing :: rest ->
                    drop rest

                _ ->
                    List.reverse reversed
    in
    drop (List.reverse slots)


lower : Int -> Normal -> Maybe Normal
lower amount (Form base slots) =
    let
        step d =
            Sorts.digits (Sorts.number d - amount)
    in
    step base |> Maybe.map (\b -> Form b (trim (List.map (Maybe.andThen step) slots)))


meet : Normal -> Normal -> Normal
meet (Form a xs) (Form b ys) =
    let
        smaller i j =
            if Sorts.number i <= Sorts.number j then
                i

            else
                j
    in
    Form (smaller a b) (trim (List.map2 (Maybe.map2 smaller) xs ys))

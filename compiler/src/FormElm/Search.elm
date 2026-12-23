module FormElm.Search exposing
    ( Failure(..)
    , Progress(..)
    , Search
    , andThen
    , choose
    , defaultSteps
    , explore
    , first
    , fromMaybe
    , map
    , miss
    , reductionLimit
    , run
    , runWith
    , step
    , succeed
    , traverse
    )

{-| Only the remaining allowance survives a failed alternative. Each
candidate closes over its own immutable context and substitution.
Reduction is metered separately by the kernel.
-}


defaultSteps : Int
defaultSteps =
    512


type Failure
    = Unsolved
    | Exhausted
    | Reduction


type Search a
    = Search (Int -> ( Int, Result Failure a ))


run : Int -> Search a -> Result Failure a
run steps search =
    Tuple.second (runWith steps search)


runWith : Int -> Search a -> ( Int, Result Failure a )
runWith steps (Search search) =
    search steps


succeed : a -> Search a
succeed value =
    Search (\steps -> ( steps, Ok value ))


miss : Search a
miss =
    Search (\steps -> ( steps, Err Unsolved ))


reductionLimit : Search a
reductionLimit =
    Search (\steps -> ( steps, Err Reduction ))


fromMaybe : Maybe a -> Search a
fromMaybe value =
    case value of
        Just found ->
            succeed found

        Nothing ->
            miss


type Progress state a
    = Continue state
    | Stop (Maybe a)


{-| A worklist can use the same counter without growing the call stack.
-}
explore : (state -> Progress state a) -> state -> Search a
explore expand initial =
    let
        loop state steps =
            if steps <= 0 then
                ( 0, Err Exhausted )

            else
                case expand state of
                    Stop result ->
                        ( steps - 1, Result.fromMaybe Unsolved result )

                    Continue next ->
                        loop next (steps - 1)
    in
    Search (loop initial)


step : (() -> Search a) -> Search a
step attempt =
    Search
        (\steps ->
            if steps <= 0 then
                ( 0, Err Exhausted )

            else
                let
                    (Search search) =
                        attempt ()
                in
                search (steps - 1)
        )


choose : (a -> Search b) -> List a -> Search b
choose attempt candidates =
    let
        loop failure remaining steps =
            case remaining of
                [] ->
                    ( steps, Err failure )

                item :: rest ->
                    let
                        (Search search) =
                            attempt item

                        ( left, result ) =
                            search steps
                    in
                    case result of
                        Err Unsolved ->
                            loop failure rest left

                        Err Reduction ->
                            loop Reduction rest left

                        _ ->
                            ( left, result )
    in
    Search (loop Unsolved candidates)


first : List (() -> Search a) -> Search a
first =
    choose (\attempt -> attempt ())


andThen : (a -> Search b) -> Search a -> Search b
andThen next (Search previous) =
    Search
        (\steps ->
            case previous steps of
                ( left, Ok value ) ->
                    let
                        (Search search) =
                            next value
                    in
                    search left

                ( left, Err problem ) ->
                    ( left, Err problem )
        )


map : (a -> b) -> Search a -> Search b
map f =
    andThen (f >> succeed)


traverse : (a -> Search b) -> List a -> Search (List b)
traverse branch =
    List.foldr
        (\candidate rest ->
            branch candidate
                |> andThen (\proof -> map ((::) proof) rest)
        )
        (succeed [])

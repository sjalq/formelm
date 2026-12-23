module FormElm.Kernel.Quotation exposing (Quote, Stuck, collect, quoteList, quoteRec)

{-| One budget covers every sibling. Quote the fields of a neutral
recursor in order, starting each child with the fuel its predecessor
returned. The caller pays for the recursor itself.
-}

import FormElm.Kernel.Context exposing (Neutral, Value)
import FormElm.Kernel.Error exposing (KernelError)
import FormElm.Kernel.Term exposing (Level, RecApp, Term(..))


type alias Stuck =
    { indName : String
    , motiveLevel : Level
    , params : List Value
    , motive : Value
    , minors : List Value
    , indices : List Value
    , major : Neutral
    }


type alias Quote a =
    Int -> a -> Result KernelError ( Term, Int )


quoteList : Quote Value -> Int -> List Value -> Result KernelError ( List Term, Int )
quoteList quote fuel values =
    collect quote fuel values []


collect : Quote Value -> Int -> List Value -> List Term -> Result KernelError ( List Term, Int )
collect quote fuel values reversed =
    case values of
        [] ->
            Ok ( List.reverse reversed, fuel )

        value :: rest ->
            case quote fuel value of
                Err reason ->
                    Err reason

                Ok ( term, left ) ->
                    collect quote left rest (term :: reversed)


quoteRec : Quote Value -> Quote Neutral -> Int -> Stuck -> Result KernelError ( Term, Int )
quoteRec quote quoteNeutral fuel rec =
    let
        rebuild params motive minors indices ( major, left ) =
            ( Rec (RecApp rec.indName rec.motiveLevel params motive minors indices major), left )
    in
    quoteList quote fuel rec.params
        |> Result.andThen
            (\( params, afterParams ) ->
                quote afterParams rec.motive
                    |> Result.andThen
                        (\( motive, afterMotive ) ->
                            quoteList quote afterMotive rec.minors
                                |> Result.andThen
                                    (\( minors, afterMinors ) ->
                                        quoteList quote afterMinors rec.indices
                                            |> Result.andThen
                                                (\( indices, afterIndices ) ->
                                                    quoteNeutral afterIndices rec.major
                                                        |> Result.map (rebuild params motive minors indices)
                                                )
                                    )
                        )
            )

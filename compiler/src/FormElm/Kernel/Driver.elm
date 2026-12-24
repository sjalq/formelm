module FormElm.Kernel.Driver exposing (drive, walk)

{-| Bound the physical transitions separately from the semantic fuel
which the kernel can split, save or restore. Each level spends one
transition and permits two smaller walks. Stop at the first terminal
state. A walk of n levels can perform at most 2^n - 1 transitions,
using n host frames even for a deep chain of suspended continuations.
-}

import FormElm.Kernel.Iteration exposing (width)


walk : List Int -> (state -> Maybe state) -> state -> state
walk levels advance state =
    case levels of
        [] ->
            state

        _ :: smaller ->
            case advance state of
                Nothing ->
                    state

                Just next ->
                    walk smaller advance (walk smaller advance next)


{-| The largest portable count of transitions. The caller must reject
a state still pending when the walk ends.
-}
drive : (state -> Maybe state) -> state -> state
drive advance state =
    walk width advance state

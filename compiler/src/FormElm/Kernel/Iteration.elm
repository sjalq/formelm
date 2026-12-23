module FormElm.Kernel.Iteration exposing (Layer, branch, close, grow, width)

{-| A layer can call its continuation more than once. The number of
layers bounds the length of each path, independently of branching.
-}


type alias Layer a b =
    (a -> b) -> a -> b


{-| The last argument matters in strict Elm. A layer that returns a
value without using its continuation never builds the rest of the path.
-}
grow : Layer a b -> Layer a b -> Layer a b
grow layer part rest input =
    layer (part (part rest)) input


branch : List Int -> Layer a b -> Layer a b
branch levels layer =
    case levels of
        [] ->
            identity

        _ :: smaller ->
            grow layer (branch smaller layer)


{-| One more level doubles the path and adds one. There are at most
2^53 - 1 positive steps in a strictly decreasing portable Int.
-}
width : List Int
width =
    List.range 1 53


close : Layer a b -> Layer a b
close =
    branch width

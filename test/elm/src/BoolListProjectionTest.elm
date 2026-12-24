module BoolListProjectionTest exposing (main)

{-| A Boolean head is boxed in a list and unboxed for a branch.
An integer head still uses the direct primitive projection.
-}

-- CHECK: literal: [1,0,0]
-- CHECK: bound: [1,0,-1]
-- CHECK: integer: [37,-5,0]

import Html exposing (text)


literal : List Bool -> Int
literal flags =
    case flags of
        True :: _ ->
            1

        _ ->
            0


bound : List Bool -> Int
bound flags =
    case flags of
        first :: _ ->
            if first then
                1

            else
                0

        [] ->
            -1


integer : List Int -> Int
integer values =
    case values of
        first :: _ ->
            first

        [] ->
            0


main =
    let
        inputs =
            [ [ True, False ], [ False, True ], [] ]

        _ =
            Debug.log "literal" (List.map literal inputs)

        _ =
            Debug.log "bound" (List.map bound inputs)

        _ =
            Debug.log "integer" (List.map integer [ [ 37, 7 ], [ -5, 5 ], [] ])
    in
    text "done"

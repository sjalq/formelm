module FormElm.Kernel.NameTable exposing (Table(..), get, getAt, insert, insertAt)

{-| A route selects a bucket, with False going left and True going right.
The names in that bucket distinguish collisions. A bucket can have
children because one route can be a prefix of another.
-}


type Table a
    = Empty
    | Fork (List ( String, a )) (Table a) (Table a)


get : (String -> List Bool) -> String -> Table a -> Maybe a
get route key table =
    case table of
        Empty ->
            Nothing

        Fork _ _ _ ->
            getAt (route key) key table


getAt : List Bool -> String -> Table a -> Maybe a
getAt path key table =
    case table of
        Empty ->
            Nothing

        Fork entries left right ->
            case path of
                [] ->
                    find key entries

                bit :: rest ->
                    if bit then
                        getAt rest key right

                    else
                        getAt rest key left


find : String -> List ( String, a ) -> Maybe a
find key entries =
    case entries of
        [] ->
            Nothing

        ( name, value ) :: rest ->
            if key == name then
                Just value

            else
                find key rest


insert : (String -> List Bool) -> String -> a -> Table a -> Table a
insert route key value table =
    insertAt (route key) key value table


insertAt : List Bool -> String -> a -> Table a -> Table a
insertAt path key value table =
    case path of
        [] ->
            case table of
                Empty ->
                    Fork [ ( key, value ) ] Empty Empty

                Fork entries left right ->
                    Fork (( key, value ) :: entries) left right

        bit :: rest ->
            case table of
                Empty ->
                    if bit then
                        Fork [] Empty (insertAt rest key value Empty)

                    else
                        Fork [] (insertAt rest key value Empty) Empty

                Fork entries left right ->
                    if bit then
                        Fork entries left (insertAt rest key value right)

                    else
                        Fork entries (insertAt rest key value left) right

module FormElm.Kernel.NameIndex exposing (route, toList)

{-| Choose buckets for the kernel's name tables. Registration and lookup
are proved for every route, even when all names take the same path.
-}

import Array exposing (Array)
import Bitwise
import Dict
import FormElm.Kernel.NameTable exposing (Table(..))


route : String -> List Bool
route name =
    let
        -- Most names start with the same package and module. Sample
        -- the suffix in bounded time and compare full keys in NameTable.
        step char word =
            Bitwise.xor (Char.toCode char) (word * 33)

        index =
            String.foldl step (String.length name) (String.right 4 name)
    in
    Array.get (Bitwise.and index 511) paths |> Maybe.withDefault []


-- Reuse the immutable bit paths across all lookups and writes.
paths : Array (List Bool)
paths =
    Array.initialize 512
        (\index ->
            List.map (\mask -> Bitwise.and index mask /= 0)
                [ 1, 2, 4, 8, 16, 32, 64, 128, 256 ]
        )


{-| Proof search expects the original Dict order.
All writes of one key go to the same bucket. Within each bucket, visit
the oldest write first so the last write wins when forming the Dict.
-}
toList : Table a -> List ( String, a )
toList table =
    let
        collect current acc =
            case current of
                Empty ->
                    acc

                Fork entries left right ->
                    List.foldl (::) (collect left (collect right acc)) entries
    in
    Dict.toList (Dict.fromList (collect table []))

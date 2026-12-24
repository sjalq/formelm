module FormElm.SchemeWriteTest exposing (suite)

import Dict
import Expect
import FormElm.CoreRules exposing (Nat(..))
import FormElm.Kernel.NameIndex as NameIndex
import FormElm.Kernel.NameTable as Table
import FormElm.Kernel.Scheme as Scheme
import FormElm.Kernel.Term exposing (Level(..), Term(..))
import FormElm.Levels as Levels
import FormElm.Sort as Sorts
import FormElm.Universe as Universe exposing (Expr(..))
import Fuzz
import Test exposing (Test, describe, fuzz, test)


suite : Test
suite =
    let
        declare previous name ty body =
            let
                initial =
                    Dict.foldl (Table.insert NameIndex.route) Table.Empty previous
            in
            Scheme.declare initial name ty body |> Result.map NameIndex.toList

        u =
            Sorts.fromNormal (Universe.normalize (Parameter Zero))

        v =
            Sorts.fromNormal (Universe.normalize (Parameter (Succ Zero)))

        both =
            Sort (Sorts.product u v)
    in
    describe "Scheme declaration bounds"
        [ test "a monomorphic declaration leaves a stale bound at its own name" <|
            \_ ->
                let
                    old =
                        Dict.singleton "stale" [ 3 ]
                in
                declare old "stale" (Sort LProp) (Global "Triv")
                    |> Expect.equal (Ok (Dict.toList old))
        , test "only the body raises the first cost, only the signature uses the second slot" <|
            \_ ->
                declare Dict.empty "both" both (Sort (Sorts.successor u))
                    |> Expect.equal (Ok (Dict.toList (Dict.singleton "both" [ 2, 1 ])))
        , fuzz (Fuzz.intRange 1 (Levels.limit - 1)) "a referenced declaration contributes its cost and retains its bound" <|
            \cost ->
                let
                    old =
                        Dict.singleton "earlier" [ cost ]

                    body =
                        Global (Sorts.specialize "earlier" [ u ])
                in
                declare old "later" both body
                    |> Expect.equal (Ok (Dict.toList (Dict.insert "later" [ cost, 1 ] old)))
        , test "a skipped slot is reported before an escape" <|
            \_ ->
                declare Dict.empty "gap" (Sort v) (Sort u)
                    |> Expect.equal (Err "Unused universe parameter in the signature of gap.")
        , test "an escape is rejected even at zero arity" <|
            \_ ->
                declare Dict.empty "hidden" (Sort LProp) (Sort u)
                    |> Expect.equal (Err "A universe variable escapes the signature of hidden.")
        , test "a body cost reaching the level limit leaves no legal instance" <|
            \_ ->
                let
                    old =
                        Dict.singleton "earlier" [ Levels.limit - 1 ]

                    body =
                        Global (Sorts.specialize "earlier" [ Sorts.successor u ])
                in
                declare old "high" (Sort u) body
                    |> Expect.equal (Err "The universe parameters of high have no legal instance.")
        ]

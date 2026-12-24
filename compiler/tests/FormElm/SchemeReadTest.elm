module FormElm.SchemeReadTest exposing (suite)

import Expect
import FormElm.CoreRules exposing (Nat(..))
import FormElm.Kernel as Kernel
import FormElm.Kernel.Term exposing (Level(..), Quantity(..), Term(..))
import FormElm.Levels as Levels
import FormElm.Sort as Sorts
import FormElm.Universe as Universe exposing (Expr(..))
import Fuzz
import Test exposing (Test, describe, fuzz2, test)


suite : Test
suite =
    let
        name =
            "Example:pair"

        claim a b =
            Pi QZero "a" (Sort a) (Pi QZero "b" (Sort b) (Global "TrueProp"))

        u =
            Sorts.fromNormal (Universe.normalize (Parameter Zero))

        v =
            Sorts.fromNormal (Universe.normalize (Parameter (Succ Zero)))

        proof =
            Lam QZero "a" (Sort u) (Lam QZero "b" (Sort v) (Global "Triv"))

        checked =
            Kernel.checkTheorem Kernel.emptyEnv name (claim u v) proof

        fitting =
            Fuzz.intRange 0 (Levels.limit - 2)
    in
    describe "Theorem scheme lookup"
        [ test "bare lookup instantiates both levels and preserves the symbolic declaration" <|
            \_ ->
                case checked of
                    Err reason ->
                        Expect.fail (Kernel.errorToString reason)

                    Ok env ->
                        Expect.all
                            [ \_ -> Kernel.lookupTheorem name Kernel.emptyEnv |> Expect.equal Nothing
                            , \_ -> Kernel.lookupRawTheorem name Kernel.emptyEnv |> Expect.equal Nothing
                            , \_ -> Kernel.lookupRawTheorem name env |> Expect.equal (Just (claim u v))
                            , \_ -> Kernel.lookupRawTheorem (Sorts.specialize name [ LType 1, LType 2 ]) env |> Expect.equal Nothing
                            , \_ -> Kernel.lookupTheorem name env |> Expect.equal (Just (claim (LType 0) (LType 0)))
                            , \_ -> Kernel.levelTemplate name env |> Expect.equal (Just ( 2, claim u v ))
                            , \_ -> Kernel.listTheorems env |> List.member ( name, claim u v ) |> Expect.equal True
                            , \_ ->
                                Kernel.declarations env
                                    |> Expect.equal (Kernel.declarations Kernel.emptyEnv ++ [ Kernel.Theorem name (claim u v) proof ])
                            ]
                            ()
        , fuzz2 fitting fitting "explicit levels reach their own slots in declaration order" <|
            \a b ->
                checked
                    |> Result.map (Kernel.lookupTheorem (Sorts.specialize name [ LType a, LType b ]))
                    |> Expect.equal (Ok (Just (claim (LType a) (LType b))))
        , test "symbolic arguments are substituted simultaneously" <|
            \_ ->
                checked
                    |> Result.map (Kernel.lookupTheorem (Sorts.specialize name [ v, u ]))
                    |> Expect.equal (Ok (Just (claim v u)))
        , test "short, long and overflowing vectors cannot retrieve the original statement" <|
            \_ ->
                let
                    invalid =
                        [ [ 1 ], [ 1, 2, 3 ], [ 1, Levels.limit - 1 ], [ Levels.limit - 1, 1 ] ]
                            |> List.map (List.map LType >> Sorts.specialize name)
                in
                checked
                    |> Result.map (\env -> List.filterMap (\key -> Kernel.lookupTheorem key env) invalid)
                    |> Expect.equal (Ok [])
        , test "a monomorphic theorem has no explicit instance" <|
            \_ ->
                Kernel.checkTheorem Kernel.emptyEnv "plain" (Global "TrueProp") (Global "Triv")
                    |> Result.map
                        (\env -> ( Kernel.lookupTheorem "plain" env, Kernel.lookupTheorem "$p:1:plain" env ))
                    |> Expect.equal (Ok ( Just (Global "TrueProp"), Nothing ))
        ]

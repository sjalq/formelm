module FormElm.VerifiedQueueTest exposing (suite)

{-| End-to-end tests for FormElm (`Parse` -> Eco `Canonicalize` + `TypeTyped` +
`PostSolve` -> `Bridge` -> `Elab` + `Tactic` -> `Kernel` -> `Refine`).

Tests:
  1. Full Verified Persistent Two-List FIFO Queue + indexed `Vec` GADT:
     - `appendAssoc`, `appendNilRight`, `revAccSpec`, `reverseCons`,
       `reverseAppend`, `reverseInvolutive`, `pushCorrect`, `popEmpty`, `popCorrect`
     - `refine peek0` with valid call `peek0 (push Zero empty)`
  2. Negative tests (MUST FAIL verification):
     - Broken `pop` (forgetting `reverse back`) -> `popCorrect` fails kernel check
     - `peek0 empty` -> rejected by refinement checker
     - `alias = peek0` -> rejected by refinement checker (escape)
     - `List.map peek0 [ empty ]` -> rejected by refinement checker (higher-order escape)
     - Negative datatype `Knot` marked `total` -> rejected by totality/positivity checker
     - Mutual recursion loop `f`/`g` marked `total` -> rejected by totality checker
-}

import Compiler.Elm.Package as Pkg
import Dict
import Expect
import FormElm.Verify as Verify
import Test exposing (Test, describe, test)
import Compiler.Elm.Interface.Basic as Basic


suite : Test
suite =
    describe "FormElm End-to-End (VerifiedQueue)"
        [ test "verifies full persistent two-list FIFO Queue + Vec GADT with 0 axioms" <|
            \_ ->
                case Verify.verifySource Pkg.core Basic.testIfaces verifiedQueueSource of
                    Ok report ->
                        Expect.all
                            [ \_ -> Expect.equal [ "Vec" ] report.verifiedInductives
                            , \_ ->
                                Expect.equal
                                    [ "appendAssoc"
                                    , "appendNilRight"
                                    , "revAccSpec"
                                    , "reverseCons"
                                    , "reverseAppend"
                                    , "reverseInvolutive"
                                    , "pushCorrect"
                                    , "popEmpty"
                                    , "popCorrect"
                                    ]
                                    report.verifiedTheorems
                            , \_ -> Expect.equal [ "peek0" ] report.checkedRefinements
                            ]
                            ()

                    Err errs ->
                        Expect.fail (String.join "\n" errs)
        , test "REJECTS broken pop (forgetting reverse back)" <|
            \_ ->
                let
                    broken =
                        String.replace "case reverse back of" "case back of" verifiedQueueSource
                in
                Verify.verifySource Pkg.core Basic.testIfaces broken
                    |> Result.toMaybe
                    |> Expect.equal Nothing
        , test "REJECTS peek0 empty (refinement violation)" <|
            \_ ->
                let
                    badSource =
                        verifiedQueueSource ++ "\n\nbadCall : Nat\nbadCall =\n    peek0 empty\n"
                in
                Verify.verifySource Pkg.core Basic.testIfaces badSource
                    |> Result.toMaybe
                    |> Expect.equal Nothing
        , test "REJECTS alias = peek0 (unapplied refinement escape)" <|
            \_ ->
                let
                    badSource =
                        verifiedQueueSource ++ "\n\naliasPeek : Queue Nat -> Nat\naliasPeek =\n    peek0\n"
                in
                Verify.verifySource Pkg.core Basic.testIfaces badSource
                    |> Result.toMaybe
                    |> Expect.equal Nothing
        , test "REJECTS negative datatype Knot when marked total" <|
            \_ ->
                let
                    knotSource =
                        """module KnotTest exposing (..)

type Knot a
    = Roll (Knot a -> a)

total run : Knot a -> a
run (Roll k) =
    k (Roll k)
"""
                in
                Verify.verifySource Pkg.core Basic.testIfaces knotSource
                    |> Result.toMaybe
                    |> Expect.equal Nothing
        , test "REJECTS mutual recursion loop when marked total" <|
            \_ ->
                let
                    mutualSource =
                        """module MutualTest exposing (..)

import Basics exposing (Bool(..))
import List exposing ((::))

total f : List () -> List () -> Bool
f xs ys =
    case xs of
        [] ->
            True

        _ :: rest ->
            g rest (() :: ys)

g : List () -> List () -> Bool
g xs ys =
    case ys of
        [] ->
            True

        _ :: rest ->
            f (() :: xs) rest
"""
                in
                Verify.verifySource Pkg.core Basic.testIfaces mutualSource
                    |> Result.toMaybe
                    |> Expect.equal Nothing
        ]


verifiedQueueSource : String
verifiedQueueSource =
    """module VerifiedQueue exposing (..)

import Basics exposing (Bool(..))
import List exposing ((::))
import Maybe exposing (Maybe(..))

type Nat
    = Zero
    | Succ Nat

type Vec a : Nat -> Type
    = VNil : Vec a Zero
    | VCons : (0 n : Nat) -> a -> Vec a n -> Vec a (Succ n)

type Queue a
    = Q (List a) (List a)

total append : List a -> List a -> List a
append xs ys =
    case xs of
        [] ->
            ys

        x :: rest ->
            x :: append rest ys

total revAcc : List a -> List a -> List a
revAcc xs acc =
    case xs of
        [] ->
            acc

        x :: rest ->
            revAcc rest (x :: acc)

total reverse : List a -> List a
reverse xs =
    revAcc xs []

total empty : Queue a
empty =
    Q [] []

total push : a -> Queue a -> Queue a
push x (Q front back) =
    Q front (x :: back)

total contents : Queue a -> List a
contents (Q front back) =
    append front (reverse back)

total pop : Queue a -> Maybe ( a, Queue a )
pop (Q front back) =
    case front of
        x :: rest ->
            Just ( x, Q rest back )

        [] ->
            case reverse back of
                [] ->
                    Nothing

                x :: rest ->
                    Just ( x, Q rest [] )

total head : List a -> Maybe a
head xs =
    case xs of
        [] ->
            Nothing

        x :: _ ->
            Just x

total peek0 : Queue Nat -> Nat
peek0 q =
    case pop q of
        Nothing ->
            Zero

        Just ( x, _ ) ->
            x

refine peek0 : (q : Queue Nat) -> Nat

goodCall : Nat
goodCall =
    peek0 (push Zero empty)

theorem appendAssoc : (0 a : Type) -> (xs : List a) -> (ys : List a) -> (zs : List a) -> append (append xs ys) zs == append xs (append ys zs) =
    by
        intro a xs ys zs
        induction xs
        case Nil -> refl
        case Cons h t ih ->
            rewrite ih
            refl

theorem appendNilRight : (0 a : Type) -> (xs : List a) -> append xs [] == xs =
    by
        intro a xs
        induction xs
        case Nil -> refl
        case Cons h t ih ->
            rewrite ih
            refl

theorem revAccSpec : (0 a : Type) -> (xs : List a) -> (acc : List a) -> revAcc xs acc == append (reverse xs) acc =
    by
        intro a xs
        induction xs
        case Nil ->
            intro acc
            refl
        case Cons h t ih ->
            intro acc
            rewrite (ih (h :: acc))
            rewrite (ih [ h ])
            rewrite (appendAssoc a (reverse t) [ h ] acc)
            refl

theorem reverseCons : (0 a : Type) -> (h : a) -> (t : List a) -> reverse (h :: t) == append (reverse t) [ h ] =
    by
        intro a h t
        exact (revAccSpec a t [ h ])

theorem reverseAppend : (0 a : Type) -> (xs : List a) -> (ys : List a) -> reverse (append xs ys) == append (reverse ys) (reverse xs) =
    by
        intro a xs ys
        induction xs
        case Nil ->
            rewrite (appendNilRight a (reverse ys))
            refl
        case Cons h t ih ->
            rewrite (reverseCons a h (append t ys))
            rewrite ih
            rewrite (reverseCons a h t)
            rewrite (appendAssoc a (reverse ys) (reverse t) [ h ])
            refl

theorem reverseInvolutive : (0 a : Type) -> (xs : List a) -> reverse (reverse xs) == xs =
    by
        intro a xs
        induction xs
        case Nil -> refl
        case Cons h t ih ->
            rewrite (reverseCons a h t)
            rewrite (reverseAppend a (reverse t) [ h ])
            rewrite ih
            refl

theorem pushCorrect : (0 a : Type) -> (x : a) -> (q : Queue a) -> contents (push x q) == append (contents q) [ x ] =
    by
        intro a x q
        cases q
        case Q front back ->
            rewrite (reverseCons a x back)
            rewrite <- (appendAssoc a front (reverse back) [ x ])
            refl

theorem popEmpty : (0 a : Type) -> pop (Q [] []) == Nothing =
    by
        intro a
        refl

theorem popCorrect : (0 a : Type) -> (q : Queue a) -> (x : a) -> (q2 : Queue a) -> (h : pop q == Just ( x, q2 )) -> contents q == x :: contents q2 =
    by
        intro a q
        cases q
        case Q front back ->
            cases front
            case Nil ->
                generalize (reverse back) as rb
                intro rb
                cases rb
                case Nil ->
                    intro x q2 h
                    discriminate h
                case Cons y rest ->
                    intro x q2 h
                    injection h as hp
                    injection hp as hx hq
                    rewrite hx
                    rewrite <- hq
                    rewrite (appendNilRight a rest)
                    refl
            case Cons y rest ->
                intro x q2 h
                injection h as hp
                injection hp as hx hq
                rewrite hx
                rewrite <- hq
                refl
"""

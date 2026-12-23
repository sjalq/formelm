module Queue exposing
    ( Nat(..)
    , Queue(..)
    , append
    , contents
    , empty
    , head
    , peek0
    , pop
    , push
    , revAcc
    , reverse
    )

{-| 100% pure, ordinary Elm module!
Zero FormElm syntax — stock `elm-format`, `elm-review`, and Elm LSPs work
untouched. All proofs and refinement contracts live in `VerifiedQueue.felm`.
-}

import Basics exposing (Bool(..))
import List exposing ((::))
import Maybe exposing (Maybe(..))


type Nat
    = Zero
    | Succ Nat


type Queue a
    = Q (List a) (List a)


append : List a -> List a -> List a
append xs ys =
    case xs of
        [] ->
            ys

        x :: rest ->
            x :: append rest ys


revAcc : List a -> List a -> List a
revAcc xs acc =
    case xs of
        [] ->
            acc

        x :: rest ->
            revAcc rest (x :: acc)


reverse : List a -> List a
reverse xs =
    revAcc xs []


empty : Queue a
empty =
    Q [] []


push : a -> Queue a -> Queue a
push x (Q front back) =
    Q front (x :: back)


contents : Queue a -> List a
contents (Q front back) =
    append front (reverse back)


pop : Queue a -> Maybe ( a, Queue a )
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


head : List a -> Maybe a
head xs =
    case xs of
        [] ->
            Nothing

        x :: _ ->
            Just x


peek0 : Queue Nat -> Nat
peek0 q =
    case pop q of
        Nothing ->
            Zero

        Just ( x, _ ) ->
            x

module FormElm.Sequence exposing
    ( all
    , any
    , append
    , concat
    , concatMap
    , filter
    , filterMap
    , foldl
    , foldr
    , fromMaybe
    , head
    , isEmpty
    , map
    , map2
    , maybeDefault
    , maybeMap
    , maybeMap2
    , maybeThen
    , resultDefault
    , resultMap
    , resultMap2
    , resultMap3
    , resultMapError
    , resultThen
    , reverse
    , tail
    , toMaybe
    )

{-| Structural operations for the checked List, Maybe and Result models.
Argument order, short circuiting and the first error agree with elm/core.
-}


isEmpty : List a -> Bool
isEmpty xs =
    case xs of
        [] ->
            True

        _ ->
            False


head : List a -> Maybe a
head xs =
    case xs of
        [] ->
            Nothing

        x :: _ ->
            Just x


tail : List a -> Maybe (List a)
tail xs =
    case xs of
        [] ->
            Nothing

        _ :: rest ->
            Just rest


map : (a -> b) -> List a -> List b
map f xs =
    case xs of
        [] ->
            []

        x :: rest ->
            f x :: map f rest


map2 : (a -> b -> c) -> List a -> List b -> List c
map2 f xs ys =
    case xs of
        [] ->
            []

        x :: rest ->
            case ys of
                [] ->
                    []

                y :: others ->
                    f x y :: map2 f rest others


foldl : (a -> b -> b) -> b -> List a -> b
foldl step acc xs =
    case xs of
        [] ->
            acc

        x :: rest ->
            foldl step (step x acc) rest


foldr : (a -> b -> b) -> b -> List a -> b
foldr step acc xs =
    case xs of
        [] ->
            acc

        x :: rest ->
            step x (foldr step acc rest)


append : List a -> List a -> List a
append xs ys =
    case xs of
        [] ->
            ys

        x :: rest ->
            x :: append rest ys


reverse : List a -> List a
reverse xs =
    foldl (\x acc -> x :: acc) [] xs


filter : (a -> Bool) -> List a -> List a
filter keep xs =
    case xs of
        [] ->
            []

        x :: rest ->
            if keep x then
                x :: filter keep rest

            else
                filter keep rest


filterMap : (a -> Maybe b) -> List a -> List b
filterMap choose xs =
    case xs of
        [] ->
            []

        x :: rest ->
            case choose x of
                Nothing ->
                    filterMap choose rest

                Just y ->
                    y :: filterMap choose rest


concat : List (List a) -> List a
concat =
    foldr append []


concatMap : (a -> List b) -> List a -> List b
concatMap f xs =
    concat (map f xs)


all : (a -> Bool) -> List a -> Bool
all p xs =
    case xs of
        [] ->
            True

        x :: rest ->
            p x && all p rest


any : (a -> Bool) -> List a -> Bool
any p xs =
    case xs of
        [] ->
            False

        x :: rest ->
            p x || any p rest


maybeMap : (a -> b) -> Maybe a -> Maybe b
maybeMap f item =
    case item of
        Nothing ->
            Nothing

        Just a ->
            Just (f a)


maybeMap2 : (a -> b -> c) -> Maybe a -> Maybe b -> Maybe c
maybeMap2 f first second =
    case first of
        Nothing ->
            Nothing

        Just a ->
            maybeMap (f a) second


maybeThen : (a -> Maybe b) -> Maybe a -> Maybe b
maybeThen f item =
    case item of
        Nothing ->
            Nothing

        Just x ->
            f x


maybeDefault : a -> Maybe a -> a
maybeDefault fallback item =
    case item of
        Nothing ->
            fallback

        Just x ->
            x


resultMap : (a -> b) -> Result e a -> Result e b
resultMap f item =
    case item of
        Err e ->
            Err e

        Ok x ->
            Ok (f x)


resultMap2 : (a -> b -> c) -> Result e a -> Result e b -> Result e c
resultMap2 f first second =
    case first of
        Err e ->
            Err e

        Ok x ->
            resultMap (f x) second


resultMap3 : (a -> b -> c -> d) -> Result e a -> Result e b -> Result e c -> Result e d
resultMap3 f first second third =
    case first of
        Err e ->
            Err e

        Ok x ->
            resultMap2 (f x) second third


resultMapError : (e -> f) -> Result e a -> Result f a
resultMapError f item =
    case item of
        Err e ->
            Err (f e)

        Ok x ->
            Ok x


resultThen : (a -> Result e b) -> Result e a -> Result e b
resultThen f item =
    case item of
        Err e ->
            Err e

        Ok x ->
            f x


fromMaybe : e -> Maybe a -> Result e a
fromMaybe error item =
    case item of
        Nothing ->
            Err error

        Just x ->
            Ok x


toMaybe : Result e a -> Maybe a
toMaybe item =
    case item of
        Err _ ->
            Nothing

        Ok x ->
            Just x


resultDefault : a -> Result e a -> a
resultDefault fallback item =
    case item of
        Err _ ->
            fallback

        Ok x ->
            x

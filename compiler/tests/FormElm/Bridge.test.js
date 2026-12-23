"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const project = require("./Project");

const tree = `module Fallback exposing (..)

type Tree = Leaf Bool | Fork Tree Tree


firstLeaf : Tree -> Tree
firstLeaf tree =
    case tree of
        Fork (Leaf True) _ ->
            Leaf True

        Fork ((Fork _ _) as left) _ ->
            firstLeaf left

        Fork left _ ->
            firstLeaf left

        leaf ->
            leaf


choose : ( Bool, Tree, Tree ) -> Tree
choose triple =
    case triple of
        ( True, a, _ ) ->
            firstLeaf a

        ( False, _, b ) ->
            firstLeaf b
`;

const companion = `module Laws exposing (..)

import Fallback exposing (Tree(..), firstLeaf)


theorem leftmost : firstLeaf (Fork (Fork (Leaf True) (Leaf False)) (Leaf False)) == Leaf True =
    by refl


theorem fallback : (b : Bool) -> firstLeaf (Leaf b) == Leaf b
fallback b =
    by refl
`;

test("ordered patterns, aliases and catch-alls agree with the optimized Elm program", async t => {
  const app = project(t, {
    "src/Fallback.elm": tree,
    "src/Laws.felm": companion,
    "src/Main.elm": `port module Main exposing (main)

import Fallback exposing (Tree(..), choose, firstLeaf)


port output : List Bool -> Cmd msg


main : Program () () Never
main =
    Platform.worker
        { init =
            \\_ ->
                let
                    tree =
                        Fork (Fork (Leaf True) (Leaf False)) (Leaf False)
                in
                ( ()
                , output
                    [ firstLeaf tree == Leaf True
                    , firstLeaf (Leaf False) == Leaf False
                    , choose ( True, tree, Leaf False ) == Leaf True
                    , choose ( False, tree, Leaf False ) == Leaf False
                    ]
                )
        , update = \\msg _ -> never msg
        , subscriptions = \\_ -> Sub.none
        }
`,
  });
  const verify = () => app.verify("src/Fallback.elm", "src/Laws.felm");
  assert.deepEqual(await app.output(), [true, true, true, true]);
  assert.deepEqual(verify(), []);
  app.write("src/Fallback.elm", tree.replace("firstLeaf left", "Leaf False"));
  assert.match(JSON.stringify(verify()), /leftmost|refl/);
});

test("a catch-all representing the entire argument cannot justify recursion", t => {
  const app = project(t, {
    "src/Fallback.elm": tree.replace("leaf ->\n            leaf", "leaf ->\n            firstLeaf leaf"),
  });
  assert.match(JSON.stringify(app.verify("src/Fallback.elm")), /recursive|structural|subterm/);
});

test("Elm rejects a shadowing constructor binder before lifting", t => {
  const app = project(t, {
    "src/Fallback.elm": tree.replace("Fork left _ ->\n            firstLeaf left",
      "Fork tree _ ->\n            firstLeaf tree"),
  });
  assert.match(JSON.stringify(app.verify("src/Fallback.elm")), /shadow/i);
});

test("foreign functions and polymorphic builtins use their actual solved type", t => {
  const app = project(t, {
    "src/Select.elm": `module Select exposing (Entry, box, flip, value)

import Tuple


type alias Entry a =
    { item : a }


box : a -> Entry a
box a =
    { item = a }


value : Entry t -> t
value row =
    row.item


flip : z -> a -> ( a, z )
flip z a =
    Tuple.pair a z
`,
    "src/Use.elm": `module Use exposing (result, reuse)

import Basics exposing (always, identity)
import Select as S
import Tuple


reuse : b -> a -> b
reuse x y =
    Tuple.second (S.flip x y)


result : Bool
result =
    S.value (S.box (identity (reuse True (always () False))))
`,
    "src/UseLaws.felm": `module UseLaws exposing (..)

import Use exposing (result, reuse)


theorem answer : result == True =
    by refl


theorem higherOrder : (b : Bool) -> reuse b () == b
higherOrder b =
    by refl
`,
  });
  assert.deepEqual(app.verify("src/Select.elm", "src/Use.elm", "src/UseLaws.felm"), []);
});

test("an unused alias outside the supported fragment prevents strict certification", t => {
  const app = project(t, {
    "src/Unsupported.elm": `module Unsupported exposing (..)

type alias Row r =
    { r | ready : Bool }
`,
  });
  assert.match(JSON.stringify(app.verify("src/Unsupported.elm")), /Row.*extensible records/);
});

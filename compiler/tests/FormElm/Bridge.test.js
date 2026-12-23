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

// Count the actual lambdas as well as checking their equations. An
// intentional partial application must keep the unsupplied arguments.
function afterBinders(proof, name, count) {
  const def = proof.declarations.find(d => d[0] === "def" && d[1] === "author/project:" + name);
  assert.ok(def, name);
  let term = def[3];
  for (let i = 0; i < count; i++) {
    assert.equal(term[0], "lam", name);
    term = term[3];
  }
  assert.notEqual(term[0], "lam", name);
  return term;
}

test("a result alias supplies the final parameter without expanding a partial application", t => {
  const app = project(t, {
    "src/DispatchIssue.elm": `module DispatchIssue exposing (..)


type alias Check =
    Int -> Int


at : (Int -> Int) -> Int -> Check
at f x y =
    f y


invoke : Int -> Int -> Check
invoke n =
    at identity
`,
    "src/DispatchLaws.felm": `module DispatchLaws exposing (..)

import DispatchIssue exposing (at, invoke)


theorem argument : (f : Int -> Int) -> (x : Int) -> (y : Int) -> at f x y == f y
argument f x y =
    by refl


theorem applied : (n : Int) -> (x : Int) -> (y : Int) -> invoke n x y == y
applied n x y =
    by refl
`,
  });
  const { proof } = app.certificate("src/DispatchIssue.elm", "src/DispatchLaws.felm", "--standalone");
  assert.deepEqual(afterBinders(proof, "DispatchIssue:value:at", 3), ["app", 2, 0]);
  assert.deepEqual(afterBinders(proof, "DispatchIssue:value:invoke", 1), [
    "app", "author/project:DispatchIssue:value:at",
    ["app", "Basics.identity", "formelm/standard:FormElm.Integer:type:Whole"],
  ]);
});

test("imported function aliases preserve the continuation and argument order", t => {
  const fields = `module Fields exposing (Step, applyWith)


type alias Read answer =
    Int -> answer


type alias Step answer =
    (( Int, Int ) -> answer) -> Read answer


applyWith : (( Int, Int ) -> a) -> (Int -> Int) -> Int -> Int -> a
applyWith resume evaluate call x =
    resume ( evaluate x, call )
`;
  const app = project(t, {
    "src/Fields.elm": fields,
    "src/Work.elm": `module Work exposing (..)

import Fields


type Instruction a
    = Return a


step : (Int -> Int) -> Int -> Fields.Step (Instruction Int)
step evaluate call resume =
    Fields.applyWith resume evaluate call


begin : (Int -> Int) -> Int -> Fields.Step (Instruction Int)
begin evaluate =
    step evaluate


lambda : (Int -> Int) -> Int -> Fields.Step (Instruction Int)
lambda =
    \\evaluate call resume x -> resume ( evaluate x, call )


local : (Int -> Int) -> Int -> Fields.Step (Instruction Int)
local evaluate call =
    let
        next : Int -> Fields.Step (Instruction Int)
        next n resume x =
            resume ( evaluate x, n )
    in
    next call


last : List Int -> Fields.Step (Instruction Int)
last values resume x =
    case values of
        [] ->
            resume ( x, x )

        first :: rest ->
            last rest resume first
`,
    "src/WorkLaws.felm": `module WorkLaws exposing (..)

import Fields exposing (applyWith)
import Work exposing (Instruction(..), begin, lambda, last, local, step)


theorem partial :
    (f : Int -> Int) -> (call : Int) -> (resume : ( Int, Int ) -> Instruction Int)
    -> step f call resume == applyWith (Instruction Int) resume f call
partial f call resume =
    by refl


theorem full :
    (f : Int -> Int) -> (call : Int) -> (resume : ( Int, Int ) -> Instruction Int) -> (x : Int)
    -> begin f call resume x == resume ( f x, call )
full f call resume x =
    by refl


theorem anonymous :
    (f : Int -> Int) -> (call : Int) -> (resume : ( Int, Int ) -> Instruction Int) -> (x : Int)
    -> lambda f call resume x == step f call resume x
anonymous f call resume x =
    by refl


theorem nested :
    (f : Int -> Int) -> (call : Int) -> (resume : ( Int, Int ) -> Instruction Int) -> (x : Int)
    -> local f call resume x == step f call resume x
nested f call resume x =
    by refl


theorem recursive :
    (a : Int) -> (b : Int) -> (resume : ( Int, Int ) -> Instruction Int) -> (x : Int)
    -> last [ a, b ] resume x == resume ( b, b )
recursive a b resume x =
    by refl
`,
  });
  const inputs = ["src/Fields.elm", "src/Work.elm", "src/WorkLaws.felm", "--standalone"];
  const { proof } = app.certificate(...inputs);
  const instruction = ["app", "author/project:Work:type:Instruction", "formelm/standard:FormElm.Integer:type:Whole"];
  assert.deepEqual(afterBinders(proof, "Work:value:step", 3), [
    "app", ["app", ["app", ["app", "author/project:Fields:value:applyWith", instruction], 0], 2], 1,
  ]);
  assert.deepEqual(afterBinders(proof, "Work:value:begin", 1), ["app", "author/project:Work:value:step", 0]);
  app.write("src/Fields.elm", fields.replace("evaluate x, call", "call, evaluate x"));
  assert.ok(app.verify(...inputs).some(e => e.message.startsWith("theorem full ")));
});

test("a missing lambda cannot silently turn the last parameter into an earlier function", async t => {
  // Lifting just two binders here used to produce a well-typed implementation
  // of ignore _ f = f and certify the opposite of the Elm result.
  const laws = `module CaptureLaws exposing (..)

import Capture exposing (constant, ignore, invoke)


theorem actual : ignore False constant True == True =
    by refl


theorem applied : (f : Bool -> Bool) -> (b : Bool) -> (x : Bool) -> invoke b f x == x
applied f b x =
    by refl
`;
  const app = project(t, {
    "src/Capture.elm": `module Capture exposing (..)


type alias Check =
    Bool -> Bool


constant : Bool -> Bool
constant _ =
    False


ignore : Bool -> (Bool -> Bool) -> Check
ignore _ f x =
    x


invoke : Bool -> (Bool -> Bool) -> Check
invoke b =
    ignore b
`,
    "src/CaptureLaws.felm": laws,
    "src/Main.elm": project.worker("[ ignore False constant True, invoke True constant True ]",
      "import Capture exposing (constant, ignore, invoke)"),
  });
  assert.deepEqual(await app.output(), [true, true]);
  const inputs = ["src/Capture.elm", "src/CaptureLaws.felm", "--standalone"];
  const { proof } = app.certificate(...inputs);
  assert.equal(afterBinders(proof, "Capture:value:ignore", 3), 0);
  app.write("src/CaptureLaws.felm", laws.replace("constant True == True", "constant True == False"));
  assert.ok(app.verify(...inputs).some(e => e.message.startsWith("theorem actual ")));
});

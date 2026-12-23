"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const test = require("node:test");
const project = require("./Project");
const { audit } = require("../../scripts/formelm-replay");

const values = `module Values exposing (..)


answer : Int
answer =
    42


invert : Int -> Int
invert x =
    -x


closer : Int -> Int
closer x =
    if x < 0 then
        x + 1

    else if x == 0 then
        x

    else
        x - 1


limit : Int -> Int
limit x =
    max 0 (min 99 x)


edge : Int
edge =
    9007199254740991


label : Int -> Bool -> Int
label x active =
    case ( x, active ) of
        ( 0, True ) ->
            -1

        ( 9, _ ) ->
            8

        ( n, False ) ->
            n

        _ ->
            0


guarded : Int -> Int
guarded n =
    let
        x =
            min n 14
    in
    if x >= -20 && x /= 0 then
        (x + 3) - 2

    else
        n
`;

const companion = `module Verified exposing (..)

import Values exposing (answer, closer, edge, invert, limit, label, guarded)


theorem literal : answer == 42 = by refl


theorem signed : invert (-4) == 4 = by refl


theorem lower : closer (-19) == -18 = by refl


theorem upper : closer 19 == 18 = by refl


theorem evenZero : closer 0 == 0 = by refl


theorem low : limit (-888) == 0 = by refl


theorem high : limit 124 == 99 = by refl


theorem order : -2 <= 1 = by refl


theorem order2 : -2 > -7 = by refl


theorem right : 7 - 2 + 5 == 10 = by refl


theorem big : edge == 9007199254740991 = by refl


theorem zeroOff : label 0 False == 0 = by refl


theorem earlier : label 9 False == 8 = by refl


theorem other : label (-42) False == -42 = by refl


theorem signedBound : guarded (-13) == -12 = by refl


theorem largest : guarded 9007199254740991 == 15 = by refl


theorem smallest : guarded (-9007199254740991) == -9007199254740991 = by refl
`;

const bounded = `module Bounded exposing (..)


forward : (x : Int) -> Int
forward x =
    if x < 9007199254740991 then
        x + 1
    else
        x


reverse : (x : Int) -> Int
reverse x =
    if x > -9007199254740991 then
        x - 1
    else
        x


theorem up : forward (-1) == 0 = by refl

theorem down : reverse 0 == -1 = by refl

theorem same : reverse (-9007199254740991) == -9007199254740991 = by refl
`;

function checked(app, source) {
  assert.deepEqual(app.verify(source, "--certificate=proof.json"), []);
  const certificate = JSON.parse(fs.readFileSync(path.join(app.dir, "proof.json"), "utf8"));
  assert.deepEqual(certificate.integerRange, [Number.MIN_SAFE_INTEGER, Number.MAX_SAFE_INTEGER]);
  audit(certificate);
  return certificate;
}

function worker(imports, expressions) {
  return `port module Main exposing (main)

${imports}

port output : List Int -> Cmd msg

main : Program () () Never
main =
    Platform.worker
        { init = \\_ -> ( (), output [ ${expressions.join(", ")} ] )
        , update = \\msg _ -> never msg
        , subscriptions = \\_ -> Sub.none
        }
`;
}

test("a companion proves the imported implementations and their compiled values agree at the boundaries", async t => {
  const app = project(t, {
    "src/Values.elm": values,
    "src/Verified.felm": companion,
    "src/Main.elm": worker("import Values exposing (..)", [
      "closer (-19)", "closer 19", "closer 0", "limit (-888)", "limit 124",
      "label 0 False", "label 9 False", "label (-42) False", "guarded (-13)", "guarded edge", "guarded -edge",
    ]),
  });
  const certificate = checked(app, "src/Verified.felm");
  assert.equal(certificate.modules.at(-1).theorems.length, 17);
  assert.deepEqual(await app.output(), [-18, 18, 0, 0, 99, 0, 8, -42, -12, 15, Number.MIN_SAFE_INTEGER]);
  app.write("src/Values.elm", values.replace("min 99", "min 98"));
  assert.match(JSON.stringify(app.verify("src/Verified.felm")), /high/);
});

test("bounded equations project to an optimized worker with ordinary Elm Int values", async t => {
  const app = project(t, {
    "src/Bounded.felm": bounded,
    "src/Main.felm": worker("import Bounded exposing (forward, reverse)", [
      "forward (-1)", "reverse 0", "forward 9007199254740991", "reverse (-9007199254740991)",
    ]),
  });
  const cert = checked(app, "src/Bounded.felm");
  assert.deepEqual(cert.modules[0].logical, []);
  assert.deepEqual(await app.output("src/Main.felm"), [0, -1, Number.MAX_SAFE_INTEGER, Number.MIN_SAFE_INTEGER]);
});

test("replay recomputes the guard and rejects an unchecked addition of the same type", t => {
  const app = project(t, { "src/Values.elm": values });
  const cert = checked(app, "src/Values.elm");
  const closer = cert.declarations.find(d => d[1].endsWith(":Values:value:closer"));
  const body = closer[3][3];
  assert.equal(body[0], "rec");
  body[7] = "True";
  assert.throws(() => audit(cert), /outside the exact Elm range/);
});

for (const [description, type, body] of [
  ["literal beyond the portable range", "Int", "9007199254740992"],
  ["negative literal beyond the portable range", "Int", "-9007199254740992"],
  ["intermediate overflow before cancellation", "Int", "(9007199254740991 + 1) - 1"],
  ["unrestricted input", "Int -> Int", "\\n -> n + 1"],
  ["weak guard", "Int -> Int", "\\n -> if n <= 9007199254740991 then n + 1 else n"],
  ["wrong side of the comparison", "Int -> Int", "\\n -> if n > 0 then n + 1 else n"],
  ["disjunctive guard", "Int -> Int", "\\n -> if n < 4 || n > 9 then n + 1 else n"],
  ["underflow", "Int -> Int", "\\n -> if n /= 0 then n - 1 else n"],
  ["erased argument", "Int -> Int", "\\n -> always 0 (n + 1)"],
  ["unbounded callback", "Int -> Int -> Int", "(+)"],
  ["float specialization", "Float", "1 + 2"],
  ["inexact float integer", "Float", "9007199254740993"],
]) {
  test("strict lifting rejects " + description, t => {
    const file = "src/Risky.elm";
    const app = project(t, { [file]: "module Risky exposing (..)\n\nvalue : " + type + "\nvalue =\n    " + body + "\n" });
    const errors = app.verify(file, "--certificate=bad.json");
    assert.ok(errors.length);
    if (type.startsWith("Int")) assert.match(JSON.stringify(errors), /exact Elm range|integer addition/i);
    assert.ok(!fs.existsSync(path.join(app.dir, "bad.json")));
  });
}

test("a mathematical definition that could overflow remains proof only", t => {
  const file = "src/Mathematics.felm";
  const app = project(t, { [file]: `module Mathematics exposing (..)

step : (x : Int) -> Int
step x =
    x + 1


theorem increases : step 2 == 3 = by refl
` });
  assert.deepEqual(checked(app, file).modules[0].logical, ["step"]);
});

const sums = `module Sums exposing (..)


safe : Int -> Int -> Int -> Int
safe x y z =
    if y >= 0 then
        if x <= 9007199254740991 - y then
            y + x

        else
            z

    else if -9007199254740991 - y <= x then
        x + y

    else
        z
`;

test("a bound on the sum of two variables holds in either order, for both signs", async t => {
  const file = "src/Sums.elm";
  const app = project(t, {
    [file]: sums,
    "src/Main.elm": worker("import Sums exposing (safe)", [
      "safe 9007199254740989 2 0", "safe 9007199254740989 3 0",
      "safe (-9007199254740989) (-2) 0", "safe (-9007199254740989) (-3) 0",
    ]),
  });
  const cert = checked(app, file);
  assert.deepEqual(await app.output(), [Number.MAX_SAFE_INTEGER, 0, Number.MIN_SAFE_INTEGER, 0]);
  const body = cert.declarations.find(d => d[1].endsWith(":Sums:value:safe"))[3][3][3][3];
  const branch = body[5].find(term => term[0] === "rec" && JSON.stringify(term[7]).includes(":noGreater"));
  assert.equal(branch[7][0], "app");
  branch[7] = "True";
  assert.throws(() => audit(cert), /outside the exact Elm range/);
});

for (const [description, before, after] of [
  ["a different operand", "y + x", "y + z"],
  ["a different enclosing binder", "x + y", "x + z"],
  ["a reversed comparison", "if x <=", "if x >"],
  ["an unchecked bound", "if y >= 0", "if z >= 0"],
  ["the wrong branch", "y + x\n\n        else\n            z", "z\n\n        else\n            y + x"],
]) {
  test("a sum guard cannot justify " + description, t => {
    const file = "src/Sums.elm";
    const app = project(t, { [file]: sums.replace(before, after) });
    assert.match(JSON.stringify(app.verify(file)), /exact Elm range/);
  });
}

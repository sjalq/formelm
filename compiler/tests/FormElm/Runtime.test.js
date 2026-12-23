"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const fs = require("node:fs");
const path = require("node:path");
const project = require("./Project");
const { replay } = require("../../scripts/formelm-replay");

function worker(body, imports = "", type = "List Bool") {
  return `port module Main exposing (main)

${imports}

port output : ${type} -> Cmd msg

main : Program () () Never
main =
    Platform.worker
        { init = \\_ -> ( (), output (${body}) )
        , update = \\msg _ -> never msg
        , subscriptions = \\_ -> Sub.none
        }
`;
}

const vectors = `module Vectors exposing (Vec(..), entries, map, mapIdentity, singleton)

type Vec a : Nat -> Type
    = VNil : Vec a Zero
    | VCons : (0 n : Nat) -> a -> Vec a n -> Vec a (Succ n)


singleton : a -> Vec a (Succ Zero)
singleton x =
    VCons x VNil


map : (a -> b) -> Vec a n -> Vec b n
map f xs =
    case xs of
        VNil ->
            VNil

        VCons x rest ->
            VCons (f x) (map f rest)


theorem mapIdentity :
    (xs : Vec a n)
    -> map identity xs == xs
mapIdentity xs =
    by
        induction xs
        case VNil -> refl
        case VCons x rest ih ->
            rewrite ih
            refl

entries : Vec a n -> List a
entries xs =
    case xs of
        VNil ->
            []

        VCons x rest ->
            x :: entries rest
`;

function check(t, source, name = "Vectors") {
  const file = "src/" + name + ".felm";
  const app = project(t, { [file]: source });
  const result = app.run("verify", file, "--strict", "--report=evidence",
    "--certificate=proof.json", "--erase=Erased.elm");
  assert.equal(result.status, 0, result.stderr + result.stdout);
  const report = JSON.parse(result.stdout);
  const certificate = JSON.parse(fs.readFileSync(path.join(app.dir, "proof.json"), "utf8"));
  assert.equal(replay(certificate), certificate.declarations.length);
  const erased = fs.readFileSync(path.join(app.dir, "Erased.elm"), "utf8");
  return { app, erased, report };
}

test("execute a length-preserving equation and consume it from another module", async t => {
  const { app, erased, report } = check(t, vectors);
  assert.deepEqual(report.proofOnly, []);
  assert.match(erased, /\bmap :/);
  assert.match(erased, /\bentries :/);
  assert.doesNotMatch(erased, /\b(theorem|mapIdentity|Nat|Succ|Zero|Debug|todo|crash)\b/);
  const imports = "import Vectors as V exposing (Vec(..), entries, mapIdentity)";
  const body = "entries (V.map not (VCons True (VCons True (V.singleton False))))";
  app.write("src/Main.felm", worker(body, imports));
  assert.deepEqual(await app.output("src/Main.felm"), [false, false, true]);

  // The same file also works as an ordinary Elm source module.
  app.write("src/Vectors.elm", erased);
  fs.unlinkSync(path.join(app.dir, "src/Vectors.felm"));
  app.write("src/Main.elm", worker(body, imports.replace(", mapIdentity", "")));
  fs.unlinkSync(path.join(app.dir, "src/Main.felm"));
  assert.deepEqual(await app.output(), [false, false, true]);
});

const mixed = `module Mixed exposing (value, law, keep)

helper b =
    not b

keep : (1 x : a) -> a
keep x =
    x

first : Bool
first =
    keep (helper False)

flip : (b : Bool) -> Bool
flip b =
    if first then not b else b

value =
    flip False


theorem law : value == True =
    by refl
`;

test("interleave linear definitions, ordinary callers and a theorem in a single file", async t => {
  const { app, erased, report } = check(t, mixed, "Mixed");
  assert.deepEqual(report.modules[0].certified, ["first", "helper", "value"]);
  assert.deepEqual(report.modules[0].definitions, ["keep", "flip"]);
  assert.match(erased, /^module Mixed exposing \(value, keep\)/);
  app.write("src/Main.felm", worker("Mixed.value", "import Mixed", "Bool"));
  assert.equal(await app.output("src/Main.felm"), true);
  app.write("src/Mixed.felm", mixed.replace("helper False", "helper True"));
  assert.match(JSON.stringify(app.verify("src/Mixed.felm")), /law/);
  assert.notEqual(app.run("make", "src/Main.felm", "--output=stale.js").status, 0);
  assert.equal(fs.existsSync(path.join(app.dir, "stale.js")), false);
});

test("an unsolved client and a cycle cannot escape through a provisional module", t => {
  for (const source of [
    mixed.replace("helper False", "helper (not 12)"),
    mixed.replace("keep x =\n    x", "keep x =\n    first"),
    mixed.replace("value =\n    flip False", "value =\n    value"),
    mixed.replace("law : value == True", "law : value == False"),
    mixed.replace("flip False", "flip (missing False)"),
  ]) {
    const app = project(t, { "src/Mixed.felm": source });
    assert.ok(app.verify("src/Mixed.felm", "--certificate=bad.json").length);
    assert.equal(fs.existsSync(path.join(app.dir, "bad.json")), false);
  }
});

test("an erased argument has no representation and a proposition has no value", async t => {
  const src = `module Mixed exposing (send, proved)

send : (0 secret : Bool) -> (1 value : Bool) -> Bool
send secret value =
    value

def proved : True == True = Refl Bool True
`;
  const { app, erased, report } = check(t, src, "Mixed");
  assert.match(erased, /send : .*Bool -> Bool/);
  assert.doesNotMatch(erased, /secret|proved|Refl/);
  assert.equal(report.proofOnly[0].definitions[0][0], "proved");
  app.write("src/Main.felm", worker("send True", "import Mixed exposing (send)", "Bool"));
  assert.equal(await app.output("src/Main.felm"), true);
  app.write("src/Mixed.felm", src + "\nwrong = proved\n");
  assert.match(JSON.stringify(app.verify("src/Mixed.felm")), /proof only/);
});

test("a compound index is erased inside a field and a callback stays a function", async t => {
  const source = vectors.replace("Vec(..),", "Box(..), use, Vec(..),") + `

type Box a : Nat -> Type
    = Box : (0 n : Nat) -> Vec a (Succ n) -> (a -> Bool) -> Box a n

use : Box a n -> List Bool
use box =
    case box of
        Box xs f ->
            entries (map f xs)
`;
  const { app, erased } = check(t, source);
  assert.match(erased, /Box \(Vec a\) \(a -> Bool\)/);
  assert.match(erased, /map : \(a -> b\) -> Vec a -> Vec b\nmap f xs =/);
  app.write("src/Main.felm", worker("use (Box (singleton True) not)", "import Vectors exposing (Box(..), singleton, use)"));
  assert.deepEqual(await app.output("src/Main.felm"), [false]);
});

test("branch binders avoid capturing top-level definitions, including generated names", async t => {
  const source = vectors + `

result =
    True

field =
    True

walk =
    False

subject =
    False
`;
  const { app, erased } = check(t, source);
  assert.match(erased, /result\d+ =\s+map f rest/);
  app.write("src/Main.felm", worker("entries (map not (singleton True))", "import Vectors exposing (entries, map, singleton)"));
  assert.deepEqual(await app.output("src/Main.felm"), [false]);
});

test("ordinary Elm applications recover the length from checked terms, including named intermediates", async t => {
  const source = vectors + `

make x =
    VCons x (singleton False)


stored =
    make True


example : List Bool
example =
    entries (map not stored)


theorem result : example == [ False, True ] =
    by refl
`;
  const { app, report } = check(t, source.replace("Vec(..),", "example, Vec(..),"));
  assert.deepEqual(report.modules[0].certified, ["example", "make", "stored"]);
  app.write("src/Main.felm", worker("V.example", "import Vectors as V"));
  assert.deepEqual(await app.output("src/Main.felm"), [false, true]);
  app.write("src/Vectors.felm", source.replace("make True", "make False"));
  assert.match(JSON.stringify(app.verify("src/Vectors.felm")), /result/);
});

test("an unchanged Elm helper passed through an imported indexed operation is part of the proof", t => {
  const customer = `module Consumer exposing (..)

import Flags
import Vectors as V exposing (Vec(..))


result =
    V.entries (V.map Flags.turn (VCons False (V.singleton True)))


theorem visible : result == [ True, False ] = by refl
`;
  const app = project(t, {
    "src/Vectors.felm": vectors,
    "src/Consumer.felm": customer,
    "src/Flags.elm": "module Flags exposing (turn)\nturn flag = not flag\n",
  });
  assert.deepEqual(app.verify("src/Consumer.felm", "--certificate=proof.json"), []);
  const cert = JSON.parse(fs.readFileSync(path.join(app.dir, "proof.json"), "utf8"));
  assert.equal(replay(cert), cert.declarations.length);
  app.write("src/Flags.elm", "module Flags exposing (turn)\nturn flag = flag\n");
  assert.match(JSON.stringify(app.verify("src/Consumer.felm")), /visible/);
});

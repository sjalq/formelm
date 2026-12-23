"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const fs = require("node:fs");
const path = require("node:path");
const project = require("./Project");
const { worker } = project;

const { audit } = require("../../scripts/formelm-replay");

const guide = fs.readFileSync(path.resolve(__dirname, "../../../docs/formelm-syntax-todo.md"), "utf8");
const section = guide.split("## Mutually recursive types\n")[1].split("\n## ")[0];
const [language, parity] = [...section.matchAll(/\x60{3}elm\n([\s\S]*?)\x60{3}/g)].map(match => match[1]);
const source = "module Language exposing (..)\n\n" + language;

const laws = `module Laws exposing (..)

import Language exposing (..)


theorem returned : (e : Expr) -> unwrap (Return e) == e
returned e =
    by refl


theorem thenBranch : (e : Expr) -> (tail : List Statement) -> unwrap (Branch e tail) == e
thenBranch e tail =
    by refl
`;

const indexed = "module Parity exposing (..)\n\n" + parity;

const pieces = (proof, name) => proof.declarations.find(d => d[1].endsWith(":type:" + name));

test("a companion checks ordinary mutually recursive Elm families beneath List", async t => {
  const app = project(t, {
    "src/Language.elm": source,
    "src/Laws.felm": laws,
    "src/Main.elm": worker("[ unwrap (Branch (Block [ Return (Literal True) ]) []) == Block [ Return (Literal True) ] ]",
      "import Language exposing (..)"),
  });
  const { proof, checked } = app.certificate("src/Laws.felm");
  const expr = pieces(proof, "Expr"), stmt = pieces(proof, "Statement");
  assert.deepEqual(expr[6], [expr[1], stmt[1]]);
  assert.deepEqual(checked.find(d => d.name === expr[1]).dependencies, ["Bool", "List", stmt[1]].sort());
  assert.deepEqual(await app.output(), [true]);
  app.write("src/Language.elm", source.replace("Branch e _ ->\n            e", "Branch _ _ ->\n            Block []"));
  assert.match(JSON.stringify(app.verify("src/Laws.felm")), /thenBranch/);
});

test("the same mutually indexed families work standalone and inside an Elm project", t => {
  const file = "src/Parity.felm";
  const app = project(t, { [file]: indexed });
  const { proof } = app.certificate(file);
  const offline = app.certificate(file, "--standalone").proof;
  assert.deepEqual(offline.declarations, proof.declarations);
  assert.deepEqual(proof.modules[0].indexed, ["Even", "Odd"]);
  const even = pieces(proof, "Even");
  even[5][1][1][2][1][1][2] = "Bool";
  assert.throws(() => audit(proof), /Non-uniform/);
  app.write(file, indexed.replace("-> Odd a n", "-> Odd Bool n"));
  assert.match(JSON.stringify(app.verify(file)), /[Uu]niform/);
});

test("replay reconstructs every member and checks all recursive positions before accepting a group", t => {
  const file = "src/Language.elm";
  const { proof } = project(t, { [file]: source }).certificate(file);
  function rejects(edit, reason) {
    const copy = structuredClone(proof);
    edit(pieces(copy, "Expr"), pieces(copy, "Statement"), copy);
    assert.throws(() => audit(copy), reason);
  }
  rejects((a, b) => { a[5][1][1][0][1] = ["pi", "many", b[1], "Bool"]; }, /Non-positive/);
  rejects((a, b) => { b[5][0][1][0][0] = 1; }, /Linear recursive/);
  rejects((a, b) => { b[5][1][1][1][1] = ["sort", 0]; }, /exceeds universe/);
  rejects((a, b) => { b[5][1][0] = a[5][0][0]; }, /duplicate global/);
  rejects((a, b) => { b[6].reverse(); }, /mutual group/);
  rejects(a => { a.pop(); }, /forward reference/);
  rejects((a, b, cert) => { cert.format = "formelm-core-v8"; }, /mutual block/);
  rejects(a => { a[6].push("other", "extra"); }, /boundary/);
});

for (const [shape, bad, reason] of [
  ["negative occurrence in a function", "type A = A B\n\ntype B = B (A -> Bool)", /positive/],
  ["negative occurrence behind a type alias", "type alias Handler a = a -> Bool\n\ntype A = A B\n\ntype B = B (Handler A)", /positive/],
  ["nested negative occurrence", "type A = A (List B)\n\ntype B = B (List (A -> Bool))", /positive/],
  ["changed type argument", "type A a = A (B a)\n\ntype B a = B (A Bool)", /[Uu]niform/],
  ["recursion inside a parameter", "type A a = A (B a)\n\ntype B a = B (A (B a))", /positive/],
]) {
  test("the entire component fails on " + shape, t => {
    const file = "src/Bad.elm";
    const app = project(t, { [file]: "module Bad exposing (..)\n\n" + bad + "\n" });
    const problems = JSON.stringify(app.verify(file, "--certificate=invalid.json"));
    assert.match(problems, reason);
    assert.match(problems, /Uncertified Bad.A/);
    assert.match(problems, /Uncertified Bad.B/);
    assert.ok(!fs.existsSync(path.join(app.dir, "invalid.json")));
  });
}

test("parameter variance propagates through a cycle to a later nested datatype", t => {
  const file = "src/Variance.elm";
  const positive = `module Variance exposing (..)

type A a = A (B a)
type B a = B (C a)
type C a = More (A a) | Item a
type Tree = Leaf | Node (A Tree)
`;
  const app = project(t, { [file]: positive });
  const { proof } = app.certificate(file);
  pieces(proof, "C")[5][1][1][0][1] = ["pi", "many", 0, "Bool"];
  assert.throws(() => audit(proof), /Non-positive/);
  app.write(file, positive.replace("Item a", "Item (a -> Bool)"));
  const problems = JSON.stringify(app.verify(file));
  assert.match(problems, /Uncertified Variance.Tree/);
  assert.doesNotMatch(problems, /Uncertified Variance\.[ABC]/);
});

test("nested aliases, records and unrelated imported type names preserve the dependency order", t => {
  const app = project(t, {
    "src/Foreign.elm": "module Foreign exposing (B(..))\n\ntype B = External\n",
    "src/Family.elm": `module Family exposing (..)
import Foreign

type alias Packet value = { payload : List value }
type A = A (Packet B) C
type B = B (Maybe A)
type C = C Foreign.B
`,
  });
  const { proof } = app.certificate("src/Family.elm");
  assert.deepEqual(pieces(proof, "A")[6].map(n => n.split(":").at(-1)), ["A", "B"]);
  assert.equal(pieces(proof, "C").length, 6);
});

test("a v8 archive retains the direct-field replay rules", t => {
  const file = "src/Plain.elm";
  const app = project(t, { [file]: "module Plain exposing (..)\n\ntype Plain = End | More Plain\n" });
  const { proof } = app.certificate(file);
  proof.format = "formelm-core-v8";
  audit(proof);
  const d = pieces(proof, "Plain");
  d[5][1][1][0][1] = ["app", "List", d[1]];
  assert.throws(() => audit(proof), /nested recursion/);
});

test("retained indexed fields expand imported Elm record aliases with their arguments", async t => {
  const app = project(t, {
    "src/Packet.elm": `module Packet exposing (Packet, read)

type alias Packet a = { name : String, payload : a }

read : Packet a -> a
read packet = packet.payload
`,
    "src/Delivery.felm": `module Delivery exposing (..)
import Packet exposing (Packet)

type Delivery a : Nat -> Type
    = Arrived : (item : Packet a) -> Delivery a Zero


payload : Delivery a n -> a
payload delivery =
    case delivery of
        Arrived packet ->
            Packet.read packet


theorem arrived : (p : Packet a) -> payload (Arrived p) == p.payload
arrived p =
    by refl
`,
    "src/Main.felm": worker("[ payload (Arrived (Packet \"ready\" True)) ]",
      "import Delivery exposing (..)\nimport Packet exposing (Packet)"),
  });
  const { proof } = app.certificate("src/Delivery.felm");
  assert.deepEqual(proof.modules.at(-1).indexed, ["Delivery"]);
  assert.deepEqual(await app.output("src/Main.felm"), [true]);
});

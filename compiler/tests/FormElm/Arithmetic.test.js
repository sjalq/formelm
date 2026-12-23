"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const test = require("node:test");
const { audit } = require("../../scripts/formelm-replay");
const project = require("./Project");

const laws = fs.readFileSync(path.resolve(__dirname, "../../proofs/LinearProofs.felm"), "utf8");

test("the strict comparison needs a unit step in the bound", t => {
  const file = "src/LinearProofs.felm";
  const changed = laws.replace("(x < y) == (x - y + 1 <= 0)", "(x < y) == (x - y <= 0)");
  assert.notEqual(changed, laws);
  const app = project(t, { [file]: changed });
  assert.ok(app.verify(file).some(e => e.message.startsWith("theorem strict ")));
});

test("the signed induction principle is checked down to the binary constructors", t => {
  const file = "src/LinearProofs.felm";
  const { proof } = project(t, { [file]: laws }).certificate(file);
  const induction = proof.declarations.find(d => d[1] === "author/project:LinearProofs:value:integerInduction");
  induction[3] = "Triv";
  assert.throws(() => audit(proof), /mismatch|wrong|expected/i);
});

const signed = `module Arithmetic exposing (..)


theorem cancelUnit : (x : Int) -> (x + 1) - 1 == x
cancelUnit x = by omega

theorem cancelBoth : (x : Int) -> (y : Int) -> (x + y) - x == y
cancelBoth x y = by omega

theorem reversible : (a : Int) -> (b : Int) -> Int.next (a - b) == a - Int.previous b
reversible a b = by omega

theorem tightBound : (a : Int) -> (b : Int) -> (a + 1 < b + 1) == (a < b)
tightBound a b = by omega

theorem nextOne : (n : Int) -> (n < n + 1) == True
nextOne n = by omega

theorem after : (x : Int) -> (y : Int) -> (x < y) == False -> (y < x + 1) == True
after x y outside = by omega

theorem trans : (x : Int) -> (y : Int) -> (z : Int) -> (x <= y) == True -> (y < z) == True -> (x < z) == True
trans x y z first second = by omega

theorem compare : (x : Int) -> (y : Int) -> (x <= y) == True -> (y <= x) == True -> x == y
compare x y first second = by omega

theorem negative : (x : Int) -> (x + 1 <= x) == False
negative x = by omega

theorem literal : (x : Int) -> (-3) + (x + 10) == x + 7
literal x = by omega


theorem equality : (x : Int) -> (y : Int) -> x == y -> x + x == y + y
equality x y known = by omega


theorem reflect : (x : Int) -> (y : Int) -> Int.equal x y == True -> x == y
reflect x y known = by omega


theorem opposite : (x : Int) -> (y : Int) -> (x <= y) == not (y < x)
opposite x y = by omega


theorem exactSum : (x : Int) -> (x - 9007199254740991) - 3 == x - (9007199254740991 + 3)
exactSum x = by omega
`;

const file = "src/Arithmetic.felm";

test("omega constructs signed equalities and strict, weak and transitive bounds without an import", t => {
  const app = project(t, { [file]: signed });
  const { proof, checked } = app.certificate(file);
  assert.equal(proof.modules.at(-1).theorems.length, 14);
  assert.deepEqual(proof.modules.at(-1).assumptions, []);
  const support = "formelm/standard:LinearProofs:value:";
  const trans = checked.find(d => d.name.endsWith(":Arithmetic:value:trans"));
  assert.ok(trans.dependencies.includes(support + "sumBound"));
  const lemmas = proof.declarations.filter(d => d[1].startsWith(support));
  assert.equal(lemmas.filter(d => d[1] === support + "associate").length, 1);
  const before = proof.declarations.at(-1)[3];
  proof.declarations.at(-1)[3] = "Triv";
  assert.throws(() => audit(proof), /mismatch|expected|wrong/i);
  proof.declarations.at(-1)[3] = before;
  lemmas.at(-1)[3] = "Triv";
  assert.throws(() => audit(proof), /signed arithmetic proofs/);
});

test("Nat omega keeps its proof and carries no signed library", t => {
  const app = project(t, { [file]: `module Arithmetic exposing (..)

theorem trans : (a : Nat) -> (b : Nat) -> (c : Nat) -> (a <= b) -> (b <= c) -> (a <= c)
trans a b c first second = by omega` });
  const { proof } = app.certificate(file);
  assert.ok(!proof.declarations.some(d => d[1].startsWith("formelm/standard:LinearProofs:")));
  proof.format = "formelm-core-v12";
  assert.equal(audit(proof).length, proof.declarations.length);
});

test("the signed solver rejects missing premises, false orientations and unearned strictness", t => {
  const app = project(t, { [file]: `module Arithmetic exposing (..)

theorem missing : (x : Int) -> (y : Int) -> (x < y) == True
missing x y = by omega

theorem backwards : (x : Int) -> (y : Int) -> (x < y) == True -> (y <= x) == True
backwards x y less = by omega

theorem tooStrong : (x : Int) -> (y : Int) -> (x <= y) == True -> (x < y) == True
tooStrong x y weak = by omega

theorem wrongSign : (x : Int) -> (x + 1 < x) == True
wrongSign x = by omega` });
  const errors = app.verify(file, "--certificate=bad.json");
  for (const n of ["missing", "backwards", "tooStrong", "wrongSign"]) {
    assert.ok(errors.some(e => e.message.startsWith("theorem " + n + " proof error: omega")), JSON.stringify(errors));
  }
  assert.equal(fs.existsSync(path.join(app.dir, "bad.json")), false);
});

test("a mathematical cancellation proof cannot license an overflowing Elm operation", t => {
  const app = project(t, {
    "src/Count.elm": "module Count exposing (step)\n\nstep : Int -> Int\nstep n = (n + 1) - 1\n",
    [file]: "module Arithmetic exposing (..)\nimport Count\n\n" +
      "theorem cancelUnit : (x : Int) -> (x + 1) - 1 == x\ncancelUnit x = by omega",
  });
  const errors = app.verify(file, "--certificate=bad.json");
  assert.match(JSON.stringify(errors), /exact Elm range|integer addition/i);
  assert.equal(fs.existsSync(path.join(app.dir, "bad.json")), false);
});

for (const tactic of ["omega", "auto"]) {
  test(tactic + " keeps an open comparison at the exact integer limit symbolic", t => {
    const src = `module Arithmetic exposing (..)

theorem capacity :
    (i : Int) -> (k : Int)
    -> (i <= 9007199254740991 - k) == True
    -> (k <= 9007199254740991 - i) == True
capacity i k fits =
    by ${tactic}`;
    const app = project(t, { [file]: src });
    const { checked } = app.certificate(file);
    assert.ok(checked.at(-1).dependencies.some(name => name.endsWith(":LinearProofs:value:atMost")));
    app.write(file, src.replace("(k <=", "(k <"));
    assert.match(app.verify(file)[0].message, /capacity proof error/);
  });
}

test("omega keeps conversion through transparent integer definitions", t => {
  const app = project(t, { [file]: `module Arithmetic exposing (..)

keep : Int -> Int
keep x =
    x


theorem keepInt : (x : Int) -> keep x == x
keepInt x =
    by omega` });
  const { proof } = app.certificate(file);
  assert.ok(!proof.declarations.some(d => d[1].startsWith("formelm/standard:LinearProofs:")));
});

test("induction can refute an impossible sign before splitting a conjunction", t => {
  const source = `module Arithmetic exposing (..)

stop : Int -> Bool
stop fuel =
    if fuel <= 0 then True else False


theorem exhausted :
    (fuel : Int) -> (fuel <= 0) == True
    -> (stop fuel == True) /\\ (stop fuel == True)
exhausted fuel =
    by induction fuel`;
  const app = project(t, { [file]: source });
  app.certificate(file);
  app.write(file, source.replace("if fuel <=", "if fuel <"));
  assert.match(app.verify(file)[0].message, /exhausted proof error/);
});

"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const fs = require("node:fs");
const path = require("node:path");
const project = require("./Project");
const { replay } = require("../../scripts/formelm-replay");

const dir = path.join(__dirname, "../../../examples/formelm/verified-queue-app/src");
const queue = fs.readFileSync(path.join(dir, "Queue.elm"), "utf8");
const law = "Queue.peek0 : (q : Queue Nat) -> Nat\n    requires pop q /= Nothing\n";
const header = "module Proof exposing (..)\nimport Queue exposing (Nat(..), Queue, pop, peek0, push, empty)\n\n";
const valid = "answer = peek0 (push Zero empty)\n";

function example(t, body, contract = law, source = queue) {
  return project(t, { "src/Queue.elm": source, "src/Proof.felm": header + contract + "\n" + body });
}

function certificate(app) {
  assert.deepEqual(app.verify("src/Proof.felm", "--certificate=proof.json"), []);
  const cert = JSON.parse(fs.readFileSync(path.join(app.dir, "proof.json"), "utf8"));
  assert.equal(replay(cert), cert.declarations.length);
  return cert;
}

test("qualified signatures and explicit refinements give identical proof obligations", t => {
  const a = certificate(example(t, valid));
  const b = certificate(example(t, valid, law.replace("Queue.", "refine ")));
  assert.deepEqual(a, b);
  const m = a.modules.at(-1);
  assert.equal(m.checks.length, 1);
  assert.equal(m.checks[0].target, m.contracts[0].target);
  assert.match(m.checks[0].target, /:Queue:value:peek0$/);
});

test("the checker sees branch evidence, partial application spines and wildcards", t => {
  const app = example(t, `safe q =
    case pop q of
        Just ( x, rest ) -> q |> Queue.peek0
        Nothing -> Zero

fallback q =
    case pop q of
        Nothing -> Zero
        _ -> peek0 <| q

again q =
    case pop q of
        Just _ -> peek0 q
        _ -> Zero
`);
  const cert = certificate(app);
  const m = cert.modules.at(-1);
  assert.equal(m.checks.length, 3);
  for (const check of m.checks) {
    assert.ok(check.context.some(([q]) => q === 0));
    assert.equal(check.arguments.length, 1);
  }
});

test("a precondition on generic Elm works for arbitrary parameters and explicit type arguments", t => {
  const app = project(t, {
    "src/Data.elm": `module Data exposing (first)
first xs =
    case xs of
        [] -> Nothing
        h :: _ -> Just h
`,
    "src/Proof.felm": `module Proof exposing (..)
import Data as D

D.first :
    (0 a : Type)
    -> (xs : List a)
    -> Maybe a
    requires
        xs /= []

get : List a -> Maybe a
get xs =
    case xs of
        [] -> Nothing
        _ :: _ -> D.first xs

good value = D.first [value]
`,
  });
  assert.equal(certificate(app).modules.at(-1).checks.length, 2);
});

test("Bool predicates have evidence for let, if, case and short-circuiting", t => {
  const source = `module Proof exposing (..)
get : Bool -> Bool
get b = b

refine get : (x : Bool) -> Bool
    requires x

safe v =
    if v then get v else False

viaLet =
    let
        flag = True
    in
    get flag

use x =
    if not x then False else get x

match b =
    case b of
        True -> get b
        False -> False

short b = b && get b
`;
  const app = project(t, { "src/Proof.felm": source });
  assert.equal(certificate(app).modules.at(-1).checks.length, 5);
  for (const bad of ["if b then False else get b", "b || get b", "get b && b"]) {
    app.write("src/Proof.felm", source + "\nunsafe b = " + bad + "\n");
    assert.match(app.verify("src/Proof.felm")[0].message, /Cannot prove/);
  }
});

test("an unreachable call still supplies a checked proof under a contradictory path", t => {
  const app = example(t, "dead = if False then peek0 empty else Zero\n");
  const cert = certificate(app);
  const [check] = cert.modules.at(-1).checks;
  assert.deepEqual(check.context, [[0, ["app", ["app", ["app", "Eq", "Bool"], "False"], "True"]]]);
  check.context[0][1][2] = "False";
  assert.throws(() => replay(cert));
});

test("an imported contract applies to earlier clients and the implementation module itself", t => {
  const app = example(t, "", law, queue + "\ninside = peek0 empty\n");
  const [inside] = app.verify("src/Proof.felm");
  assert.match(inside.path, /Queue\.elm$/);
  assert.match(inside.message, /'inside'/);
  app.write("src/Queue.elm", queue);
  app.write("src/User.elm", "module User exposing (bad)\nimport Queue as Q\nbad = Q.peek0 Q.empty\n");
  for (const inputs of [["User.elm", "Proof.felm"], ["Proof.felm", "User.elm"]]) {
    const [err] = app.verify(...inputs.map(f => "src/" + f));
    assert.match(err.path, /User\.elm$/);
    assert.equal(err.line, 3);
    assert.match(err.message, /'bad'/);
  }
  assert.deepEqual(app.verify("src/Proof.felm"), []);
});

test("a misleading push cannot prove nonemptiness, including with the original contract", t => {
  const wrong = queue.replace("Q front (x :: back)", "Q [] []");
  for (const declaration of [law, "refine peek0 : (q : Queue Nat) -> Nat\n"]) {
    const app = example(t, valid, declaration);
    certificate(app);
    app.write("src/Queue.elm", wrong);
    const [err] = app.verify("src/Proof.felm");
    assert.equal(err.title, "REFINEMENT CONTRACT VIOLATION");
    assert.match(err.message, /Cannot prove/);
  }
});

test("the queue's implementation theorem rules out peek0 returning a constant", t => {
  const companion = fs.readFileSync(path.join(dir, "VerifiedQueue.felm"), "utf8");
  const broken = queue.slice(0, queue.indexOf("peek0 q =")) + "peek0 _ = Zero\n";
  const app = example(t, companion.slice(companion.indexOf("theorem peekWhenPresent")), law, broken);
  const errors = app.verify("src/Proof.felm");
  assert.ok(errors.some(e => /peekSingleton/.test(e.message)));
  assert.ok(errors.some(e => /peekWhenPresent/.test(e.message)));
});

for (const [name, body] of [
  ["an empty queue", "bad = peek0 empty"],
  ["a bad branch", "bad q =\n    case pop q of\n        Nothing -> peek0 q\n        Just _ -> Zero"],
  ["a bare alias", "bad = peek0"],
  ["a record escape", "bad = { select = Queue.peek0 }"],
  ["a higher-order argument", "bad = List.map peek0 [ push Zero empty ]"],
  ["a reachable Elm branch", "bad = if True then peek0 empty else Zero"],
  ["a dependent equation", "bad : (x : Nat) -> Nat\nbad x = peek0 empty"],
]) {
  test("rejects " + name, t => {
    const app = example(t, body + "\n");
    const [err] = app.verify("src/Proof.felm");
    assert.equal(err.title, "REFINEMENT CONTRACT VIOLATION", err.message);
    assert.match(err.message, /Queue\.peek0/);
  });
}

for (const [name, declaration, message] of [
  ["missing predicate", law.split("\n")[0], /precondition/],
  ["unknown predicate", law.replace("pop", "missing"), /missing/],
  ["data predicate", law.replace("pop q /= Nothing", "q"), /proposition/],
  ["wrong domain", law.replace("Queue Nat", "Queue Bool"), /signature must match/],
  ["wrong codomain", law.replace("-> Nat", "-> Bool"), /signature must match/],
  ["duplicate target", law + "\n" + law.replace("Queue.", "refine "), /Duplicate contract/],
  ["unknown function", law.replace("Queue.peek0", "Queue.missing"), /Unknown function/],
]) {
  test("rejects a contract with " + name + " even without any calls", t => {
    const [err] = example(t, "", declaration).verify("src/Proof.felm");
    assert.match(err.message, message);
    assert.ok(err.line >= 4, JSON.stringify(err));
  });
}

test("the contracted and uncontracted functions can have the same unqualified name", t => {
  const app = example(t, "good = Other.peek0 empty\n");
  app.write("src/Other.elm", "module Other exposing (peek0)\nimport Queue exposing (Nat(..), Queue)\n" +
    "peek0 : Queue Nat -> Nat\npeek0 _ = Zero\n");
  app.write("src/Proof.felm", header + "import Other\n" + law + "\ngood = Other.peek0 empty\n");
  assert.deepEqual(certificate(app).modules.at(-1).checks, []);
  app.write("src/Proof.felm", header + "import Other exposing (peek0)\nrefine peek0 : (q : Queue Nat) -> Nat\n");
  assert.match(app.verify("src/Proof.felm")[0].message, /ambiguous/i);
});

test("all arguments must be supplied, even for a partially applied pipeline", t => {
  const prelude = "module Proof exposing (..)\n" +
    "select : Bool -> Bool -> Bool\nselect ready value = ready && value\n" +
    "refine select : (ready : Bool) -> Bool -> Bool\n    requires ready\n\n";
  const app = project(t, { "src/Proof.felm": prelude + "good = False |> select True\n" });
  assert.equal(certificate(app).modules.at(-1).checks.length, 1);
  app.write("src/Proof.felm", prelude + "bad = True |> select\n");
  assert.match(app.verify("src/Proof.felm")[0].message, /cannot escape/);
});

test("independent replay checks the signature, predicate, caller and call proof", t => {
  const validProof = certificate(example(t, valid));
  for (const corrupt of [
    m => { m.contracts = []; },
    m => { m.contracts[0].type[3] = "Bool"; },
    m => { m.contracts[0].goal = "Empty"; },
    m => { m.contracts[0].parameters = []; },
    m => { m.checks[0].caller = m.contracts[0].target; },
    m => { m.checks[0].target = "missing"; },
    m => { m.checks[0].arguments = []; },
    m => { m.checks[0].body = "False"; },
    m => { m.checks = []; },
  ]) {
    const altered = structuredClone(validProof);
    corrupt(altered.modules.at(-1));
    assert.throws(() => replay(altered));
  }
});

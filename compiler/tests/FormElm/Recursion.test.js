"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const fs = require("node:fs");
const path = require("node:path");
const project = require("./Project");
const { worker } = project;

const { audit } = require("../../scripts/formelm-replay");

const guide = fs.readFileSync(path.resolve(__dirname, "../../../docs/formelm-syntax-todo.md"), "utf8");
const parity = guide.split("## Mutually recursive functions\n")[1].split("\x60\x60\x60elm\n")[1].split("\x60\x60\x60")[0];
const source = "module Parity exposing (..)\n\n" + parity;
const program = "src/Parity.elm";
const file = "src/Laws.felm";
const laws = `module Laws exposing (..)

import Parity exposing (..)


theorem skip : (x : a) -> (xs : List a) -> oddLength (x :: xs) == evenLength xs
skip x xs =
    by refl


theorem three : oddLength [ True, False, False ] == True = by decide
`;

const group = proof => proof.declarations.filter(d => d[0] === "def" && d.length === 6);

test("ordinary polymorphic functions share a checked cycle, with no recursive annotation", async t => {
  const app = project(t, {
    [program]: source, [file]: laws,
    "src/Main.elm": worker("[ evenLength [], oddLength [ 1, 2, 3 ], oddLength [ True, False ] ]",
      "import Parity exposing (..)"),
  });
  const { proof, checked } = app.certificate(file);
  const defs = group(proof);
  assert.equal(defs.length, 2);
  assert.deepEqual(defs[0][5], defs.map(d => [d[1], [1]]));
  assert.ok(checked.find(d => d.name === defs[0][1]).dependencies.includes(defs[1][1]));
  assert.deepEqual(await app.output(), [true, true, false]);
  assert.deepEqual(app.certificate(program, file, "--standalone").proof.declarations, proof.declarations);
});

test("replay checks recursive types, bodies, group boundaries and descent independently", t => {
  const { proof } = project(t, { [program]: source }).certificate(program);
  function rejects(edit, reason) {
    const copy = structuredClone(proof);
    edit(group(copy), copy);
    assert.throws(() => audit(copy), reason);
  }
  rejects(defs => { for (const d of defs) d[5][0][1] = []; }, /Incorrect structural arguments/);
  rejects(([a, b]) => { a[3] = b[1]; b[3] = a[1]; }, /cycle without descent/);
  rejects(([a, b]) => { a[2] = b[1]; }, /forward reference/);
  rejects(([a]) => { a[3] = "True"; }, /type mismatch/i);
  rejects(([a]) => { a[5].reverse(); }, /recursive (member|group)/);
  rejects(([a]) => { a[5].push(["extra", []]); }, /boundary/);
  rejects((_, cert) => { cert.format = "formelm-core-v9"; }, /Invalid recursive group/);
});

test("a cycle can include an unchanged edge, but every trip has to descend", t => {
  const app = project(t, { [program]: source.replace("oddLength rest", "oddLength items") });
  app.certificate(program);
  app.write(program, source.replaceAll("Length rest", "Length items"));
  const diagnostics = JSON.stringify(app.verify(program, "--certificate=loop.json"));
  assert.match(diagnostics, /No argument gets smaller/);
  assert.match(diagnostics, /Uncertified Parity.evenLength/);
  assert.match(diagnostics, /Uncertified Parity.oddLength/);
  assert.ok(!fs.existsSync(path.join(app.dir, "loop.json")));
});

const nested = `module Tree exposing (..)

type Tree
    = Leaf Bool
    | Forest (List Tree)


flip : Tree -> Tree
flip tree =
    case tree of
        Leaf b ->
            Leaf (not b)

        Forest children ->
            Forest (List.map flip children)
`;

test("nested descent follows the checked List.map callback through its recursor", t => {
  const app = project(t, {
    "src/Tree.elm": nested,
    [file]: `module Laws exposing (..)

import Tree exposing (..)


theorem two :
    flip (Forest [ Leaf True, Forest [ Leaf False ] ])
        == Forest [ Leaf False, Forest [ Leaf True ] ]
two =
    by refl
`,
  });
  const { proof } = app.certificate(file);
  assert.deepEqual(group(proof)[0][5][0][1], [0]);
});

for (const [what, expression] of [
  ["the unchanged argument", "flip tree"],
  ["a larger argument", "flip (Forest [ tree ])"],
  ["a callback that uses the parent", "Forest (List.map (\\_ -> flip tree) children)"],
  ["a callback applied to a reconstructed list", "Forest (List.map flip [ tree ])"],
  ["a call under identity", "identity (flip tree)"],
  ["an unused strict argument", "always tree (flip tree)"],
]) {
  test("recursion rejects " + what, t => {
    const path = "src/Tree.elm";
    const app = project(t, { [path]: nested.replace("Forest (List.map flip children)", expression) });
    assert.match(JSON.stringify(app.verify(path)), /No argument gets smaller/);
  });
}

test("a v9 archive without recursive definitions still replays", t => {
  const { proof } = project(t, { [program]: source.split("evenLength :")[0] + "answer = True\n" }).certificate(program);
  proof.format = "formelm-core-v9";
  audit(proof);
});

test("guarded recursion sees arguments supplied after a wrapper, a branch or an alias", t => {
  const wrappers = source + `

through : List a -> Bool
through =
    evenLength


choose : Bool -> List a -> Bool
choose even =
    if even then
        evenLength

    else
        oddLength


partial : Bool -> List a -> Bool
partial _ =
    oddLength
`;
  const visible = laws + `

theorem alias : through [ True, False ] == True = by refl


theorem branch : choose False [ True ] == True = by refl


theorem wrapper : partial True [ True ] == True = by refl


theorem waiting : (xs : List Bool) -> choose True xs == evenLength xs
waiting xs =
    by refl
`;
  const app = project(t, { [program]: wrappers, [file]: visible });
  app.certificate(file);
  app.write(file, visible.replace("choose True xs == evenLength xs", "choose True xs == True"));
  const errors = app.verify(file, "--proof-fuel=600");
  assert.ok(errors.some(e => /waiting.*refl/.test(e.message)), JSON.stringify(errors));
});

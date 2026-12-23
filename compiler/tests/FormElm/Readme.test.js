"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const fs = require("node:fs");
const path = require("node:path");
const project = require("./Project");
const { worker } = project;


const readme = fs.readFileSync(path.resolve(__dirname, "../../../Readme.md"), "utf8");
const [stack, laws, vectors, cancellation] = [...readme.matchAll(/\x60{3}elm\n([\s\S]*?)\x60{3}/g)].map(match => match[1]);

test("the README companion checks the stack implementation and catches the documented mistake", async t => {
  const file = "src/Stack/Proofs.felm";
  const app = project(t, {
    "src/Stack.elm": stack,
    [file]: laws,
    "src/Main.elm": worker("[ pop (push True [ False ]) == Just ( True, [ False ] ) ]", "import Stack exposing (..)"),
  });
  const { proof } = app.certificate(file);
  assert.deepEqual(proof.modules.at(-1).theorems.map(thm => thm.name), ["roundTrip", "appendEmpty"]);
  assert.deepEqual(await app.output(), [true]);
  app.write("src/Stack.elm", stack.replace("Just ( x, rest )", "Just ( x, [] )"));
  assert.match(JSON.stringify(app.verify(file)), /roundTrip/);
});

test("the README vector example erases to a total function and rejects an empty vector", async t => {
  const file = "src/Vector.felm";
  const src = "module Vector exposing (..)\n\n" + vectors;
  const app = project(t, {
    [file]: src,
    "src/Main.felm": worker("[ Vector.head ( True, Vector.VNil ) ]", "import Vector"),
  });
  const { proof } = app.certificate(file);
  assert.deepEqual(proof.modules[0].theorems.map(thm => thm.name), ["first"]);
  assert.deepEqual(await app.output("src/Main.felm"), [true]);
  app.write(file, src.replace("head (VCons x VNil)", "head VNil"));
  assert.ok(app.verify(file).length > 0);
});

test("the README proof counts and local links match this checkout", () => {
  const suites = Object.values(require("../../proofs/obligations.json").suites);
  const binding = fs.readFileSync(path.resolve(__dirname, "../../proofs/BindingProofs.felm"), "utf8");
  assert.ok(binding.includes(cancellation + "cancel term "));
  const total = suites.reduce((n, suite) => n + suite.theorems.length, 0);
  assert.ok(readme.includes(total + " theorems in " + suites.length + " suites"));
  for (const [, link] of readme.matchAll(/(?:\]\(|(?:href|src)=")([^")]+)[)"]/g)) {
    if (link.startsWith("https://")) continue;
    const [file, heading] = link.split("#");
    const target = path.resolve(__dirname, "../../..", file);
    assert.ok(fs.existsSync(target), link);
    if (heading) {
      const headings = [...fs.readFileSync(target, "utf8").matchAll(/^#+ (.+)$/gm)];
      assert.ok(headings.some(([, name]) => name.toLowerCase().replaceAll(" ", "-") === heading), link);
    }
  }
});

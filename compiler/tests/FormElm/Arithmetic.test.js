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

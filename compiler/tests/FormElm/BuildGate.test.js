"use strict";

// Run with node --test compiler/tests/FormElm/BuildGate.test.js after building guida.
const test = require("node:test");
const assert = require("node:assert/strict");
const { spawnSync } = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const project = require("./Project");
const { replay } = require("../../scripts/formelm-replay");
const { checkProofs, replayClosures } = require("../../scripts/verify-formelm-self");

const compiler = path.resolve(__dirname, "../..");
const candidate = path.resolve(process.env.GUIDA_JS_PATH ||
  path.join(compiler, "../build/compiler/build-xhr/bin/guida.js"));

function sandbox(t) {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "formelm-gate-"));
  t.after(() => fs.rmSync(root, { force: true, recursive: true }));
  return root;
}

function suiteCopy(t) {
  const dir = sandbox(t);
  fs.cpSync(path.join(compiler, "proofs"), path.join(dir, "proofs"), { recursive: true });
  const files = JSON.parse(fs.readFileSync(path.join(dir, "proofs", "obligations.json"), "utf8"));
  for (const { file } of Object.values(files.sources)) {
    const target = path.join(dir, file);
    fs.mkdirSync(path.dirname(target), { recursive: true });
    fs.copyFileSync(path.join(compiler, file), target);
  }
  return dir;
}

function verify(file, ...flags) {
  const result = spawnSync(process.execPath,
    [path.join(compiler, "bin/index.js"), "verify", file, ...flags],
    { env: { ...process.env, GUIDA_JS_PATH: candidate }, encoding: "utf8" });
  if (result.error) throw result.error;
  assert.ok(result.status === 0 || result.status === 1, result.stderr);
  return { status: result.status, json: JSON.parse(result.stdout) };
}

test("a missing suite and an unreviewed suite both stop the build", t => {
  const dir = suiteCopy(t);
  const extra = path.join(dir, "proofs", "Extra.felm");
  fs.writeFileSync(extra, "module Extra exposing (..)\nx = ()\n");
  assert.throws(() => checkProofs(dir, [candidate]), /Proof files differ/);
  fs.unlinkSync(extra);
  fs.unlinkSync(path.join(dir, "proofs", "UniverseProofs.felm"));
  assert.throws(() => checkProofs(dir, [candidate]), /Proof files differ/);
});

test("the batch checks every suite's declared import closure before compiling", t => {
  const dir = suiteCopy(t);
  const file = path.join(dir, "proofs/obligations.json");
  const inventory = JSON.parse(fs.readFileSync(file, "utf8"));
  const suite = inventory.suites["LookupMapProofs.felm"];
  suite.imports = suite.sources.slice();
  for (const [invalid, reason] of [
    [[], /incomplete source closure/],
    [["FormElm.CoreRules", "FormElm.CoreRules"], /repeats a source/],
    [["LinearProofs", "FormElm.CoreRules"], /redundant or misplaced/],
  ]) {
    suite.sources = invalid;
    fs.writeFileSync(file, JSON.stringify(inventory));
    assert.throws(() => checkProofs(dir, [candidate]), reason);
  }
});

test("isolated replay rejects a valid proof borrowed from an unrelated suite", t => {
  const files = {};
  const inputs = ["First", "Second"].map(name => {
    files["src/" + name + ".felm"] = "module " + name + " exposing (..)\n\n" +
      "theorem yes : True == True\nyes = by refl\n";
    return { name, sources: [] };
  });
  const { proof } = project(t, files).certificate(...Object.keys(files), "--standalone");
  replayClosures(proof, inputs);
  const first = proof.declarations[proof.modules[0].through - 1][1];
  proof.declarations.at(-1)[3] = first;
  assert.equal(replay(proof), proof.declarations.length);
  assert.throws(() => replayClosures(proof, inputs), /Unknown or forward reference.*First/);
});

test("even a provable replacement with the same name and proof count fails", t => {
  const dir = suiteCopy(t);
  const file = path.join(dir, "proofs", "PositivityProofs.felm");
  const src = fs.readFileSync(file, "utf8");
  fs.writeFileSync(file, src.replace("flipPolarity StrictPos == Neg", "Neg == Neg"));
  assert.throws(() => checkProofs(dir, [candidate]), /arrowDomainFlipsStrictPosToNeg statement changed/);
  assert.ok(fs.existsSync(candidate));
});

test("the gate binds the reviewed source to its lifted program", t => {
  const dir = suiteCopy(t);
  const source = path.join(dir, "src/FormElm/CoreRules.elm");
  fs.appendFileSync(source, "\n-- This version has not been reviewed.\n");
  assert.throws(() => checkProofs(dir, [candidate]), /source changed/);
});

test("a missing theorem stops the build", t => {
  const dir = suiteCopy(t);
  const file = path.join(dir, "proofs", "PositivityProofs.felm");
  const src = fs.readFileSync(file, "utf8");
  fs.writeFileSync(file, src.slice(0, src.lastIndexOf("\ntheorem ")));
  assert.throws(() => checkProofs(dir, [candidate]), /theorem list changed/);
});

test("strict verification includes private uncertified code and preserves editor JSON", t => {
  const file = path.join(sandbox(t), "Private.elm");
  fs.writeFileSync(file, "module Private exposing (ok)\n\nok = ()\n\nspin x = spin x\n");
  const ordinary = verify(file, "--report=evidence");
  assert.equal(ordinary.status, 0);
  assert.deepEqual(ordinary.json.modules[0].uncertified.map(([name]) => name), ["spin"]);
  assert.deepEqual(verify(file, "--report=json"), { status: 0, json: [] });
  const strict = verify(file, "--strict", "--report=json");
  assert.equal(strict.status, 1);
  assert.match(JSON.stringify(strict.json), /Private\.spin/);
});

test("a missing import gives a diagnostic before canonicalization", t => {
  const file = path.join(sandbox(t), "Missing.elm");
  fs.writeFileSync(file, "module Missing exposing (x)\n\nimport Absent\n\nx = Absent.x\n");
  const result = verify(file, "--strict", "--report=json");
  assert.equal(result.status, 1);
  assert.match(JSON.stringify(result.json), /Absent/);
});

test("a failed check never writes a certificate", t => {
  const dir = sandbox(t);
  const file = path.join(dir, "False.felm");
  const output = path.join(dir, "proof.json");
  fs.writeFileSync(file, "module False exposing (..)\n\ntheorem nope : True == False =\n    by\n        refl\n");
  const result = verify(file, "--strict", "--report=json", "--certificate=" + output);
  assert.equal(result.status, 1);
  assert.equal(fs.existsSync(output), false);
});

"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const test = require("node:test");
const { spawnSync } = require("node:child_process");
const { measuredNode, options, record } = require("../../scripts/formelm-measure");
const { checkProofs, planInputs } = require("../../scripts/verify-formelm-self");
const { audit, digest } = require("../../scripts/formelm-replay");
const project = require("./Project");

const compiler = path.resolve(__dirname, "../..");
const candidate = path.resolve(process.env.GUIDA_JS_PATH ||
  path.join(compiler, "../build/compiler/build-xhr/bin/guida.js"));
const runner = path.join(compiler, "bin/index.js");
const replay = path.join(compiler, "scripts/formelm-replay.js");
const read = file => JSON.parse(fs.readFileSync(file, "utf8"));

const input = "src/Append.felm";
const append = `module Append exposing (..)

theorem right : (xs : List a) -> xs ++ [] == xs
right xs =
    by auto
`;

test("observe work spent across attempts, independently of the allowance and certificate", t => {
  const app = project(t, { [input]: append });
  const { proof } = app.certificate(input, "--standalone");
  const output = path.join(app.dir, "observed.json");
  function check(flag, reason) {
    const sample = {};
    const result = measuredNode([runner, "verify", input, "--strict", "--standalone",
      "--report=json", "--certificate=" + output, flag], { cwd: app.dir, encoding: "utf8" }, sample, true);
    assert.equal(result.status, reason ? 1 : 0, result.stdout + result.stderr);
    assert.equal(fs.existsSync(output), !reason);
    if (reason) {
      assert.match(JSON.parse(result.stdout)[0].message, reason);
    } else {
      assert.deepEqual(JSON.parse(result.stdout), []);
      assert.deepEqual(read(output), proof);
      assert.equal(audit(read(output)).length, proof.declarations.length);
      fs.unlinkSync(output);
    }
    assert.ok(sample.wallMs > 0 && sample.process.peakBytes > 0);
    const { reductionFuel, reductionByFunction, failedAlternatives } = sample.work;
    assert.ok(reductionFuel > 0 && failedAlternatives > 0);
    assert.equal(reductionFuel, Object.values(reductionByFunction).reduce((a, b) => a + b));
    return sample.work;
  }
  const enough = check("--search-steps=12");
  assert.equal(enough.goalsVisited, 3);
  assert.equal(enough.searchSteps, 4);
  assert.equal(enough.searchRuns, 1);
  for (const name of ["Evaluation$dispatch", "ApplicationHead$spine", "ApplicationHead$apply", "GlobalHead$unfold"]) {
    assert.ok(Object.hasOwn(enough.reductionByFunction, "Kernel$" + name), name);
  }
  const tight = check("--search-steps=3", /search exhausted.*3.*--search-steps/);
  assert.equal(tight.searchSteps, 3 * tight.searchRuns);
  const little = check("--proof-fuel=1", /reduction exhausted.*1.*--proof-fuel/);
  assert.ok(little.goalsVisited > 0 && little.searchSteps < enough.searchSteps);
});

test("opt-in standalone replay keeps identical JSON and rejects damaged evidence", t => {
  const app = project(t, { [input]: append });
  const { proof } = app.certificate(input, "--standalone");
  const run = (...args) => spawnSync(process.execPath, [replay, ...args, "--report=json", "proof.json"],
    { cwd: app.dir, encoding: "utf8" });
  const baseline = run();
  const measured = run("--measure=stats.json");
  assert.equal(measured.status, 0, measured.stderr);
  assert.equal(measured.stdout, baseline.stdout);
  assert.equal(measured.stderr, baseline.stderr);
  const stats = read(path.join(app.dir, "stats.json"));
  assert.equal(stats.kind, "replay");
  assert.ok(stats.ok && stats.process.peakBytes > 0);
  const [sample] = stats.replays;
  assert.equal(sample.certificateBytes, fs.statSync(path.join(app.dir, "proof.json")).size);
  assert.equal(sample.groups.reduce((n, g) => n + g.count, 0), proof.declarations.length);
  assert.ok(sample.phases.derivationsMs > 0 && sample.ok);
  assert.equal(run("--measure=proof.json").status, 1);
  assert.deepEqual(read(path.join(app.dir, "proof.json")), proof);
  proof.declarations.pop();
  app.write("proof.json", JSON.stringify(proof));
  const bad = run("--measure=bad.json");
  assert.equal(bad.status, 1);
  assert.equal(bad.stderr, run().stderr);
  assert.equal(read(path.join(app.dir, "bad.json")).ok, false);
});

function smallGate(t, ...additional) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "formelm-sample-"));
  t.after(() => fs.rmSync(dir, { force: true, recursive: true }));
  const inventory = read(path.join(compiler, "proofs/obligations.json"));
  const count = inventory.suites["CountProofs.felm"];
  const keep = new Set([...count.sources, count.name]);
  for (const name of additional) {
    keep.add(name);
    for (const dependency of inventory.suites[name + ".felm"].sources) keep.add(dependency);
  }
  for (const [file, suite] of Object.entries(inventory.suites)) {
    if (!keep.has(suite.name)) delete inventory.suites[file];
  }
  for (const name of Object.keys(inventory.sources)) {
    if (!keep.has(name)) delete inventory.sources[name];
  }
  for (const { file } of planInputs(inventory)) {
    fs.mkdirSync(path.dirname(path.join(dir, file)), { recursive: true });
    fs.copyFileSync(path.join(compiler, file), path.join(dir, file));
  }
  fs.writeFileSync(path.join(dir, "proofs/obligations.json"), JSON.stringify(inventory));
  return { dir, inventory };
}

test("each measured suite has an independent replay, a closure and a reviewed cost", t => {
  const { dir, inventory } = smallGate(t);
  const args = ["--measure-dir=" + dir, candidate];
  const settings = options(args);
  const counts = record("gate", settings, sample => checkProofs(dir, settings.args, sample));
  const stats = read(settings.file);
  assert.equal(options(args).file, settings.file);
  assert.deepEqual(stats.counts, counts);
  assert.equal(stats.counts.assumptions, 0);
  assert.equal(stats.replays.length, counts.suites + 1);
  assert.ok(stats.replays.every(r => r.ok && r.wallMs > 0));
  assert.equal(stats.verification.length, 1);
  assert.equal(stats.preview, undefined);
  const [batch] = stats.verification;
  assert.ok(batch.process.peakBytes > 0 && batch.process.pid !== stats.process.pid);
  assert.ok(batch.certificateBytes > stats.preludeBytes && stats.preludeBytes > 0);
  assert.deepEqual(batch.modules, stats.modules.map(m => m.name));
  assert.equal(stats.modules.reduce((n, m) => n + m.claims, 0), counts.theorems);
  for (const r of stats.replays.slice(1)) {
    const suite = inventory.suites[r.label + ".felm"];
    assert.deepEqual(r.closure, [...suite.sources, suite.name]);
    assert.ok(r.closureBytes > stats.preludeBytes);
  }
});

test("every review hint runs its exact closure and preserves an unchanged statement", t => {
  const source = read(path.join(compiler, "proofs/obligations.json"));
  const inputs = planInputs(source);
  const imported = new Set(inputs.flatMap(module => module.imports || []));
  for (const [name, hash] of Object.entries(source.reviewHints)) {
    const { dir, inventory } = smallGate(t, name);
    const suite = inventory.suites[name + ".felm"];
    const file = path.join(dir, "proofs", name + ".felm");
    assert.equal(imported.has(name), false);
    assert.equal(suite.sources.length, 1);
    fs.appendFileSync(file, "\n-- Harmless change to a reviewed leaf.\n");
    assert.notEqual(digest(fs.readFileSync(file, "utf8").replace(/\r\n/g, "\n")), hash);
    const metrics = { mode: "timing", verification: [], replays: [] };
    const counts = checkProofs(dir, [candidate], metrics);
    assert.deepEqual(metrics.preview.verification.map(v => v.modules), [[...suite.sources, name]]);
    assert.deepEqual(metrics.verification.map(v => v.modules), [planInputs(inventory).map(m => m.name)]);
    assert.equal(metrics.replays.length, counts.suites + 1);
    assert.ok(metrics.replays.every(r => r.ok));
  }
});

test("a changed proof can reject early but still needs the whole batch and every replay to pass", t => {
  const { dir, inventory } = smallGate(t, "PositivityProofs");
  const suite = path.join(dir, "proofs/PositivityProofs.felm");
  const original = fs.readFileSync(suite, "utf8");
  const modules = planInputs(inventory).map(module => module.name);
  const sample = () => ({ mode: "timing", verification: [], replays: [] });
  function check(metrics) {
    fs.writeFileSync(path.join(dir, "proofs/obligations.json"), JSON.stringify(inventory));
    return checkProofs(dir, [candidate], metrics);
  }

  fs.appendFileSync(suite, "\n-- Same statements.\n");
  const edited = sample();
  const counts = check(edited);
  assert.deepEqual(edited.preview.verification.map(v => v.modules), [["FormElm.CoreRules", "PositivityProofs"]]);
  assert.deepEqual(edited.verification.map(v => v.modules), [modules]);
  assert.equal(edited.replays.length, counts.suites + 1);
  assert.ok(edited.replays.every(r => r.ok));

  const count = inventory.suites["CountProofs.felm"];
  const old = count.coreSha256;
  count.coreSha256 = "wrong";
  assert.throws(() => check(sample()), /CountProofs lifted code changed/);
  count.coreSha256 = old;

  const changed = original.replace("flipPolarity StrictPos == Neg", "Neg == Neg");
  fs.writeFileSync(suite, changed);
  const reason = /arrowDomainFlipsStrictPosToNeg statement changed/;
  const rejected = sample();
  assert.throws(() => check(rejected), reason);
  assert.deepEqual(rejected.preview.verification.map(v => v.modules), [["FormElm.CoreRules", "PositivityProofs"]]);
  assert.deepEqual([rejected.verification, rejected.replays], [[], []]);

  for (const hints of [{ PositivityProofs: digest(changed) }, undefined]) {
    inventory.reviewHints = hints;
    const full = sample();
    assert.throws(() => check(full), reason);
    assert.equal(full.preview, undefined);
    assert.deepEqual(full.verification.map(v => v.modules), [modules]);
  }
});

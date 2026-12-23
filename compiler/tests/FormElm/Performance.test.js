"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const test = require("node:test");
const { spawnSync } = require("node:child_process");
const { measuredNode, options, record } = require("../../scripts/formelm-measure");
const { checkProofs, planInputs } = require("../../scripts/verify-formelm-self");
const { audit } = require("../../scripts/formelm-replay");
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

test("each measured suite has an independent replay, a closure and a reviewed cost", t => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "formelm-sample-"));
  t.after(() => fs.rmSync(dir, { force: true, recursive: true }));
  const inventory = read(path.join(compiler, "proofs/obligations.json"));
  const count = inventory.suites["CountProofs.felm"];
  const keep = new Set([...count.sources, count.name]);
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

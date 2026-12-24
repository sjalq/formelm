#!/usr/bin/env node
"use strict";

// Each candidate must prove the reviewed statements against the current Elm
// sources. The build publishes a candidate only after this process succeeds.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const os = require("node:os");
const measure = require("./formelm-measure");
const { observed, digest, preludeSize, embedded, standard, sourceEntries, linearHash } = require("./formelm-replay");
const { spawnSync } = require("node:child_process");

function proofFiles(dir, prefix = "") {
  return fs.readdirSync(dir, { withFileTypes: true }).flatMap(entry => {
    const file = prefix + entry.name;
    if (entry.isDirectory()) return proofFiles(path.join(dir, entry.name), file + "/");
    return file.endsWith(".felm") ? [file] : [];
  });
}

function checkModule(module, expected, prelude) {
  const { name } = expected;
  assert.equal(module.name, name, "Wrong module for " + name);
  assert.equal(module.identity, (expected.package || "author/project") + ":" + name, "Wrong owner for " + name);
  assert.deepEqual(module.imports, prelude.concat(expected.imports || []), name + " imports changed");
  for (const field of ["certified", "recordConstructors", "indexed", "definitions", "logical", "refinements", "uncertified", "assumptions"]) {
    assert.deepEqual(module[field], expected[field] || [], name + " has unexpected " + field);
  }

  assert.equal(module.assumptions.length, 0, name + " must have no assumptions");
  assert.deepEqual(module.adapters.map(a => a.target),
    (expected.adapters || []).map(n => module.identity + ":value:" + n), name + " adapters changed");

  const claims = expected.theorems || [];
  const names = claims.map(([n]) => n);
  assert.equal(new Set(names).size, names.length, name + " has duplicate obligations");
  assert.deepEqual(module.theorems.map(t => t.name), names, name + " theorem list changed");
  claims.forEach(([n, type], i) => {
    assert.ok(type, name + "." + n + " has no statement");
    assert.deepEqual(module.theorems[i].type, type, name + "." + n + " statement changed");
  });
}

function runCompiler(args, files, metrics, preview = false) {
  const direct = args[0] === "--exec";
  const command = direct ? args[1] : process.execPath;
  const prefix = direct ? args.slice(2) : [path.resolve(__dirname, "../bin/index.js")];
  const env = { ...process.env };
  if (!direct && args[0]) env.GUIDA_JS_PATH = path.resolve(args[0]);
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), preview ? "formelm-review-" : "formelm-replay-"));
  try {
    const file = path.join(dir, "certificate.json");
    const argv = [...prefix, "verify", ...files, "--standalone", "--strict",
      "--report=evidence", "--certificate=" + file];
    const settings = { env, encoding: "utf8", maxBuffer: Infinity, stdio: ["ignore", "pipe", "inherit"] };
    const sample = {};
    if (metrics) {
      assert.equal(command, process.execPath, "Process measurements require a Node compiler");
      metrics.verification.push(sample);
    }
    const result = metrics
      ? measure.measuredNode(argv, settings, sample, metrics.mode === "coverage")
      : spawnSync(command, argv, settings);
    if (result.error) throw result.error;
    if (preview && result.status === 1) return null;
    if (result.status !== 0) throw new Error(result.stdout || "Compiler failed: " + result.signal);
    const report = JSON.parse(result.stdout);
    const certificate = JSON.parse(fs.readFileSync(file, "utf8"));
    if (metrics) {
      sample.certificateBytes = fs.statSync(file).size;
      sample.modules = certificate.modules.map(m => m.name);
    }
    assert.equal(certificate.format, report.format);
    assert.deepEqual(certificate.modules, report.modules, "Report differs from certificate");
    return certificate;
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

// Supply each module once to the candidate. Every suite must still have
// its own exact, topologically ordered import closure in the inventory.
function planInputs(inventory) {
  const all = new Map(Object.entries(inventory.sources).map(([name, s]) => [name, { ...s, name }]));
  const suites = [];
  for (const [file, suite] of Object.entries(inventory.suites)) {
    assert.ok(!all.has(suite.name), "Ambiguous source " + suite.name);
    const module = { ...suite, imports: suite.imports || suite.sources, file: path.join("proofs", file) };
    all.set(suite.name, module);
    suites.push(module);
  }

  const inputs = new Map();
  for (const suite of suites.sort((a, b) => b.sources.length - a.sources.length)) {
    const closure = [...suite.sources, suite.name];
    assert.equal(new Set(closure).size, closure.length, suite.name + " repeats a source");
    const needed = new Set([suite.name]);
    for (const name of closure.slice().reverse()) {
      assert.ok(all.has(name), "Unknown source " + name);
      assert.ok(needed.delete(name), suite.name + " has a redundant or misplaced source " + name);
      for (const dependency of all.get(name).imports || []) needed.add(dependency);
    }
    assert.deepEqual([...needed], [], suite.name + " has an incomplete source closure");
    for (const name of closure) inputs.set(name, all.get(name));
  }
  assert.equal(inputs.size, all.size, "Missing source coverage");
  return [...inputs.values()];
}

// Isolate each theorem suite after the complete batch has passed replay.
// A stray reference to another suite must fail here even when the name
// happened to be available earlier in the batch. Reuse only the checked
// prelude and, when installed, the independently pinned arithmetic block.
function replayClosures(report, inputs, metrics) {
  observed(report, metrics, "inventory");
  if (metrics) {
    metrics.preludeBytes = measure.bytes(report.declarations.slice(0, preludeSize));
    metrics.linearLibraryBytes = 0;
    metrics.modules = [];
  }
  const entries = new Map();
  let offset = preludeSize;
  let arithmetic;
  for (const module of report.modules) {
    const body = sourceEntries(report.declarations, offset, module.through);
    const start = module.through - body.length;
    if (start !== offset) {
      assert.ok(!arithmetic, "Repeated arithmetic library");
      arithmetic = report.declarations.slice(offset, start);
      if (metrics) metrics.linearLibraryBytes = measure.bytes(arithmetic);
    }
    const usesLibrary = arithmetic && JSON.stringify(body).includes("formelm/standard:LinearProofs:");
    if (metrics) metrics.modules.push({
      name: module.name, claims: module.theorems.length, assumptions: module.assumptions.length,
      programBytes: measure.bytes(body), metadataBytes: measure.bytes(module),
      declarations: body.length, first: start, through: module.through,
    });
    entries.set(module.name, { module, body, usesLibrary });
    offset = module.through;
  }

  for (const suite of inputs) {
    if (!suite.sources) continue;
    const declarations = report.declarations.slice(0, preludeSize);
    let available = false;
    const modules = [...suite.sources, suite.name].map(name => {
      const { module, body, usesLibrary } = entries.get(name);
      if (usesLibrary && !available) {
        declarations.push(...arithmetic);
        available = true;
      }
      declarations.push(...body);
      return { ...module, through: declarations.length };
    });
    const isolated = { ...report, modules, declarations };
    observed(isolated, metrics, suite.name);
    if (metrics) {
      const sample = metrics.replays.at(-1);
      sample.closureBytes = measure.bytes(isolated);
      sample.closure = modules.map(m => m.name);
    }
  }
}

// The optional hashes only select a small leaf to check first. A changed
// source can still prove every reviewed statement. Only the full batch and
// all of its independent replays can authorize a candidate.
function checkChangedLeaf(inventory, inputs, files, args, metrics) {
  const hints = inventory.reviewHints;
  if (!hints) return;
  const imported = new Set(inputs.flatMap(module => module.imports || []));
  for (const [i, suite] of inputs.entries()) {
    const hint = hints[suite.name];
    if (!hint || imported.has(suite.name) || suite.sources?.length !== 1) continue;
    const source = suite.sources[0];
    if (!Object.hasOwn(inventory.sources, source)) continue;
    if (digest(fs.readFileSync(files[i], "utf8").replace(/\r\n/g, "\n")) === hint) continue;
    const dependency = inputs.findIndex(module => module.name === source);
    const sample = metrics && { mode: metrics.mode, verification: [] };
    if (metrics) metrics.preview = sample;
    const report = runCompiler(args, [files[dependency], files[i]], sample, true);
    if (!report || report.format !== inventory.format || report.modules.length !== 2) return;
    checkModule(report.modules[0], inputs[dependency], inventory.prelude);
    checkModule(report.modules[1], suite, inventory.prelude);
    return;
  }
}

function checkProofs(compilerDir, args, metrics) {
  const dir = path.join(compilerDir, "proofs");
  const inventory = JSON.parse(fs.readFileSync(path.join(dir, "obligations.json"), "utf8"));
  const suites = Object.keys(inventory.suites).sort();
  assert.ok(suites.length, "Missing compiler obligations");
  assert.deepEqual(proofFiles(dir).sort(), suites, "Proof files differ from the reviewed inventory");

  const counts = { suites: 0, theorems: 0, indexed: 0, definitions: 0, assumptions: 0 };
  const inputs = planInputs(inventory);
  const files = inputs.map(source => path.join(compilerDir, source.file));
  inputs.forEach((source, i) => {
    if (!source.sources) {
      const text = fs.readFileSync(files[i], "utf8").replace(/\r\n/g, "\n");
      assert.equal(digest(text), source.sourceSha256, source.name + " source changed");
    }
  });
  for (const model of standard) {
    assert.ok(Object.hasOwn(inventory.sources, model.module), "Missing library source " + model.module);
  }

  checkChangedLeaf(inventory, inputs, files, args, metrics);
  const report = runCompiler(args, files, metrics);
  const reviewed = metrics && performance.now();
  assert.equal(report.format, inventory.format);
  assert.equal(report.modules.length, files.length, "Batch source closure changed");
  let offset = preludeSize;
  inputs.forEach((source, i) => {
    const module = report.modules[i];
    checkModule(module, source, inventory.prelude);
    const body = sourceEntries(report.declarations, offset, module.through);
    offset = module.through;
    const program = source.sources ? body.filter(([tag]) => tag !== "theorem") : body;
    assert.equal(digest(JSON.stringify(program)), source.coreSha256, source.name + " lifted code changed");
    const model = embedded(report.declarations, source.name);
    if (model) {
      const normalize = JSON.stringify(program)
        .replaceAll("author/project:FormElm.", "formelm/standard:FormElm.");
      assert.deepEqual(JSON.parse(normalize), model,
        "Embedded " + source.name + " differs from the proved program");
    }
    if (!source.sources) return;
    assert.ok(module.theorems.length, source.file + " has no theorems");
    if (module.name === "LinearProofs") {
      const privateCopy = JSON.stringify(body).replaceAll(module.identity + ":", "formelm/standard:LinearProofs:");
      assert.equal(digest(privateCopy), linearHash, "Signed arithmetic proofs differ from the reviewed library");
    }
    counts.suites++;
    for (const field of ["theorems", "indexed", "definitions", "assumptions"]) {
      counts[field] += module[field].length;
    }
  });
  if (metrics) metrics.reviewMs = performance.now() - reviewed;
  replayClosures(report, inputs, metrics);
  if (metrics) metrics.counts = counts;
  return counts;
}

if (require.main === module) {
  try {
    const settings = measure.options(process.argv.slice(2));
    const counts = measure.record("gate", settings,
      metrics => checkProofs(path.resolve(__dirname, ".."), settings.args, metrics));
    console.log("FormElm checked and independently replayed compiler proofs (" +
      Object.entries(counts).map(([key, n]) => n + " " + key).join(", ") + ").");
  } catch (error) {
    console.error("FormElm rejected the compiler candidate. " + error.message);
    process.exitCode = 1;
  }
}

module.exports = { checkProofs, replayClosures, planInputs };

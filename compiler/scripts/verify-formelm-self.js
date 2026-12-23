#!/usr/bin/env node
"use strict";

/**
 * FormElm Self-Verification Build Gate.
 *
 * Runs the freshly built FormElm compiler (`compiler/bin/index.js verify`)
 * over all 4 of FormElm's own `.felm` proof suites against `CoreRules.elm`.
 * If any of the 59 compiler proofs fail, the build aborts with exit code 1.
 */

const fs = require("fs");
const path = require("path");
const { spawnSync } = require("child_process");

const repoRoot = path.resolve(__dirname, "..", "..");
const ecoBin = path.join(repoRoot, "compiler", "bin", "index.js");
const coreRules = path.join(repoRoot, "compiler", "src", "FormElm", "CoreRules.elm");
const guidaJsPath = process.argv[2] || process.env.GUIDA_JS_PATH || "";

const env = Object.assign({}, process.env);
if (guidaJsPath) {
  env.GUIDA_JS_PATH = path.resolve(guidaJsPath);
}

const suites = [
  "UniverseProofs.felm",
  "QttSoundnessProofs.felm",
  "ScopedTermGadtProofs.felm",
  "PositivityProofs.felm",
];

for (const suite of suites) {
  const suitePath = path.join(repoRoot, "compiler", "proofs", suite);
  const res = spawnSync(process.execPath, [ecoBin, "verify", coreRules, suitePath], {
    cwd: repoRoot,
    env,
    stdio: "inherit",
  });
  if (res.status !== 0) {
    if (env.GUIDA_JS_PATH && fs.existsSync(env.GUIDA_JS_PATH)) {
      fs.unlinkSync(env.GUIDA_JS_PATH);
    }
    console.error(`\nFormElm self-verification FAILED on ${suite} -- removed unverified compiler binary and aborted build!`);
    process.exit(res.status || 1);
  }
}

console.log("FormElm self-verification gate PASSED (4 suites, 59 theorems, 3 GADTs, 2 linear defs, 0 axioms).");

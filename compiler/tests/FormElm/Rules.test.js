"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const test = require("node:test");
const project = require("./Project");

const compiler = path.resolve(__dirname, "../..");
const source = "src/FormElm/CoreRules.elm";

// Change the actual implementation in a fresh application. Invoke the verifier
// directly so these failures cannot be due to the build's source fingerprints.
function mutation(suite, before, after, claim, target = source) {
  test("the proof catches a changed rule for " + claim, t => {
    const real = fs.readFileSync(path.join(compiler, target), "utf8");
    const changed = real.replace(before, after);
    assert.notEqual(changed, real);
    const proof = "proofs/" + suite + ".felm";
    const app = project(t, {
      [source]: fs.readFileSync(path.join(compiler, source), "utf8"),
      [target]: changed,
      [proof]: fs.readFileSync(path.join(compiler, proof), "utf8"),
    });
    const errors = app.verify(proof);
    assert.ok(errors.some(e => e.message.includes(claim)), JSON.stringify(errors));
  });
}

mutation("QttSoundnessProofs", "ExactUsage (usageSet usage)", "usage", "delayedContradictionCannotDrop");
mutation("QttSoundnessProofs", "if disjoint then", "if True then", "overlapAlwaysFails");
mutation("QttSoundnessProofs", "if subset a b && subset b a then", "if subset a b then", "liveBranchesMustAgree");

mutation("ScopedTermGadtProofs", "shiftIdx =\n    shiftWith natLeq natAdd",
  "shiftIdx cutoff delta index =\n    shiftWith natLeq natAdd cutoff Zero index", "shiftOne");
mutation("ScopedTermGadtProofs", "if leq cutoff index then", "if leq index cutoff then", "shiftFromCutoff");
mutation("ScopedTermGadtProofs", "found x", "outer index", "substituteBoundVariable");

mutation("UniverseProofs", "UType (maximum un vn)", "UType un", "typeLevelsTakeMaximum");
mutation("UniverseProofs", "UType (successor n)", "UType n", "typeHasSuccessor");
mutation("UniverseProofs", "leq an bn", "leq bn an", "comparisonPreservesOrder");

mutation("PositivityProofs", "arityMatches && parametersMatch", "arityMatches", "recursiveParametersCannotChange");
mutation("PositivityProofs", "if nested then", "if False then", "nestedSelfApplicationFails");
mutation("PositivityProofs", "True :: _ ->\n                            StrictPos",
  "_ :: _ ->\n                            StrictPos", "invariantParameterRejectsRecursion");

mutation("ScopedTermGadtProofs", "resolveIndex previous (\\_ -> Nothing) Just",
  "resolveIndex previous (\\_ -> Nothing) (\\_ -> Nothing)", "lookupInside");
mutation("ScopedTermGadtProofs", "ctxLookupWith predecessor", "ctxLookupWith (\\_ -> Nothing)", "lookupEncoding");
mutation("ScopedTermGadtProofs", "Succ (ctxDepth rest)", "ctxDepth rest", "entriesHaveDepth");

mutation("ScopedTermGadtProofs", "found x", "outer index", "newestLookupWith");
mutation("ScopedTermGadtProofs", "resolveIndex previous outer found prior rest",
  "resolveIndex previous outer found index rest", "outerLookupWith");

const integer = "src/FormElm/Integer.elm";
mutation("IntegerProofs", "Even (increment n)", "Odd (increment n)", "magnitudeIncrement", integer);
mutation("IntegerProofs", "previous (double (difference a b))", "next (double (difference a b))",
  "differenceBalance", integer);
mutation("IntegerProofs", "add x (negate y)", "add x y", "subtractMeaning", integer);
mutation("IntegerProofs", "negative (subtract x y)", "positive (subtract x y)", "belowMeaning", integer);

const term = "src/FormElm/Kernel/Term.elm";
mutation("BindingProofs", "(depthUnder depth)", "depth", "weakenLambda", term);
mutation("BindingProofs", "depth + 1", "depth", "weakenLambda", term);
mutation("BindingProofs", "Var (index - 1)", "Var index", "outer", term);
mutation("BindingProofs", "minors = List.map same r.minors", "minors = r.minors", "shiftRec", term);

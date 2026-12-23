"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const test = require("node:test");
const project = require("./Project");

const { sources, suites } = require("../../proofs/obligations.json");
const compiler = path.resolve(__dirname, "../..");
const source = "src/FormElm/CoreRules.elm";

function suiteFiles(suite) {
  const files = {};
  for (const name of [...suites[suite + ".felm"].sources, suite]) {
    const file = sources[name]?.file || "proofs/" + name + ".felm";
    files[sources[name] ? file : "src/" + name + ".felm"] = fs.readFileSync(path.join(compiler, file), "utf8");
  }
  return files;
}

// Change the actual implementation in a fresh application. Invoke the verifier
// directly so these failures cannot be due to the build's source fingerprints.
function mutation(suite, before, after, claim, target = source) {
  test("the proof catches a changed rule for " + claim, t => {
    const real = fs.readFileSync(path.join(compiler, target), "utf8");
    const changed = real.replace(before, after);
    assert.notEqual(changed, real);
    const proof = "src/" + suite + ".felm";
    const files = suiteFiles(suite);
    assert.ok(target in files, target);
    files[target] = changed;
    const app = project(t, files);
    const errors = app.verify(proof);
    for (const name of [claim].flat()) {
      assert.ok(errors.some(e => e.message.startsWith("theorem " + name + " ")), JSON.stringify(errors));
    }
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
mutation("BindingProofs", "(action.under state)", "state", ["weakenLambda", "cancel"], term);
mutation("BindingProofs", "depth + 1", "depth", "weakenLambda", term);
mutation("BindingProofs", "Var (index - 1)", "Var index", "outer", term);
mutation("BindingProofs", "minors = List.map same r.minors", "minors = r.minors", "shiftRec", term);

mutation("BindingProofs", "index <= 9007199254740991 - delta",
  "index < 9007199254740991 - delta", "stepIndex", term);

const universe = "src/FormElm/Universe.elm";
mutation("NormalizationProofs", "raise (normalize inner)", "normalize inner", "normalization", universe);
mutation("NormalizationProofs", "join (normalize left) (normalize right)", "normalize left", "normalization", universe);
mutation("NormalizationProofs", "Nothing :: parameter j", "Just One :: parameter j", "readParameter", universe);
mutation("NormalizationProofs", "Rules.uSuccWith (Form One []) raise",
  "Rules.uSuccWith (Form One []) identity", "readSuccessor", universe);
mutation("NormalizationProofs", "Rules.uImaxWith join", "Rules.uImaxWith (\\a _ -> a)", "readProduct", universe);
mutation("NormalizationProofs", "            applySlots slots arguments base", "            Form base slots", "substitution", universe);
mutation("NormalizationProofs", "fits x y && covered xs ys", "covered xs ys", "collectBound", universe);

const context = "src/FormElm/Kernel/Context.elm";
mutation("ContextProofs", "NVar ctx.depth", "NVar (Term.depthUnder ctx.depth)", "extension", context);
mutation("ContextProofs", "Just val ->\n                    val",
  "Just _ ->\n                    VNeutral (NVar ctx.depth)", "extension", context);
mutation("ContextProofs", "Rules.ctxExtend v ctx.envVals", "ctx.envVals", "extension", context);
mutation("ContextProofs", "depth - position - 1", "depth - position", "reflect", context);
mutation("ContextProofs", "Just (index - 1)", "Just index", "lookupFurther", term);

const variable = "src/FormElm/Kernel/Variable.elm";
mutation("VariableProofs", "Rules.canUseVar mode (toRuleQty entry.qty)", "True", "entrySound", variable);
mutation("VariableProofs", "singleton level", "singleton 0", "entrySound", variable);
mutation("VariableProofs", "(reverseIndex ctx.depth index)", "index", "inferSound", variable);
mutation("VariableProofs", "Ok ( value, fuel )", "Ok ( value, 0 )", "evalAt", variable);
mutation("VariableProofs", "Ok (Var index)", "Ok (Var level)", "quoteAt", variable);
mutation("VariableProofs", "reverseIndex ctx.depth level", "level", "inferAt", variable);
mutation("VariableProofs", "if fuel <= 0 then", "if fuel < 0 then", "exhausted", variable);

mutation("ScopeProofs", "(action.under state)", "state", "mapScope, mapList", term);
mutation("ScopeProofs", "indices = List.map same r.indices", "indices = r.indices", "mapScope, mapList", term);
mutation("ScopeProofs", "QuotSound (same a) (same r)", "QuotSound (same a) r", "mapScope, mapList", term);
mutation("WeakeningProofs", "Rules.shiftWith (<=)", "Rules.shiftWith (<)", "action", term);
mutation("WeakeningProofs", "index + delta", "index", "increment", term);

test("the scope and substitution proofs replay together in an Elm project", t => {
  const app = project(t, suiteFiles("SubstitutionProofs"));
  const { proof } = app.certificate("src/SubstitutionProofs.felm");
  assert.equal(proof.modules.at(-1).theorems.at(-1).name, "betaScope");
});

test("rewriting under a binder handles all three cases of variable substitution", t => {
  // Run this lemma on its own. A change to instantiate would otherwise
  // fail the earlier cancellation proof before the verifier reaches it.
  const files = suiteFiles("ScopeProofs");
  const body = fs.readFileSync(path.join(compiler, "proofs/SubstitutionProofs.felm"), "utf8");
  const lemma = body.slice(body.indexOf("theorem replaceIndex :"), body.indexOf("theorem substituteIndex :"));
  const file = "src/Inspect.felm";
  files[file] = [
    "module Inspect exposing (..)",
    "import FormElm.Kernel.Term exposing (..)",
    "import ScopeProofs exposing (..)",
    lemma,
  ].join("\n\n");
  const app = project(t, files);
  const { proof } = app.certificate(file, "--proof-fuel=2200");
  assert.deepEqual(proof.modules.at(-1).theorems.map(t => t.name), ["replaceIndex"]);
  for (const [before, after] of [
    ["shiftAbove 0 depth replacement", "replacement"],
    ["Var (index - 1)", "Var index"],
  ]) {
    const changed = files[term].replace(before, after);
    assert.notEqual(changed, files[term]);
    app.write(term, changed);
    const errors = app.verify(file, "--proof-fuel=2200");
    assert.ok(errors.some(e => e.message.startsWith("theorem replaceIndex ")), JSON.stringify(errors));
  }
});

mutation("FusionProofs", "App (same fn) (same arg)", "App (same arg) (same fn)",
  ["fuse", "preserve"], term);
mutation("FusionProofs", "action.variable state i", "action.variable state 0",
  ["fuse, fuseRecord, fuseList", "preserve, preserveRecord, preserveList"], term);

test("letting the equation introduce changing parameters preserves the explicit proof", t => {
  const file = "src/FusionProofs.felm";
  const files = suiteFiles("FusionProofs");
  const app = project(t, files);
  const inferred = app.certificate(file);
  const expanded = files[file].replace(/^(fuse\w* \w+) law =([\s\S]*?)(?=\n\n\ntheorem)/gm, (_, header, body) =>
    header + " =" + body.replace(/^(        case .* ->)$/gm,
      "$1\n            intro xType yType zType one two three x0 y0 z0 law"));
  assert.notEqual(expanded, files[file]);
  app.write(file, expanded.replace("domain law", "domain xType yType zType one two three x0 y0 z0 law"));
  const explicit = app.certificate(file);
  assert.deepEqual(inferred.proof.declarations, explicit.proof.declarations);
});

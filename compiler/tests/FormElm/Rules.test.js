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

// A missing lifted definition can invalidate a statement before the verifier
// even sees its proof. A later reference to a rejected proof is also a
// different failure. Keep the first diagnostic and the named ones distinct.
function proofFailures(t, errors, file, claims, fault) {
  const affected = claims.map(name => errors.find(e =>
    e.path === file && e.message.startsWith("theorem " + name + " ")));
  if (process.env.FORMELM_RULES_AUDIT === "1") {
    const diagnostic = e => e && { path: e.path, line: e.line, title: e.title, message: e.message };
    t.diagnostic("FormElm mutation " + JSON.stringify({
      ...fault, file, claims, first: diagnostic(errors[0]), affected: affected.map(diagnostic),
    }));
  }
  for (const [i, error] of affected.entries()) {
    const name = claims[i];
    assert.ok(error, "No rejection of " + file + " " + name + "\n" + JSON.stringify(errors));
    assert.equal(error.severity, "error");
    assert.ok(error.message.startsWith("theorem " + name + " proof error: ") ||
      error.message.startsWith("theorem " + name + " kernel rejected: "), error.message);
    assert.doesNotMatch(error.message,
      /unknown (global|variable|name|constructor)|unbound variable|not in scope|not imported|missing symbol/i);
  }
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
    proofFailures(t, errors, proof, [claim].flat(), { kind: "implementation", target, before, after });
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
mutation("LookupMapProofs", "resolveIndex previous (\\_ -> Nothing) Just",
  "resolveIndex previous (\\_ -> Nothing) (\\_ -> Nothing)", "lookupMapped");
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

for (const [before, after, branch] of [
  ["(action.under state)", "state", "Product"],
  ["indices = List.map same r.indices", "indices = r.indices", "Recurse"],
  ["minors = List.map same r.minors", "minors = r.minors", "Recurse"],
  ["QuotSound (same a) (same r)", "QuotSound (same a) r", "Sound"],
]) {
  test("joint induction rejects a change to " + before + " in the " + branch + " case", t => {
    const files = suiteFiles("ScopeProofs");
    const changed = files[term].replace(before, after);
    assert.notEqual(changed, files[term]);
    const app = project(t, { ...files, [term]: changed });
    const [problem] = app.verify("src/ScopeProofs.felm", "--certificate=bad.json");
    assert.match(problem.message, new RegExp("^theorem mapScope proof error: I could not finish the " + branch + " case"));
    assert.match(problem.message, /case Recurse .* ih ih1 ih2 ih3 ih4 -> /);
    assert.doesNotMatch(problem.message, /\(0 map(Scope|List) :/);
    assert.ok(!fs.existsSync(path.join(app.dir, "bad.json")));
  });
}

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
    proofFailures(t, errors, file, ["replaceIndex"], { kind: "binder", target: term, before, after });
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

test("evidence supplies erased arguments after an explicit term and between proofs", t => {
  const files = suiteFiles("InstantiationProofs");
  const file = "src/InstantiationProofs.felm";
  const app = project(t, files);
  const inferred = app.certificate(file);
  assert.equal(inferred.proof.modules.at(-1).theorems.at(-1).name, "betaMeaning");

  const expanded = {
    "src/ParallelProofs.felm": files["src/ParallelProofs.felm"].replace("fuse term law",
      "fuse term (Int -> Int) (Int -> Int) (Int -> Int) renaming renaming renaming f g h law"),
    "src/RenamingProofs.felm": files["src/RenamingProofs.felm"].replace("agree scope relation",
      "agree (9007199254740991 - amount) d term scope Int (Int -> Int) (Action (raise amount) depthUnder) renaming k f relation"),
  };
  for (const [path, source] of Object.entries(expanded)) {
    assert.notEqual(source, files[path]);
    app.write(path, source);
  }
  assert.deepEqual(app.certificate(file).proof.declarations, inferred.proof.declarations);
});

test("the parallel law detects capture in the kernel's insertion case", t => {
  const files = suiteFiles("InstantiationProofs");
  // Keep the arithmetic lemmas and drop the earlier tests of the same rule.
  // Otherwise a dependency would fail before instantiateIndex could run.
  const binding = "src/BindingProofs.felm";
  files[binding] = files[binding].replace(/theorem noCapture :[\s\S]*?(?=theorem lastShift :)/, "");
  const scope = "src/SubstitutionProofs.felm";
  files[scope] = files[scope]
    .replace(/theorem replaceIndex :[\s\S]*?(?=theorem enoughSpace :)/, "")
    .split("theorem substituteScoped :")[0];
  const app = project(t, files);
  const file = "src/InstantiationProofs.felm";
  app.certificate(file);
  app.write(term, files[term].replace("shiftAbove 0 depth replacement", "replacement"));
  const errors = app.verify(file);
  proofFailures(t, errors, file, ["instantiateIndex"], {
    kind: "binder", target: term, before: "shiftAbove 0 depth replacement", after: "replacement",
  });
  assert.ok(errors.some(e => e.message.startsWith("theorem instantiateIndex proof error: refl")), JSON.stringify(errors));
});

test("an out of scope read breaks agreement on scoped variables", t => {
  const files = suiteFiles("TraversalProofs");
  const scope = "src/ScopeProofs.felm";
  files[scope] = files[scope].split("type Frame :")[0];
  const app = project(t, files);
  const file = "src/TraversalProofs.felm";
  app.certificate(file);
  app.write(term, files[term].replace("action.variable state i", "action.variable state -1"));
  const errors = app.verify(file);
  proofFailures(t, errors, file, ["agree, agreeList"], {
    kind: "binder", target: term, before: "action.variable state i", after: "action.variable state -1",
  });
});

test("a parallel substitution has to lift under a binder", t => {
  const files = suiteFiles("ParallelProofs");
  const file = "src/ParallelProofs.felm";
  files[file] = files[file].replace("rename skip (replace (prior i))", "replace (prior i)");
  const app = project(t, files);
  const errors = app.verify(file);
  proofFailures(t, errors, file, ["extendOlder"], {
    kind: "binder", target: file, before: "rename skip (replace (prior i))", after: "replace (prior i)",
  });
});

test("a type supplied across a lambda keeps its original binder", t => {
  const files = suiteFiles("TypedBindingProofs");
  const file = "src/TypedBindingProofs.felm";
  const app = project(t, files);
  const { proof, checked } = app.certificate(file);
  assert.deepEqual(proof.modules.at(-1).theorems.map(t => t.name),
    ["contextDepth", "weakenTyped", "substituteTyped", "openIdentity"]);
  const depends = name => checked.find(d => d.name.endsWith(":" + name)).dependencies;
  assert.ok(depends("openIdentity").includes("author/project:TypedBindingProofs:value:substituteTyped"));
  assert.ok(depends("substituteTyped").includes("author/project:InstantiationProofs:value:betaMeaning"));
  assert.ok(depends("substituteTyped").includes("author/project:TypingProofs:value:substituteNewest"));
  // Inside the lambda, index zero points at the new argument.
  const original = '(Pi QMany "x" (Var 1) (Var 2))';
  const captured = files[file].replace(original, '(Pi QMany "x" (Var 1) (Var 0))');
  assert.notEqual(captured, files[file]);
  app.write(file, captured);
  const errors = app.verify(file);
  proofFailures(t, errors, file, ["openIdentity"], {
    kind: "binder", target: file, before: original, after: '(Pi QMany "x" (Var 1) (Var 0))',
  });
});

mutation("EnvironmentProofs", "listGet index envVals", "listGet 0 envVals", "evalLookup", variable);
mutation("TelescopeProofs", "(shiftAbove 0 depth)\n                            (index - depth)",
  "identity\n                            (index - depth)", ["telescopeAt", "telescope"], term);

function changedLaw(suite, before, after, ...claims) {
  test("reject a changed premise or conclusion in " + suite, t => {
    const files = suiteFiles(suite);
    const file = "src/" + suite + ".felm";
    const changed = files[file].replaceAll(before, after);
    assert.notEqual(changed, files[file]);
    const app = project(t, { ...files, [file]: changed });
    const errors = app.verify(file);
    proofFailures(t, errors, file, claims, { kind: "statement", target: file, before, after });
  });
}

changedLaw("PushProofs", "then\n        x", "then\n        Var 0", "pushIndex");
changedLaw("ReductionProofs", "(substitute 0 [ x ] body)", "(substitute 0 [ a ] body)",
  "substituteBeta", "substituteZeta");
changedLaw("TypedTelescopeProofs", "checked : Derives sig target x (parallel f a)",
  "checked : Derives sig target x a", "argumentSubstitution");
changedLaw("SignatureProofs", "-> Fresh sig name\n        -> Checked sig ty value",
  "-> Fresh (Nil Binding) name\n        -> Checked sig ty value",
  "justifiedLookup", "uniqueDeclaration");

const telescope = "src/FormElm/Kernel/Telescope.elm";
mutation("TelescopeCheckProofs", "QZero ->\n            ErasedMode", "QZero ->\n            mode",
  "modeCorrect", telescope);
mutation("TelescopeCheckProofs", "evaluate prefix domain", "evaluate values domain",
  "argumentSound", telescope);
mutation("TelescopeCheckProofs", "evaluate values term", "evaluate prefix term",
  "argumentSound", telescope);
mutation("TelescopeCheckProofs", "more rest (value :: prefix)", "more rest prefix",
  "checkSound", telescope);
mutation("TelescopeCheckProofs", "Err (InvalidRecursorArity \"telescope length mismatch\")",
  "Ok prefix", "extraArgument", telescope);
changedLaw("TelescopeSoundnessProofs", "relates expected (parallel f a)\n           )",
  "relates expected a\n           )", "domainValue");

const direct = "src/FormElm/Kernel/Direct.elm";
mutation("DirectProofs", "gather fn (arg :: args)", "gather fn (args ++ [ arg ])", "gathered", direct);
mutation("DirectProofs", "name == family", "name /= family", "otherHead", direct);
mutation("DirectProofs", "List.drop parameters args", "List.take parameters args", "namedHead", direct);

const application = "src/FormElm/Kernel/Application.elm";
const spine = "src/FormElm/Kernel/Spine.elm";
const recursor = "src/FormElm/Kernel/Recursor.elm";
const evaluationList = "src/FormElm/Kernel/EvaluationList.elm";
const recursorArguments = "src/FormElm/Kernel/RecursorArguments.elm";
const quotation = "src/FormElm/Kernel/Quotation.elm";

mutation("ApplicationProofs", "(arg :: captured)", "(captured ++ [ arg ])", "opens", application);
mutation("ApplicationProofs", "if fuel <= 0 then", "if fuel < 0 then", "exhausted", application);
mutation("ApplicationProofs", "NApp neu arg", "neu", "applyAt", application);
mutation("SpineProofs", "step left next rest", "step fuel next rest", "continues", spine);
mutation("RecursorProofs", "compute (fuel - 1)", "compute fuel", "selects", recursor);
mutation("RecursorProofs", "indices = call.indices", "indices = call.minors", "suspended", recursor);
mutation("EvaluateListProofs", "List.reverse reversed", "reversed", "collectSound", evaluationList);
mutation("EvaluateListProofs", "collect step env rest left", "collect step env rest fuel",
  "successfulStep", evaluationList);
mutation("RecursorArgumentsProofs", "afterMinors env rec.indices", "afterMinors env rec.minors",
  "failedIndices", recursorArguments);
mutation("RecursorArgumentsProofs", "reduce remaining", "reduce fuel", "assembled", recursorArguments);
mutation("QuotationProofs", "afterMinors rec.indices", "afterMinors rec.minors",
  "failedIndices", quotation);
mutation("QuotationProofs", "params motive minors indices major", "params motive indices minors major",
  "reconstructed", quotation);
mutation("QuotationProofs", "collect quote left rest", "collect quote fuel rest", "quoteStep", quotation);
changedLaw("FuelProofs", "less < fuel", "less <= fuel", "strong");
changedLaw("ApplyFuelProofs", "less < fuel", "less + 1 < fuel", "earlier");
changedLaw("MeaningProofs", "variableBody step d [ arg, value ] 1 1 value",
  "variableBody step d [ arg, value ] 0 1 value", "captured");

const evaluation = "src/FormElm/Kernel/Evaluation.elm";
mutation("GlobalMeaningProofs", "VInd name []", "VCtor name []", "registered", evaluation);
mutation("EvaluationProofs", "tail left (value :: env) body", "tail left env body", "stepAt", evaluation);
mutation("QuotientEvaluationProofs", "target fn proof neutral", "target proof fn neutral",
  "neutralLift", "src/FormElm/Kernel/QuotientEvaluation.elm");
mutation("DemandProofs", "index == List.length domains", "index /= List.length domains",
  "complete", "src/FormElm/Kernel/Demand.elm");
mutation("UnfoldProofs", "ready expose args rest remaining", "ready expose args rest fuel",
  "advance", "src/FormElm/Kernel/Unfold.elm");
mutation("GlobalHeadProofs", "if not transparent then", "if transparent then",
  "opaque", "src/FormElm/Kernel/GlobalHead.elm");
mutation("ApplicationHeadProofs", "head (arg :: pending)", "head pending",
  "starts", "src/FormElm/Kernel/ApplicationHead.elm");

mutation("SpineHeadProofs", "inner earlier (( arg, pending ) :: frames)", "inner earlier frames",
  "descend", "src/FormElm/Kernel/ApplicationHead.elm");
mutation("WorkProgressProofs", "Pending (resume :: rest)", "Pending rest",
  "instruction", "src/FormElm/Kernel/Work.elm");
mutation("EvaluationWorkProofs", "Enter remaining ( env, term )", "Enter remaining ( [], term )",
  "interpret", "src/FormElm/Kernel/EvaluationWork.elm");

mutation("RecursorWorkProofs", "Continue (\\_ -> resume current)", "Return result",
  "finish", "src/FormElm/Kernel/RecursorWork.elm");
// Use the checked successor so quote still lifts and the proof sees the wrong level.
mutation("ValueQuotationProofs", "open available closure (VNeutral (NVar depth))",
  "open available closure (VNeutral (NVar (FormElm.Kernel.Term.depthUnder depth)))", "binders", "src/FormElm/Kernel/ValueQuotation.elm");
mutation("ConversionWorkProofs", "Pending (resume :: rest) first", "Pending rest first",
  "instruction", "src/FormElm/Kernel/ConversionWork.elm");

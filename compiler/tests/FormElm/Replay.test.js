"use strict";

const assert = require("node:assert/strict");
const { execFileSync } = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const test = require("node:test");
const { replay, audit, preludeSize, legacySize } = require("../../scripts/formelm-replay");

const compiler = path.resolve(__dirname, "../..");
const cache = new Map();

function getProof(suite) {
  if (!cache.has(suite)) {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), "formelm-replay-test-"));
    try {
      const file = path.join(dir, "certificate.json");
      execFileSync(process.execPath, [path.join(compiler, "bin/index.js"), "verify",
        path.join(compiler, "src/FormElm/CoreRules.elm"), path.join(compiler, "proofs", suite + ".felm"),
        "--strict", "--certificate=" + file], { stdio: "pipe" });
      const text = fs.readFileSync(file, "utf8");
      const original = JSON.parse(text);
      assert.equal(replay(original), original.declarations.length);
      cache.set(suite, text);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  }
  return JSON.parse(cache.get(suite));
}

function reject(title, edit, reason, suite = "QttSoundnessProofs") {
  test("replay rejects " + title, () => {
    const certificate = getProof(suite);
    const named = name => {
      const decl = certificate.declarations.find(d => d[1].split(":").at(-1) === name);
      assert.ok(decl, name + " is missing");
      return decl;
    };
    edit(certificate, named);
    assert.throws(() => replay(certificate), reason);
  });
}

test("the checked dependency list includes the actual rule and proof constructors", () => {
  const checked = audit(getProof("QttSoundnessProofs"));
  const lemma = checked.find(d => d.name === "author/project:QttSoundnessProofs:value:erasedVarBlockedInComp");
  assert.deepEqual(lemma.dependencies, [
    "Bool", "Eq",
    "author/project:FormElm.CoreRules:type:CheckMode",
    "author/project:FormElm.CoreRules:type:Qty",
    "author/project:FormElm.CoreRules:value:canUseVar",
  ]);
  assert.deepEqual(lemma.assumptions, []);
});

reject("a different prelude", (_, named) => {
  named("Eq")[5].push(["Invalid", [], [0]]);
}, /prelude/);

reject("a replaced integer operation", (_, named) => {
  named("add")[3] = named("subtract")[3];
}, /FormElm\.Integer prelude/);

function truthProof() {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "formelm-probe-"));
  try {
    const file = path.join(dir, "proof.json");
    const source = path.join(dir, "Probe.felm");
    fs.writeFileSync(source, "module Probe exposing (..)\n\ntheorem truth : True == True\ntruth = by refl\n");
    execFileSync(process.execPath, [path.join(compiler, "bin/index.js"), "verify", source,
      "--standalone", "--strict", "--certificate=" + file], { stdio: "pipe" });
    const cert = JSON.parse(fs.readFileSync(file, "utf8"));
    const entry = cert.declarations.at(-1);
    const claim = ["app", ["app", ["app", "Eq", "Bool"], "True"], "True"];
    const proof = ["app", ["app", "Refl", "Bool"], "True"];
    assert.deepEqual(entry, ["theorem", "author/project:Probe:value:truth", claim, proof]);
    return { cert, entry, claim, proof };
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test("a let-bound proposition reduces in a lambda domain while its argument stays in scope", () => {
  const { cert, entry, claim, proof } = truthProof();
  const body = ["app", ["lam", "many", 0, 0], proof];
  entry[3] = ["let", ["sort", "Prop"], claim, body];
  assert.equal(replay(cert), cert.declarations.length);
  entry[3][2] = ["app", claim[1], "False"];
  assert.throws(() => replay(cert), /Probe:value:truth: Type mismatch/);
  entry[3] = body;
  assert.throws(() => replay(cert), /Probe:value:truth: Unbound variable 0/);
});

test("only proof arguments are interchangeable in the same function application", () => {
  const { cert, entry, claim } = truthProof();
  const fx = ["app", 2, 1];
  const fy = ["app", 2, 0];
  function check(domain) {
    const bind = (tag, body) => [tag, "many", ["pi", "many", domain, "Nat"],
      [tag, "many", domain, [tag, "many", domain, body]]];
    entry[2] = bind("pi", ["app", ["app", ["app", "Eq", "Nat"], fx], fy]);
    cert.modules.at(-1).theorems[0].type = entry[2];
    entry[3] = bind("lam", ["app", ["app", "Refl", "Nat"], fx]);
    return replay(cert);
  }
  assert.equal(check(claim), cert.declarations.length);
  assert.throws(() => check("Nat"), /Probe:value:truth: Type mismatch/);
  assert.throws(() => check(["sort", "Prop"]), /Probe:value:truth: Type mismatch/);
});

test("the bare Refl instance is typed at its own level without a raw declaration", () => {
  const { cert, entry } = truthProof();
  function check(instance) {
    entry[3] = instance;
    return replay(cert);
  }
  entry[2] = ["pi", 0, ["sort", 1], ["pi", 0, 0, ["app", ["app", ["app", "$u:Eq:1", 1], 0], 0]]];
  cert.modules.at(-1).theorems[0].type = entry[2];
  assert.ok(cert.declarations.every(d => !d[1].startsWith("$u:")));
  assert.equal(check("$u:Refl:1"), cert.declarations.length);
  assert.throws(() => check("$u:Refl:2"), /Probe:value:truth: Type mismatch/);
  assert.throws(() => check("$u:Refl:0"), /Invalid universe instance \$u:Refl:0/);
});

test("a theorem using a Refl instance is reusable only after the first write at that level", () => {
  const { cert, entry } = truthProof();
  const report = cert.modules.at(-1);
  const claim = n => ["pi", 0, ["sort", n],
    ["pi", 0, 0, ["app", ["app", ["app", "$u:Eq:" + n, 1], 0], 0]]];
  entry[1] = "author/project:Probe:value:reflexivity";
  entry[2] = claim(1);
  entry[3] = "$u:Refl:1";
  report.theorems[0] = { name: "reflexivity", type: entry[2] };
  const reuse = ["theorem", "author/project:Probe:value:again", claim(1), entry[1]];
  report.through = cert.declarations.push(reuse);
  report.theorems.push({ name: "again", type: reuse[2] });
  assert.ok(cert.declarations.every(d => !d[1].startsWith("$u:")));
  assert.equal(replay(cert), cert.declarations.length);
  const wrapped = n => ["app", ["lam", "many", ["sort", "Prop"], 0], claim(n)];
  const converted = ["theorem", "author/project:Probe:value:converted", wrapped(1), reuse[1]];
  report.through = cert.declarations.push(converted);
  report.theorems.push({ name: "converted", type: converted[2] });
  assert.equal(replay(cert), cert.declarations.length);
  converted[2] = report.theorems[2].type = wrapped(2);
  assert.throws(() => replay(cert), /Probe:value:converted: Type mismatch/);
  cert.declarations.pop();
  report.through--;
  report.theorems.pop();
  reuse[2] = report.theorems[1].type = claim(2);
  assert.throws(() => replay(cert), /Probe:value:again: Type mismatch/);
  reuse[2] = report.theorems[1].type = claim(1);
  cert.declarations.splice(-2, 1);
  report.through--;
  report.theorems.shift();
  assert.throws(() => replay(cert), /Unknown or forward reference author\/project:Probe:value:reflexivity/);
});

test("plain Elm builds embed the same library as bootstrap builds", () => {
  const plain = fs.readFileSync(path.join(compiler, "src-version/FormElm/BuiltinSources.elm"), "utf8");
  const template = fs.readFileSync(path.join(compiler, "cmake/FormElmBuiltinSources.elm.in"), "utf8");
  const expanded = template.replace(/@FORMELM_(\w+)@/g, (_, name) =>
    fs.readFileSync(name === "Linear"
      ? path.join(compiler, "proofs/LinearProofs.felm")
      : path.join(compiler, "src/FormElm", name + ".elm"), "utf8")
      .replaceAll("\\", "\\\\").replaceAll('"', '\\"'));
  assert.equal(plain, expanded);
});

reject("a replaced text operation", (_, named) => {
  named("startsWith")[3] = named("endsWith")[3];
}, /FormElm\.Text prelude/);

reject("a replaced count operation", (_, named) => {
  named("multiply")[3] = named("add")[3];
}, /FormElm\.Count prelude/);

test("a version 7 archive still replays without the counting operations", () => {
  const cert = getProof("QttSoundnessProofs");
  const end = legacySize + 21 + 27 + 37;
  cert.format = "formelm-core-v7";
  cert.declarations.splice(end, preludeSize - end);
  for (const mod of cert.modules) mod.through -= preludeSize - end;
  assert.equal(replay(cert), cert.declarations.length);
});

test("a version 6 archive still replays without text", () => {
  const cert = getProof("QttSoundnessProofs");
  const end = legacySize + 21 + 27;
  cert.format = "formelm-core-v6";
  cert.declarations.splice(end, preludeSize - end);
  for (const mod of cert.modules) mod.through -= preludeSize - end;
  assert.equal(replay(cert), cert.declarations.length);
});

test("a version 5 archive still replays with only the integer model", () => {
  const cert = getProof("QttSoundnessProofs");
  const end = legacySize + 21;
  cert.format = "formelm-core-v5";
  cert.declarations.splice(end, preludeSize - end);
  for (const mod of cert.modules) mod.through -= preludeSize - end;
  assert.equal(replay(cert), cert.declarations.length);
});

test("a version 4 archive still replays without the integer declarations", () => {
  const cert = getProof("QttSoundnessProofs");
  cert.format = "formelm-core-v4";
  cert.declarations.splice(legacySize, preludeSize - legacySize);
  for (const mod of cert.modules) mod.through -= preludeSize - legacySize;
  assert.equal(replay(cert), cert.declarations.length);
});

reject("an unsupported version", cert => {
  cert.format = "unknown";
}, /version/);

reject("assumptions", cert => {
  cert.modules[0].assumptions.push("quotient");
}, /assumptions/);

reject("a theorem moved into another module", (_, named) => {
  named("erasedVarBlockedInComp")[1] = "author/project:Other:value:erasedVarBlockedInComp";
}, /declaration identity/);

reject("a constructor moved into the type namespace", (_, named) => {
  const ctor = named("Qty")[5][0];
  ctor[0] = ctor[0].replace(":value:", ":type:");
}, /declaration identity/);

reject("a changed claim without its derivation", cert => {
  cert.modules.at(-1).theorems[0].type = "TrueProp";
}, /derivations/);

reject("a proof of a different proposition", (_, named) => {
  named("erasedVarBlockedInComp")[3] = "Triv";
}, /Type mismatch/);

test("replay checks every argument of a transparent partial application in both directions", () => {
  const app = (f, ...xs) => xs.reduce((head, x) => ["app", head, x], f);
  const lam = body => ["lam", "many", "Bool", body];
  const pi = body => ["pi", "many", "Bool", body];
  function certificate(args, transparent, reverse) {
    const c = getProof("QttSoundnessProofs");
    const mod = c.modules.at(-1);
    const target = mod.identity + ":value:target";
    const forward = mod.identity + ":value:forward";
    // The opaque target makes each mismatch observable even when its
    // implementation would discard that argument.
    const direct = app(target, ...args);
    const via = app(forward, 0, "False");
    const [left, right] = reverse ? [direct, via] : [via, direct];
    const type = pi(app("Eq", "Bool", left, right));
    c.declarations.push(
      ["def", target, pi(pi(pi("Bool"))), lam(lam(lam(2))), false],
      ["def", forward, pi(pi("Bool")), lam(app(target, 0, "True")), transparent],
      ["theorem", mod.identity + ":value:agrees", type, lam(app("Refl", "Bool", left))]);
    mod.definitions.push("target", "forward");
    mod.theorems.push({ name: "agrees", type });
    mod.through += 3;
    return c;
  }
  for (const reverse of [false, true]) {
    const exact = [0, "True", "False"];
    const c = certificate(exact, true, reverse);
    assert.equal(replay(c), c.declarations.length);
    assert.throws(() => replay(certificate(exact, false, reverse)), /agrees: Type mismatch/);
    for (const args of [["True", "True", "False"], [0, "False", "False"], [0, "True", "True"]]) {
      assert.throws(() => replay(certificate(args, true, reverse)), /agrees: Type mismatch/);
    }
  }
});

reject("a false conclusion even when both copies agree", (cert, named) => {
  const claim = named("erasedVarBlockedInComp");
  claim[2][2] = "True";
  cert.modules.at(-1).theorems.find(t => t.name === claim[1].split(":").at(-1)).type = claim[2];
}, /Type mismatch/);

reject("a missing declaration", cert => {
  cert.declarations.splice(preludeSize, 1);
  cert.modules.forEach(m => m.through--);
}, /Missing declarations/);

reject("a reordered dependency", (cert, named) => {
  const a = cert.declarations.indexOf(named("Qty"));
  const b = cert.declarations.indexOf(named("canUseVar"));
  const xs = cert.declarations;
  [xs[a], xs[b]] = [xs[b], xs[a]];
}, /forward reference/);

reject("a malformed branch count", (_, named) => {
  const spliceMinor = t => {
    if (!Array.isArray(t)) return false;
    if (t[0] === "rec") {
      t[5].pop();
      return true;
    }
    return t.some(spliceMinor);
  };
  assert.ok(spliceMinor(named("canUseVar")[3]));
}, /branches/);

reject("an unsupported proof node", (_, named) => {
  named("erasedVarBlockedInComp")[3] = ["axiom", "False"];
}, /Unsupported proof term/);

reject("a free de Bruijn index", (_, named) => {
  named("consumeLinearBool")[3][3] = 1;
}, /Unbound variable/);

reject("a dropped linear value", (_, named) => {
  named("consumeLinearBool")[3][3] = "False";
}, /Unused linear/);

reject("an erased variable used at runtime", (_, named) => {
  const def = named("consumeLinearBool");
  def[2][1] = def[3][1] = 0;
}, /Erased argument/);

reject("a lambda with the wrong quantity", (_, named) => {
  named("consumeLinearBool")[3][1] = "many";
}, /quantity/);

reject("a non-integral universe", (_, named) => {
  named("Qty")[4] = 0.5;
}, /universe/);

reject("storing a universe in a smaller family", (_, named) => {
  named("Qty")[5][0][1] = [["many", ["sort", 0]]];
}, /exceeds universe/);

reject("negative recursion", (_, named) => {
  named("Qty")[5][0][1] = [["many", ["pi", "many", named("Qty")[1], "Bool"]]];
}, /Non-positive/);

reject("a nonuniform recursive parameter", (_, named) => {
  named("Vec")[5][1][1][2][1][1][2] = "Bool";
}, /Non-uniform/, "ScopedTermGadtProofs");

reject("a constructor with missing result indices", (_, named) => {
  named("Fin")[5][0][2] = [];
}, /argument count/, "ScopedTermGadtProofs");

test("replay validates proof indices in the type and in stuck eliminations", () => {
  const c = getProof("ScopedTermGadtProofs");
  const mod = c.modules.at(-1);
  const app = (fn, ...args) => args.reduce((f, x) => ["app", f, x], fn);
  const family = mod.identity + ":type:Tagged";
  const tagged = h => app(family, "TrueProp", h);
  const under = (tag, body) => [tag, 0, "TrueProp", [tag, 0, "TrueProp", [tag, "many", tagged(1), body]]];
  const eliminate = h => ["rec", family, 0, ["TrueProp"],
    ["lam", 0, "TrueProp", ["lam", "many", tagged(0), "Bool"]],
    [["lam", 0, "TrueProp", "True"]], [h], 0];
  const claim = under("pi", app("Eq", "Bool", eliminate(2), eliminate(1)));
  const term = under("lam", app("Refl", "Bool", eliminate(2)));
  c.declarations.push(["ind", family, [[0, ["sort", "Prop"]]], [[0, 0]], 0,
    [[mod.identity + ":value:Tag", [[0, 0]], [0]]]], ["theorem", mod.identity + ":value:proofIndices", claim, term]);
  mod.through += 2;
  mod.indexed.push("Tagged");
  mod.theorems.push({ name: "proofIndices", type: claim });
  assert.equal(replay(c), c.declarations.length);
  // Changing the data computed by a minor is observable.
  claim[3][3][3][2][5][0][3] = "False";
  assert.throws(() => replay(c), /Type mismatch/);
});

const contradiction = ["rec", "Empty", 0, [], ["lam", 0, "Empty", "Bool"], [], [], 0];

reject("a suspended contradiction escaping a closure", (_, named) => {
  const def = named("consumeLinearBool");
  def[2] = ["pi", 1, "Bool", ["pi", "many", "Empty", "Bool"]];
  def[3] = ["lam", 1, "Bool", ["lam", "many", "Empty", contradiction]];
}, /Unused linear/);

reject("an impossible callback erasing an unrelated resource in an application", (_, named) => {
  const def = named("consumeLinearBool");
  const use = ["pi", 1, ["pi", "many", "Empty", "Bool"], "Bool"];
  def[2] = ["pi", "many", use, ["pi", 1, "Bool", "Bool"]];
  def[3] = ["lam", "many", use,
    ["lam", 1, "Bool", ["app", 1, ["lam", "many", "Empty", contradiction]]]];
}, /Unused linear/);

test("replay enters a minor's fields but stops at the closure it returns", () => {
  const c = getProof("ScopedTermGadtProofs");
  const mod = c.modules.at(-1);
  const choice = mod.identity + ":type:Choice";
  const value = n => mod.identity + ":value:" + n;
  const rec = (result, yes, no) => ["rec", choice, 0, [],
    ["lam", "many", choice, result], [yes, ["lam", 0, "Empty", no]], [], 1];
  const def = (result, yes, no) => ["def", value("get"),
    ["pi", "many", choice, ["pi", 1, "Bool", result]],
    ["lam", "many", choice, ["lam", 1, "Bool", rec(result, yes, no)]], true];
  c.declarations.push(["ind", choice, [], [], 0,
    [[value("Available"), [], []], [value("Unavailable"), [[0, "Empty"]], []]]], def("Bool", 0, contradiction));
  mod.indexed.push("Choice");
  mod.definitions.push("get");
  mod.through += 2;
  assert.equal(replay(c), c.declarations.length);
  c.declarations[c.declarations.length - 1] = def(["pi", "many", "Empty", "Bool"],
    ["lam", "many", "Empty", 1], ["lam", "many", "Empty", contradiction]);
  assert.throws(() => replay(c), /Linear usage differs/);
});

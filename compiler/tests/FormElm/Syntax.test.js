"use strict";

const assert = require("node:assert/strict");
const { spawnSync } = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const test = require("node:test");

const compiler = path.resolve(__dirname, "../..");
const examples = path.join(compiler, "../examples/formelm");

function verify(t, source, { imports = [], strict = true, extension = ".felm" } = {}) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "formelm-syntax-"));
  t.after(() => fs.rmSync(dir, { recursive: true, force: true }));
  const input = path.join(dir, source.match(/^module (\w+)/)[1] + extension);
  const cert = path.join(dir, "certificate.json");
  const erased = path.join(dir, "Erased.elm");
  fs.writeFileSync(input, source);
  // Isolate each spelling from the original companion in the source tree.
  const dependencies = imports.map(file => {
    const local = path.join(dir, path.basename(file));
    fs.copyFileSync(file, local);
    return local;
  });
  const result = spawnSync(process.execPath, [
    path.join(compiler, "bin/index.js"), "verify", "--standalone", ...dependencies, input,
    "--certificate=" + cert, "--erase=" + erased, "--report=json", ...(strict ? ["--strict"] : []),
  ], { encoding: "utf8" });
  if (result.error) throw result.error;
  const diagnostics = JSON.parse(result.stdout);
  if (result.status === 1) {
    assert.ok(diagnostics.length);
    assert.equal(fs.existsSync(cert), false);
    return { diagnostics };
  }
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(diagnostics, []);
  return {
    certificate: JSON.parse(fs.readFileSync(cert, "utf8")),
    erased: fs.readFileSync(erased, "utf8"),
  };
}

function equivalent(t, before, after, options) {
  const old = verify(t, before, options);
  const next = verify(t, after, options);
  assert.ok(old.certificate, JSON.stringify(old.diagnostics));
  assert.ok(next.certificate, JSON.stringify(next.diagnostics));
  assert.deepEqual(next.certificate, old.certificate);
  // Erasure retains the source lines for errors, including new blank lines.
  const code = s => s.split("\n").filter(line => line.trim()).join("\n");
  assert.equal(code(next.erased), code(old.erased));
}

const header = "module Example exposing (..)\n\n";

test("an Elm equation for identity can coexist with Basics.identity", t => {
  const old = "def identity : (1 x : Bool) -> Bool = \\(1 x : Bool) -> x";
  const body = "theorem same : (b : Bool) -> identity b == Basics.identity b";
  equivalent(t, header + old + "\n\n" + body + " =\n    by\n        intro b\n        refl\n",
    header + "identity : (1 x : Bool) -> Bool\nidentity x =\n    x\n\n" +
      body + "\nsame value =\n    by refl\n");
});

test("leading erased binders and direct proof terms keep their dependencies", t => {
  equivalent(t, header +
    "def keep : (0 a : Type) -> (1 x : a) -> a = \\(0 a : Type) (1 x : a) -> x\n\n" +
    "theorem kept : (b : Bool) -> keep b == b = \\(b : Bool) -> Refl Bool b\n",
    header +
    "keep :\n    (0 a : Type) -> (1 x : a) -> a\nkeep value =\n    value\n\n" +
    "theorem kept : (b : Bool) -> keep b == b\nkept b =\n    Refl Bool b\n");
});

test("the signature also types lambda arguments and argument holes", t => {
  const fn = "once : (1 x : Bool) -> ((1 y : Bool) -> Bool) -> Bool\nonce x f = f x\n\n";
  const prop = "theorem kept : (b : Bool) -> once b (\\x -> x) == b\nkept b = by refl\n";
  const checked = verify(t, header + fn + prop);
  assert.ok(checked.certificate, JSON.stringify(checked.diagnostics));
  const hole = verify(t, header + fn.replace("f x", "?answer"));
  assert.match(hole.diagnostics[0].message, /Hole \?answer/);
  assert.match(hole.diagnostics[0].message, /Bool/);
});

test("compiler linear definitions have the same core as their explicit forms", t => {
  const current = fs.readFileSync(path.join(compiler, "proofs/QttSoundnessProofs.felm"), "utf8");
  const legacy = current
    .replace(/consumeLinearBool : .*?\nconsumeLinearBool b =\n    b/,
      "def consumeLinearBool : (1 b : Bool) -> Bool = \\(1 b : Bool) -> b")
    .replace(/linearPipe : .*?\nlinearPipe x f =\n    f x/,
      "def linearPipe : (1 x : Bool) -> (f : (1 y : Bool) -> Bool) -> Bool = \\(1 x : Bool) (f : (1 y : Bool) -> Bool) -> f x");
  assert.notEqual(legacy, current);
  equivalent(t, legacy, current, { imports: [path.join(compiler, "src/FormElm/CoreRules.elm")] });
});

for (const [app, implementation, companion, claim, binders] of [
  ["verified-queue-app", "Queue", "VerifiedQueue", "pushCorrect", "a x q"],
  ["multiverse-verified", "MultiverseCore", "VerifiedMultiverse", "viewPermissionFailsClosed", "cred bulk des"],
]) {
  test(companion + " gives exactly the same proofs and erased program with introductions", t => {
    const dir = path.join(examples, app, "src");
    const current = fs.readFileSync(path.join(dir, companion + ".felm"), "utf8");
    const legacy = current.replace(new RegExp("\\n" + claim + " [^\\n]+ =\\n    by( refl)?"),
      (_, inline) => " =\n    by\n        intro " + binders + (inline ? "\n        refl" : ""));
    assert.notEqual(legacy, current);
    equivalent(t, legacy, current, { imports: [path.join(dir, implementation + ".elm")], strict: false });
  });
}

for (const [name, body, reason] of [
  ["dropped", "drop : (1 x : Bool) -> Bool\ndrop x = False", /not consumed/],
  ["duplicated", "dup : (1 x : Bool) -> Bool\ndup x = andBool x x", /linear/],
  ["erased", "leak : (0 x : Bool) -> Bool\nleak x = x", /erased/],
  ["wildcard", "lost : (1 x : Bool) -> Bool\nlost _ = _", /underscore/],
  ["renamed equation", "keep : (1 x : Bool) -> Bool\nother x = x", /same name/],
  ["duplicate argument", "bad : (1 x : Bool) -> Bool -> Bool\nbad x x = x", /different name/],
  ["wrong arity", "bad : (1 x : Bool) -> Bool\nbad x y = x", /no more arrows/],
  ["incorrect length", "type Vec a : Nat -> Type\n    = VNil : Vec a Zero\n    | VCons : (0 n : Nat) -> a -> Vec a n -> Vec a (Succ n)\n\nbad : (x : Bool) -> Vec Bool (Succ Zero)\nbad x = VNil Bool", /kernel rejected/],
  ["explicit totality", "total spin : Bool -> Bool\nspin x = spin x", /totality/],
  ["unproved termination", "spin x = spin x\n\ntheorem false : spin True == True = by refl", /spin/],
  ["unterminated comment", "ok : (1 b : Bool) -> Bool\nok b = b\n{-", /comment/],
]) {
  test("reject " + name + " even in partial mode", t => {
    const { diagnostics } = verify(t, header + body + "\n", { strict: false });
    assert.match(JSON.stringify(diagnostics), reason);
    if (["dropped", "duplicated", "erased"].includes(name)) {
      assert.equal(diagnostics[0].line, 3);
    }
  });
}

test("ordinary Elm records, comments and names remain ordinary Elm", t => {
  const src = header + "type alias Row = { value : Bool }\n\n" +
    "theorem : { value : Bool } -> Bool -- (1 ignored : Bool) -> Bool\n" +
    "theorem row = row.value\n\n" +
    "def : Bool -> Bool\ndef = theoremFromBool\n\ntheoremFromBool b = b\n";
  for (const extension of [".elm", ".felm"]) {
    const result = verify(t, src, { extension, strict: false });
    assert.equal(result.erased, src, JSON.stringify(result.diagnostics));
  }
  const rejected = verify(t, header + "keep : (1 x : Bool) -> Bool\nkeep x = x\n", { extension: ".elm" });
  assert.match(rejected.diagnostics[0].message, /ELM/);
});

for (const [name, signature, equation, character] of [
  ["an equation", "keep :\n    (0 a : Type) -> (1 x : a) -> a", "keep x =\n    x", 2],
  ["a qualified contract", "Q.peek : (xs : List Bool) -> Bool\n    requires xs /= []", "ok = Q.peek [True]", 8],
]) {
  test("Zed indexes the full signature and resolves " + name + " to it", t => {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), "formelm-editor-"));
    t.after(() => fs.rmSync(dir, { recursive: true, force: true }));
    const file = path.join(dir, "Example.felm");
    fs.writeFileSync(file, header + signature + "\n" + equation + "\n");
    const textDocument = { uri: require("node:url").pathToFileURL(file).href };
    const position = { line: 4, character };
    const input = ["documentSymbol", "definition", "hover"].map((method, id) => {
      const request = JSON.stringify({
        jsonrpc: "2.0", id, method: "textDocument/" + method, params: { textDocument, position },
      });
      return "Content-Length: " + Buffer.byteLength(request) + "\r\n\r\n" + request;
    }).join("");
    const result = spawnSync(process.execPath, [path.join(compiler, "../zed-formelm/lsp/formelm-lsp.js")],
      { input, encoding: "utf8" });
    assert.equal(result.status, 0, result.stderr);
    const [symbols, locations, hover] = result.stdout.split(/Content-Length: \d+\r\n\r\n/)
      .filter(Boolean).map(message => JSON.parse(message).result);
    assert.equal(symbols.length, 1);
    assert.equal(symbols[0].detail, signature);
    assert.equal(symbols[0].range.end.line, 3);
    assert.equal(locations[0].range.start.line, 2);
    assert.ok(hover.contents.value.includes(signature));
  });
}

test("theorem arguments determined by a supplied proof are optional", t => {
  const prefix = `module Lift exposing (..)

theorem lift : (x : Nat) -> (y : Nat) -> x == y -> Succ x == Succ y
lift x y same =
    by
        cong Succ
        exact same


theorem twice : (x : Nat) -> (y : Nat) -> x == y -> Succ (Succ x) == Succ (Succ y)
twice x y same =
    `;
  equivalent(t, prefix + "lift (Succ x) (Succ y) (lift x y same)\n", prefix + "lift (lift same)\n");
  const invalid = verify(t, prefix + "lift (lift (Refl Nat x))\n");
  assert.match(invalid.diagnostics[0].message, /mismatch|not definitionally equal/);
});

test("an equality inside an Elm case has the same proof term as explicit Eq", t => {
  const source = `module Describe exposing (..)

means : (flag : Bool) -> Nat -> Nat -> Prop
means flag x y =
    case flag of
        True ->
            Eq Nat x y

        False ->
            Not (Eq Nat x y)
`;
  equivalent(t, source, source.replace("Not (Eq Nat x y)", "x /= y").replace("Eq Nat x y", "x == y"));
});

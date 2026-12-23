"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const fs = require("node:fs");
const path = require("node:path");
const project = require("./Project");
const { worker } = project;


const { audit } = require("../../scripts/formelm-replay");
const guide = fs.readFileSync(path.resolve(__dirname, "../../../docs/formelm-syntax-todo.md"), "utf8");
const section = guide.split("## Leave universe levels implicit\n")[1].split("\n## ")[0];
const example = [...section.matchAll(/\x60{3}elm\n([\s\S]*?)\x60{3}/g)].map(m => m[1]).join("\n");
const file = "src/Poly.felm";
const source = "module Poly exposing (..)\n\n" + example;
const keep = "author/project:Poly:value:keep";
const declaration = (proof, name) => proof.declarations.find(d => d[1].endsWith(":Poly:value:" + name));

test("the guide checks one declaration at higher levels and an arbitrary maximum", async t => {
  const app = project(t, {
    [file]: source,
    "src/Main.felm": worker("[ keep False, keep True ]", "import Poly exposing (keep)"),
  });
  const { proof, checked } = app.certificate(file, "--erase=first.elm");
  const abstract = ["sort", "0.0"];
  assert.deepEqual(declaration(proof, "keep")[2], ["pi", 0, abstract, ["pi", 1, 0, 1]]);
  assert.deepEqual(declaration(proof, "keepValue")[2][2], abstract);
  for (const [claim, level] of [["keepValue", "0.0"], ["keepsAType", "1"], ["keepsTypes", "2"], ["paired", "0.0.0"]]) {
    const entry = declaration(proof, claim);
    assert.ok(entry[2].flat(Infinity).includes("$p:" + level + ":" + keep), claim);
    assert.ok(checked.find(d => d.name === entry[1]).dependencies.includes(keep));
  }
  const explicit = source.replace("keep : ", "keep : (0 a : Type height) -> ")
    .replace("keepValue : ", "keepValue : (0 a : Type height) -> ");
  app.write(file, explicit);
  const again = app.certificate(file, "--erase=second.elm");
  assert.deepEqual(again.proof, proof);
  const read = name => fs.readFileSync(path.join(app.dir, name), "utf8");
  assert.equal(read("first.elm"), read("second.elm"));
  assert.match(read("second.elm"), /keep : a -> a/);
  assert.doesNotMatch(read("second.elm"), /height|Type|\$[pu]:|theorem/);
  assert.deepEqual(await app.output("src/Main.felm"), [false, true]);
});

const recursive = `copy : (xs : List a) -> List a
copy xs =
    case xs of
        [] ->
            []

        x :: rest ->
            x :: copy rest


theorem copyWorks : (xs : List a) -> copy xs == xs
copyWorks xs =
    by
        induction xs
        case Nil -> refl
        case Cons x rest ih ->
            rewrite ih
            refl


theorem highCopy : copy [ Type, Type ] == [ Type, Type ]
highCopy =
    by refl


theorem abstractCopy : (a : Type u) -> (xs : List a) -> copy xs == xs
abstractCopy a xs =
    by exact (copyWorks xs)
`;

test("recursive lists carry the level through constructors, motive, minors and induction", async t => {
  const module = "module Poly exposing (..)\n\n" + recursive;
  const app = project(t, {
    [file]: module,
    "src/Other.felm": `module Other exposing (..)
import Poly exposing (copy, copyWorks)


theorem again : (a : Type v) -> (xs : List a) -> copy xs == xs
again a xs =
    by exact (copyWorks xs)
`,
    "src/Main.felm": worker("copy [ True, False, True ]", "import Poly exposing (copy)"),
  });
  const { proof } = app.certificate("src/Other.felm");
  assert.ok(declaration(proof, "copy")[3].flat(Infinity).includes("$u:List:0.0"));
  assert.ok(declaration(proof, "copyWorks")[3].flat(Infinity).includes("$u:Cons:0.0"));
  assert.deepEqual(await app.output("src/Main.felm"), [true, false, true]);
  const altered = structuredClone(proof);
  const rec = declaration(altered, "copy")[3][3][3];
  assert.equal(rec[0], "rec");
  rec[2] = 0;
  assert.throws(() => audit(altered), /mismatch|universe/i);
});

test("replay rejects alternate spellings, escaped variables and forged specializations", t => {
  const { proof } = project(t, { [file]: source }).certificate(file);
  const replace = (old, value) => {
    const json = JSON.stringify(proof);
    assert.ok(json.includes(old));
    return JSON.parse(json.replaceAll(old, value));
  };
  for (const level of ["0", "1,1", "-1", "01", "999999", "0.1", "0._", "0..0", "0._.0", "2"]) {
    assert.throws(() => audit(replace("$p:1:" + keep, "$p:" + level + ":" + keep)), /universe|mismatch|instance/i);
  }
  for (const level of ["0._", "0.1", "00.0", "0.0._", "1._.-1", "1.__"]) {
    assert.throws(() => audit(replace('"0.0"', JSON.stringify(level))), /universe/i);
  }
  const extra = structuredClone(proof);
  const claim = declaration(extra, "keepsAType");
  claim[3] = ["let", ["sort", "1.1"], ["sort", "0.0"], claim[3]];
  assert.throws(() => audit(extra), /escapes/);
  assert.throws(() => audit({ ...proof, format: "formelm-core-v11" }), /universe/i);
});

for (const [description, body] of [
  ["a level in its own universe", "def bad : Type u = Type u"],
  ["a variable only in the body", "def bad : Type 1 = Type u"],
  ["a variable only in a proof", "theorem bad : TrueProp = by exact (Refl (Type u) Bool)"],
  ["successor below itself", "bad : (a : Type (u + 1)) -> Type u\nbad a = a"],
  ["unrelated variables", "bad : (a : Type u) -> Type v\nbad a = a"],
  ["a cyclic equation", "theorem bad : Type u == Type (u + 1) = by refl"],
  ["an overflowing symbolic literal", "def bad : Type (max u 1000000) = Type u"],
  ["an inadmissible higher instance", "theorem bad : keep (Type 999998) == Type 999998 = by refl"],
  ["a false maximum", "theorem bad : Type (max u v) == Type u = by refl"],
  ["a constructor with a different level", "bad : (a : Type u) -> List (Type v)\nbad a = [ a ]"],
]) {
  test("reject " + description, t => {
    const prefix = source.split("theorem keepValue")[0];
    const app = project(t, { [file]: prefix + body + "\n" });
    const errors = app.verify(file, "--certificate=invalid.json");
    assert.ok(errors.length);
    assert.doesNotMatch(JSON.stringify(errors), /\$[up]:/);
    assert.ok(!fs.existsSync(path.join(app.dir, "invalid.json")));
  });
}

test("a bare Type argument stays separate and level constraints compose", t => {
  const module = `module Poly exposing (..)

theorem explicit : (a : Type) -> a == a
explicit a =
    by exact (Refl Type a)


theorem higher : (a : Type u) -> a == a
higher a =
    by exact (Refl (Type u) a)


pair : (a : Type u) -> (b : Type v) -> Type (max u v)
pair a b =
    ( a, b )


theorem swap : (a : Type u) -> (b : Type v) -> pair b a == ( b, a )
swap a b =
    by refl


atMax : (a : Type (max u v)) -> (b : Type v) -> Type (max u v)
atMax a b =
    a


theorem maxInstance : atMax Type Bool == Type
maxInstance =
    by refl


atNext : (a : Type (u + 1)) -> Type (u + 1)
atNext a =
    a


theorem nextInstance : (a : Type u) -> atNext (Type u) == Type u
nextInstance a =
    by refl
`;
  const { proof } = project(t, { [file]: module }).certificate(file);
  const at = (name, instance) => declaration(proof, name)[2].flat(Infinity).includes(instance);
  assert.ok(at("swap", "$p:0._.0,0.0:author/project:Poly:value:pair"));
  assert.ok(at("maxInstance", "$p:1,0:author/project:Poly:value:atMax"));
  assert.ok(at("nextInstance", "$p:0.0:author/project:Poly:value:atNext"));
});

test("an explicitly fixed proof cannot force an inferred theorem back to zero", t => {
  const module = `module Poly exposing (..)

theorem fixed : (0 a : Type) -> (x : a) -> x == x
fixed x =
    by refl


theorem general : (x : a) -> x == x
general x =
    by exact (fixed x)
`;
  const app = project(t, { [file]: module });
  assert.match(JSON.stringify(app.verify(file)), /general.*universe/);
});

"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const test = require("node:test");
const { audit, replay, preludeSize, legacySize } = require("../../scripts/formelm-replay");
const project = require("./Project");

const source = `module Big exposing (..)


def choose : Maybe Type -> Type
choose option =
    case option of
        Nothing ->
            Nat

        Just a ->
            a


def some : Maybe Type
some =
    Just Bool


theorem chosen : choose some == Bool =
    by refl


theorem boolIsAType : Bool == Bool =
    by refl


theorem universe : Type == Type =
    by refl


theorem higher : (a : Type 2) -> a == a =
    by
        intro a
        refl


theorem muchHigher : Type 500 == Type 500 =
    by refl


theorem mixed : ( Bool, True ) == ( Bool, True ) =
    by refl


theorem lists : [ Bool, Nat ] == Bool :: [ Nat ] =
    by refl


theorem just : Just Type Bool == Just Type Bool =
    by refl


theorem options : (v : Maybe Type) -> v == v =
    by
        intro v
        cases v
            case Nothing -> refl
            case Just t -> refl


theorem typesRewrite : (a : Type 2) -> (b : Type 2) -> a == b -> b == a =
    by
        intro a b eq
        rewrite eq
        refl


theorem props : (p : Prop) -> (x : p) -> (y : p) -> x == y =
    by
        intro p x y
        refl


theorem optionalTypes :
    (a : Type 1)
    -> (b : Type 1)
    -> a == b
    -> Maybe a == Maybe b
optionalTypes a b same =
    by
        cong Maybe
        exact same


theorem listOfTypes :
    (a : Type)
    -> (b : Type)
    -> a == b
    -> [ a, Bool ] == [ b, Bool ]
listOfTypes a b same =
    by
        rewrite same
        refl


theorem pairOfLevels :
    (a : Type 1)
    -> (x : Bool)
    -> ( a, x ) == MkPair (Type 1) Bool a x
pairOfLevels a x =
    by refl


def fallback : Result Bool Type
fallback =
    Ok Bool


theorem mixedTriple :
    (a : Type)
    -> (b : Type 1)
    -> ( a, b, True ) == MkTriple Type (Type 1) Bool a b True
mixedTriple a b =
    by refl


theorem typedTuple : (ab : ( Type, Bool )) -> ab == ab
typedTuple ab =
    by
        cases ab
        case MkPair a b -> refl


theorem result : fallback == Ok Bool =
    by refl


theorem concat : (xs : List Type) -> Bool :: xs == Cons Type Bool xs
concat xs =
    by refl


theorem allLists : (xs : List Type) -> xs == xs
allLists xs =
    by
        induction xs
        case Nil -> refl
        case Cons a rest ih ->
            rewrite ih
            refl`;

function certify(t) {
  const app = project(t, { "src/Big.felm": source });
  assert.deepEqual(app.verify("src/Big.felm", "--certificate=proof.json"), []);
  return JSON.parse(fs.readFileSync(path.join(app.dir, "proof.json"), "utf8"));
}

test("the same Elm syntax works with types as values and mixed universe levels", t => {
  const certificate = certify(t);
  const entries = audit(certificate);
  const dependencies = name => entries.find(d => d.name.endsWith(":" + name)).dependencies;
  assert.deepEqual(dependencies("optionalTypes"), ["Eq", "Maybe"]);
  assert.deepEqual(dependencies("lists"), ["Bool", "Eq", "List", "Nat"]);
  assert.deepEqual(dependencies("mixedTriple"), ["Bool", "Eq", "Triple"]);
  assert.deepEqual(certificate.modules[0].logical.sort(), ["choose", "fallback", "some"]);
  assert.ok(certificate.declarations.every(d => !d[1].startsWith("$u:")));
  assert.equal(certificate.modules[0].theorems.length, 19);
});

test("replay derives the exact primitive instance and rejects forged names or levels", t => {
  const cert = certify(t);
  const sourceText = JSON.stringify(cert);
  const replace = (was, now) => {
    assert.ok(sourceText.includes(was), "missing instance " + was);
    return JSON.parse(sourceText.replaceAll(was, now));
  };
  for (const bad of ["$u:Eq:0", "$u:Eq:01", "$u:Eq:1,1", "$u:Eq:1000000", "$u:Eq:-2",
    "$u:Bool:1", "$u:Eq:1:", "$u:Eq:Infinity", "$u:Eq:1x"]) {
    assert.throws(() => replay(replace('"$u:Eq:1"', JSON.stringify(bad))), /Invalid universe instance/);
  }
  assert.throws(() => replay(replace('"$u:Refl:1"', '"Refl"')), /mismatch|type|universe/i);
  assert.throws(() => replay(replace('"$u:MkTriple:1,2,0"', '"$u:MkTriple:2,1,0"')), /mismatch|type|universe/i);
  cert.format = "formelm-core-v4";
  cert.declarations.splice(legacySize, preludeSize - legacySize);
  cert.modules.forEach(mod => { mod.through -= preludeSize - legacySize; });
  assert.equal(replay(cert), cert.declarations.length);
  assert.throws(() => replay({ ...cert, format: "formelm-core-v3" }), /Invalid universe instance/);
});

for (const [name, claim] of [
  ["Type cannot contain itself", "def impossible : Type = Type"],
  ["distinct levels do not coerce", "def impossible : Type 1 = Bool"],
  ["the carrier must itself fit", "theorem bad : Type 999997 == Type 999997 = by refl"],
  ["the last level has no successor", "theorem bad : Type 999999 == Type 999999 = by refl"],
  ["level overflow", "theorem bad : Type 1000000 == Type = by refl"],
  ["no rounded levels", "theorem bad : Type 9007199254740993 == Type = by refl"],
  ["bad numeric quantity", "def bad : (2 a : Type) -> Type = a"],
  ["proof irrelevance is only for proofs", "theorem bad : Empty == TrueProp = by refl"],
  ["lists remain homogeneous", "theorem bad : [ Nat, Type ] == [ Nat, Type ] = by refl"],
  ["a false equality above Type", "theorem bad : List Type == Maybe Type = by refl"],
  ["the wrong element type cannot enter a container", "def bad : Maybe Type = Just True"],
]) {
  test("universe check rejects " + name, t => {
    const app = project(t, { "src/Bad.felm": "module Bad exposing (..)\n\n" + claim + "\n" });
    const errors = app.verify("src/Bad.felm", "--certificate=invalid.json");
    assert.ok(errors.length);
    assert.ok(!JSON.stringify(errors).includes("$u:"), JSON.stringify(errors));
    assert.ok(!fs.existsSync(path.join(app.dir, "invalid.json")));
  });
}

test("the universe guide computes a type in the checker", t => {
  const guide = fs.readFileSync(path.resolve(__dirname, "../../../docs/formelm-syntax-todo.md"), "utf8");
  const example = guide.split("## Pass a type as a value\n")[1].split("```elm\n")[1].split("```")[0];
  const app = project(t, { "src/Choose.felm": "module Choose exposing (..)\n\n" + example });
  assert.deepEqual(app.verify("src/Choose.felm", "--certificate=proof.json"), []);
  const cert = JSON.parse(fs.readFileSync(path.join(app.dir, "proof.json"), "utf8"));
  assert.deepEqual(cert.modules[0].logical, ["choose"]);
  assert.equal(audit(cert).filter(d => d.kind === "theorem" && d.name.includes(":Choose:")).length, 2);
});

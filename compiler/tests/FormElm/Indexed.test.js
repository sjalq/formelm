"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const fs = require("node:fs");
const path = require("node:path");
const project = require("./Project");
const { replay } = require("../../scripts/formelm-replay");

const header = `module Indexed exposing (..)

type Vec a : Nat -> Type
    = VNil : Vec a Zero
    | VCons : (0 n : Nat) -> a -> Vec a n -> Vec a (Succ n)


type Fin : Nat -> Type
    = FZ : (0 n : Nat) -> Fin (Succ n)
    | FS : (0 n : Nat) -> Fin n -> Fin (Succ n)


`;

function verify(t, body) {
  const app = project(t, { "src/Indexed.felm": header + body });
  const errors = app.verify("src/Indexed.felm", "--certificate=proof.json");
  if (errors.length) return { errors };
  const certificate = JSON.parse(fs.readFileSync(path.join(app.dir, "proof.json"), "utf8"));
  assert.equal(replay(certificate), certificate.declarations.length);
  return { errors, certificate };
}

function checked(t, body) {
  const { errors, certificate } = verify(t, body);
  assert.deepEqual(errors, []);
  return certificate;
}

const identities = `theorem vectorIdentity :
    (0 a : Type)
    -> (0 n : Nat)
    -> (xs : Vec a n)
    -> xs == xs
vectorIdentity xs =
    by
        induction xs
        case VNil -> refl
        case VCons k x rest ih ->
            cong (VCons a k x)
            exact ih

theorem finIdentity : (0 n : Nat) -> (i : Fin n) -> i == i
finIdentity i =
    by
        induction i
        case FZ n -> refl
        case FS k rest ih ->
            cong (FS k)
            exact ih
`;

test("a recursive hypothesis receives its own index, also on a partial constructor", t => {
  const explicit = checked(t, identities);
  const inferred = checked(t, identities.replace("VCons a k x", "VCons k x"));
  assert.deepEqual(inferred.declarations, explicit.declarations);
  const rec = explicit.declarations.at(-1)[3][3][3];
  assert.equal(rec[0], "rec");
  assert.equal(rec[4][1], 0);
  rec[4][1] = "many";
  assert.throws(() => replay(explicit));
});

test("constructor arguments are inferred from the signature, other fields or result", t => {
  checked(t, `singleton : (0 a : Type) -> (x : a) -> Vec a (Succ Zero)
singleton x =
    VCons x VNil


first : (0 n : Nat) -> Fin (Succ n)
first =
    \\n -> FZ


theorem same : (0 a : Type) -> (x : a) -> singleton x == VCons x VNil
same x =
    by refl


theorem valid : VCons True VNil == VCons Bool Zero True (VNil Bool)
valid =
    by refl


theorem firstIndex : (0 n : Nat) -> first n == FZ
firstIndex n =
    by refl
`);
});

test("case analysis on a known length discharges only provably impossible branches", t => {
  checked(t, `theorem noFinZero : Fin Zero -> Empty
noFinZero i =
    by
        cases i


theorem vectorHasNoElements : (0 a : Type) -> (xs : Vec a Zero) -> xs == VNil
vectorHasNoElements xs =
    by
        cases xs
        case VNil -> refl


theorem vectorNonempty : (0 a : Type) -> (0 n : Nat) -> (xs : Vec a (Succ n)) -> xs == xs
vectorNonempty xs =
    by
        cases xs
        case VCons x rest -> refl
`);
});

test("induction on a proposition binds its result index and its recursive premise", t => {
  checked(t, `theorem indexRequiresScope :
    (0 n : Nat)
    -> Fin n
    -> Succ Zero <= n
indexRequiresScope i =
    by
        induction i
        case FZ k -> omega
        case FS k rest ih -> exact (LeSucc (Succ Zero) k ih)


theorem successorPreservesOrder :
    (a : Nat)
    -> (b : Nat)
    -> a <= b
    -> Succ a <= Succ b
successorPreservesOrder a b ordered =
    by
        induction ordered
        case LeRefl -> exact (LeRefl (Succ a))
        case LeSucc k previous ih -> exact (LeSucc (Succ a) (Succ k) ih)
`);
});

test("two indices stay separate in motives, branch constraints and recursive hypotheses", t => {
  checked(t, `type Square : Nat -> Nat -> Type
    = Origin : Square Zero Zero
    | Up : (0 i : Nat) -> (0 j : Nat) -> Square i j -> Square (Succ i) (Succ j)


theorem diagonal : (0 i : Nat) -> (0 j : Nat) -> Square i j -> i == j
diagonal points =
    by
        induction points
        case Origin -> refl
        case Up previous ih ->
            cong Succ
            exact ih


theorem originUnique : (p : Square Zero Zero) -> p == Origin
originUnique p =
    by
        cases p
        case Origin -> refl
`);
});

test("specialized result types use indices and multiline constructors", t => {
  checked(t, `type Mark : Type -> Nat -> Type
    = Here : Mark Bool Zero
    | There :
        (0 n : Nat)
        -> Mark Nat (Succ n)

theorem here : Here == Here = by refl
`);
});

test("the hole shows the hypothesis at the tail length", t => {
  const { errors } = verify(t, identities.replace("cong (VCons a k x)\n            exact ih", "?goal"));
  assert.match(errors[0].message, /rest : .*Vec.* k\)/);
  assert.match(errors[0].message, /ih : \(rest == rest\)/);
});

for (const [name, body, reason] of [
  ["an absent reachable branch",
    "theorem empty : (0 n : Nat) -> Fin n -> Empty\nempty i = by\n    cases i", /missing 'case FZ/],
  ["a false index constraint",
    "theorem empty : Fin (Succ Zero) -> Empty\nempty i = by\n    cases i", /missing 'case FZ/],
  ["a bad eliminated index",
    "theorem bad : (0 n : Nat) -> (i : Fin n) -> n == Zero\nbad i = by\n    cases i\n    case _ -> refl", /refl/],
  ["an unrelated recursive hypothesis",
    identities.replace("cong (FS k)\n            exact ih", "exact ih"), /kernel rejected/],
  ["a duplicated binder", identities.replace("FS k rest ih", "FS k k ih"), /Duplicate name/],
  ["too many binders", identities.replace("FZ n ->", "FZ n x ->"), /Too many names/],
  ["a changed uniform parameter", "type Mark a : Nat -> Type\n    = Here : Mark Bool Zero", /keep the parameters/],
  ["a shadowed uniform parameter", "type Mark a : Nat -> Type\n    = Here : (0 a : Type) -> Mark a Zero", /keep the parameters/],
  ["a missing uniform parameter", "type Mark a : Nat -> Type\n    = Here : Mark Zero", /keep the parameters/],
  ["a hole in a constructor continuation", "type Mark a : Nat -> Type\n    = Here : Mark a Zero\n          -> Mark a Zero\n          ?index", /Hole \?index/],
  ["a conflicting inferred length",
    "bad : (0 a : Type) -> (x : a) -> Vec a Zero\nbad x = VCons x VNil", /kernel rejected/],
]) {
  test("indexed families reject " + name, t => {
    const { errors } = verify(t, body + "\n");
    assert.ok(errors.length);
    assert.match(errors[0].message, reason);
  });
}

const map = `map : (0 a : Type) -> (0 b : Type) -> (0 n : Nat) -> (a -> b) -> Vec a n -> Vec b n
map f xs =
    case xs of
        VNil ->
            VNil

        VCons x rest ->
            VCons (f x) (map f rest)


theorem mapIdentity :
    (0 a : Type)
    -> (0 n : Nat)
    -> (xs : Vec a n)
    -> map identity xs == xs
mapIdentity xs =
    by
        induction xs
        case VNil -> refl
        case VCons x rest ih ->
            rewrite ih
            refl
`;

test("a recursive Elm equation preserves length and map identity", t => {
  const proof = checked(t, map);
  const explicit = checked(t, map.replace("VCons x rest ->", "VCons k x rest ->")
    .replace("map f rest", "map a b k f rest"));
  assert.deepEqual(proof.declarations, explicit.declarations);
});

test("if, let and nested pattern matches use ordinary Elm layout", t => {
  checked(t, `choose : (1 x : Bool) -> Bool -> Bool
choose x b =
    if b then
        x
    else
        x

negate : (b : Bool) -> Bool
negate b =
    let
        yes = True
    in
    case b of
        True -> False
        False -> yes

theorem test : negate True == False = by refl


detect : (b : Bool) -> List Bool -> Bool
detect b list =
    case list of
        [] -> False
        x :: xs ->
            case x of
                True -> b |> not
                _ -> False

theorem detects : detect False [True] == True = by refl
`);
});

for (const [name, body, msg] of [
  ["recursing on the original vector", map.replace("map f rest", "map f xs"), /direct recursive field/],
  ["changing the function", map.replace("map f rest", "map identity rest"), /other arguments unchanged/],
  ["an incorrect explicit index", map.replace("map f rest", "map a b n f rest"), /direct recursive field/],
  ["a missing computational branch", map.replace("VNil ->\n            VNil", ""), /Missing case/],
  ["a duplicated branch", map.replace("VNil ->", "VNil -> VNil\n        VNil ->"), /Duplicate case/],
  ["a misplaced wildcard", map.replace("VNil ->", "_ ->"), /wildcard last/],
  ["an unknown constructor", map.replace("VNil ->", "FZ ->"), /constructor/],
  ["a missing field", map.replace("VCons x rest ->", "VCons rest ->"), /field names/],
  ["a dropped linear argument", "keep : (1 x : Bool) -> Bool -> Bool\nkeep x b = if b then x else False\n", /linear/i],
  ["matching on an erased value", "leak : (0 x : Bool) -> Bool\nleak x = if x then True else False\n", /erased/i],
  ["a hole in a case", map.replace("VCons (f x) (map f rest)", "?branch"), /Hole \?branch/],
]) {
  test("dependent case rejects " + name, t => {
    const { errors } = verify(t, body.split("theorem mapIdentity")[0]);
    assert.ok(errors.some(e => msg.test(e.message)), JSON.stringify(errors));
  });
}

const compact = `map : (a -> b) -> Vec a n -> Vec b n
map f xs =
    case xs of
        VNil ->
            VNil

        VCons x rest ->
            VCons (f x) (map f rest)


theorem mapIdentity :
    (xs : Vec a n)
    -> map identity xs == xs
mapIdentity xs =
    by
        induction xs
        case VNil -> refl
        case VCons x rest ih ->
            rewrite ih
            refl
`;

test("the shortest Elm signature has the same quantities, branches and derivation", t => {
  assert.deepEqual(checked(t, compact), checked(t, map));
  assert.deepEqual(checked(t, "keep : (1 x : a) -> a\nkeep x = x\n"),
    checked(t, "keep : (0 a : Type u) -> (1 x : a) -> a\nkeep a x = x\n"));
});

test("an import gives a qualified family its checked arity", t => {
  const app = project(t, {
    "src/Data.felm": header.replace("module Indexed", "module Data"),
    "src/Use.felm": "module Use exposing (..)\nimport Data as D exposing (Vec(..))\n" +
      compact.replaceAll("Vec a n", "D.Vec a n"),
  });
  assert.deepEqual(app.verify("src/Use.felm", "--certificate=use.json"), []);
  const cert = JSON.parse(fs.readFileSync(path.join(app.dir, "use.json"), "utf8"));
  assert.equal(replay(cert), cert.declarations.length);
  assert.deepEqual(cert.modules.at(-1).definitions, ["map"]);
});

test("implicit names cannot change kinds or absorb a typo in a proof", t => {
  const clash = verify(t, "bad : Vec n n -> Bool\nbad xs = True\n");
  assert.match(clash.errors[0].message, /disagree/);
  const typo = verify(t, "theorem missing : (x : Bool) -> x == typo\nmissing x = by refl\n");
  assert.match(typo.errors[0].message, /typo/);
});

test("the index of a nonempty family can be inferred through Succ", t => {
  checked(t, "weaken : Fin n -> Fin (Succ n)\nweaken i = FS i\n" +
    "first : Fin (Succ n)\nfirst = FZ\n");
});

const dependency = `type Code
    = Tag Bool


type Focus : List Bool -> (Bool -> Bool) -> Code -> Prop
    = At :
        (0 xs : List Bool) -> (0 f : Bool -> Bool) -> (0 code : Code)
        -> Focus xs f code


`;

test("a list, function and constructor index have the same proof as their explicit binders", t => {
  const ty = "Focus xs f (Tag n)";
  const inferred = checked(t, dependency +
    `theorem retain : ${ty} -> ${ty}\nretain found = found\n`);
  const explicit = checked(t, dependency +
    `theorem retain : (0 xs : List Bool) -> (0 f : Bool -> Bool) -> (0 n : Bool) -> ${ty} -> ${ty}\n` +
    "retain xs f n found = found\n");
  assert.deepEqual(inferred.declarations, explicit.declarations);
});

test("two fields cannot disagree on the type of an inferred index", t => {
  const { errors } = verify(t, dependency +
    "theorem clash : Focus xs xs (Tag n) -> True == True\nclash found = by refl\n");
  assert.match(errors[0].message, /disagree.*xs/);
});

test("an inferred list index cannot capture a bound type from another telescope", t => {
  const family = `type Box a : List a -> Prop
    = Packed : (0 xs : List a) -> Box a xs


`;
  const { errors } = verify(t, family +
    "theorem bad : (a : Type) -> Box a xs -> Box a xs\nbad a box = box\n");
  assert.match(errors[0].message, /xs/);
  checked(t, family +
    "theorem good : (a : Type) -> (0 xs : List a) -> Box a xs -> Box a xs\ngood a xs box = box\n");
});

const container = `type Bag a : List a -> Prop
    = Filled : (0 xs : List a) -> Bag a xs


`;

test("dependent free indices retain their earlier type across intervening binders", t => {
  const ty = "Bag a xs -> Bag b ys -> Bag a xs -> Bag a xs";
  const inferred = checked(t, container +
    "theorem keep : " + ty + "\nkeep first second third = first\n");
  const explicit = checked(t, container +
    "theorem keep : (0 a : Type) -> (0 xs : List a) -> (0 b : Type) -> (0 ys : List b) -> " + ty +
    "\nkeep a xs b ys first second third = first\n");
  assert.deepEqual(inferred.declarations, explicit.declarations);
});

test("dependent index inference rejects conflicting element types and local capture", t => {
  const conflict = verify(t, container +
    "theorem bad : Bag a xs -> Bag b xs -> Bag a xs\nbad first second = first\n");
  assert.match(conflict.errors[0].message, /disagree.*xs/);
  const capture = verify(t, container +
    "theorem bad : ((a : Type) -> Bag a xs) -> True == True\nbad make = by refl\n");
  assert.match(capture.errors[0].message, /xs/);
});

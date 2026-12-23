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

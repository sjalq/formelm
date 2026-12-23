"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const project = require("./Project");
const { replace, substitute, replay } = require("../../scripts/formelm-replay");

// A deliberately simple reference. Distinguish the binders in scope
// from the substitution and rebuild the entire expression.
function reference(term, bindings, scope = []) {
  if (typeof term === "symbol") return scope.includes(term) ? term : bindings.get(term) ?? term;
  if (!Array.isArray(term)) return term;
  const child = t => reference(t, bindings, scope);
  if (["lam", "pi", "let"].includes(term[0])) {
    const [tag, first, second, name, body] = term;
    return [tag, child(first), child(second), name, reference(body, bindings, [...scope, name])];
  }
  return term.map(child);
}

function generatedTerms() {
  // A recursive hypothesis may contain the very same minor and its
  // original binder again. Deliberately reuse symbols at different depths.
  const names = Array.from({ length: 8 }, () => Symbol());
  let state = 17;
  function next(n) {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
    return (state >>> 8) % n;
  }
  const variable = () => names[next(names.length)];
  function term(depth) {
    if (!depth) return next(3) ? variable() : "N";
    const child = () => term(depth - 1);
    const list = () => Object.freeze(Array.from({ length: next(3) }, child));
    const node = (...args) => Object.freeze(args);
    switch (next(8)) {
      case 0: return node("sort", next(4));
      case 1: return node("lam", "many", child(), variable(), child());
      case 2: return node("pi", 0, child(), variable(), child());
      case 3: return node("let", child(), child(), variable(), child());
      case 4: return node("rec", "N", 0, list(), child(), list(), list(), child());
      case 5: return variable();
      default: return node("app", child(), child());
    }
  }
  return { variable, term };
}

test("substitution agrees with lexical scope under nested binders and recursors", () => {
  const { variable, term } = generatedTerms();
  for (let i = 0; i < 20000; i++) {
    const t = term(4);
    const v = variable();
    const x = term(2);
    assert.deepEqual(substitute(t, v, x), reference(t, new Map([[v, x]])));
    const bindings = new Map(Array.from({ length: i % 7 }, () => [variable(), term(2)]));
    assert.deepEqual(replace(t, bindings), reference(t, bindings));
  }
});

test("simultaneous replacement stops at the binder and preserves unmodified branches", () => {
  const x = Symbol(), y = Symbol();
  const minor = ["lam", 0, "A", x, ["app", "f", x]];
  const t = ["rec", "N", 0, [x], ["let", x, y, x, ["app", x, y]], [minor], [y], x];
  assert.equal(substitute(t, Symbol(), "Z"), t);
  assert.equal(replace(t, new Map()), t);
  const result = replace(t, new Map([[x, y], [y, "B"]]));
  assert.deepEqual(result, ["rec", "N", 0, [y], ["let", y, "B", x, ["app", x, "B"]], [minor], ["B"], y]);
  assert.equal(result[5], t[5]);
  assert.deepEqual(t[3], [x]);
  assert.throws(() => substitute(["unknown", x], x, y), /Unknown expression/);
});

test("replay compares a named application in both directions only while transparent", t => {
  const app = project(t, { "src/Named.felm": `module Named exposing (..)

twice : (a -> a) -> a -> a
twice f x =
    f (f x)


flip : Bool -> Bool
flip b =
    if b then
        False

    else
        True


twiceFlip : Bool -> Bool
twiceFlip =
    twice flip


theorem forward : twiceFlip == twice flip
forward =
    by refl


theorem reverse : twice flip == twiceFlip
reverse =
    by refl
` });
  const { proof } = app.certificate("src/Named.felm");
  const alias = proof.declarations.find(d => d[1].endsWith(":twiceFlip"));
  assert.equal(alias[3][0], "app");
  assert.equal(alias[4], true);
  alias[4] = false;
  assert.throws(() => replay(proof), /:forward: Type mismatch/);
  alias[4] = true;
  alias[3][2] = ["lam", "many", "Bool", "True"];
  assert.throws(() => replay(proof), /:forward: Type mismatch/);
});

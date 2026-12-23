"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const { audit } = require("../../scripts/formelm-replay");
const project = require("./Project");

const file = "src/Proof.felm";
const source = body => "module Proof exposing (..)\n\n" + body + "\n";

const append = source(`theorem right : (xs : List a) -> xs ++ [] == xs
right xs =
    by auto`);

test("auto reconstructs the same recursor as induction and replay checks each minor", t => {
  const app = project(t, { [file]: append });
  const { proof } = app.certificate(file);
  app.write(file, append.replace("by auto", "by induction xs"));
  const explicit = app.certificate(file);
  assert.deepEqual(proof.declarations, explicit.proof.declarations);
  const rec = proof.declarations.at(-1)[3][3][3];
  assert.deepEqual(rec.slice(0, 2), ["rec", "List"]);
  rec[5][1] = rec[5][0];
  assert.throws(() => audit(proof), /mismatch|expected|wrong/i);
});

test("the goal, split and two branches share one allowance", t => {
  const app = project(t, { [file]: append });
  const [failure] = app.verify(file, "--search-steps=3", "--proof-fuel=500000");
  assert.match(failure.message, /search exhausted.*3.*--search-steps/);
  assert.match(failure.message, /xs : .*List/);
  app.certificate(file, "--search-steps=4");
  const [reduction] = app.verify(file, "--proof-fuel=1");
  assert.match(reduction.message, /reduction exhausted.*1.*--proof-fuel/);
  assert.doesNotMatch(reduction.message, /--search-steps/);
});

test("a written induction also shares search steps between inferred cases", t => {
  const app = project(t, { [file]: append.replace("by auto", "by induction xs") });
  const [failure] = app.verify(file, "--search-steps=1");
  assert.match(failure.message, /could not finish the Cons case/);
  assert.match(failure.message, /search exhausted.*1.*--search-steps/);
  app.certificate(file, "--search-steps=2");
});

test("search budgets must be positive exact integers", t => {
  const app = project(t, { [file]: append });
  for (const n of ["0", "-1", "2.1", "9007199254740992"]) {
    const result = app.run("verify", file, "--search-steps=" + n);
    assert.notEqual(result.status, 0);
    assert.match(result.stdout + result.stderr, /search-steps/);
  }
});

test("failed constructors restore the context and tied choices follow declaration order", t => {
  const app = project(t, { [file]: source(`
type Choose : Nat -> Prop
    = Wrong : (0 n : Nat) -> (0 bad : (x : Bool) -> x == False) -> Choose n
    | Next : (0 n : Nat) -> Choose (Succ n)
    | Last : (0 n : Nat) -> Choose n


theorem result : (n : Nat) -> Choose (Succ n)
result n =
    by auto`) });
  const first = app.certificate(file);
  const second = app.certificate(file);
  assert.deepEqual(first.proof.declarations, second.proof.declarations);
  assert.match(JSON.stringify(first.proof.declarations.at(-1)[3]), /:Next/);
  assert.doesNotMatch(JSON.stringify(first.proof.declarations.at(-1)[3]), /:Wrong|:Last/);
});

test("auto composes local functions, constructor premises and contradiction", t => {
  const app = project(t, { [file]: source(`
theorem combine : (p : Prop) -> (q : Prop) -> (p -> q) -> p -> And p q
combine p q f h =
    by auto


theorem right : (p : Prop) -> (q : Prop) -> p -> Or q p
right p q here =
    by auto


theorem absurd : (p : Prop) -> (q : Prop) -> p -> (p -> Empty) -> q
absurd p q yes no =
    by auto


theorem step : (n : Nat) -> LeNat n (Succ n)
step n =
    by auto`) });
  const { proof } = app.certificate(file);
  assert.equal(proof.modules.at(-1).theorems.length, 4);
  assert.ok(!JSON.stringify(proof).includes("formelm/standard:LinearProofs:"));
});

test("the integer proof and its premise spend the same search budget", t => {
  const claim = source(`theorem next : (a : Int) -> (b : Int) -> (a < b) == True -> (a + 1 <= b) == True
next a b smaller =
    by auto`);
  const app = project(t, { [file]: claim });
  assert.match(app.verify(file, "--search-steps=1")[0].message, /search exhausted/);
  const { checked } = app.certificate(file);
  assert.ok(checked.at(-1).dependencies.some(key => key.includes(":LinearProofs:")));
  app.write(file, claim.replace("(a < b)", "(a <= b)"));
  assert.match(app.verify(file)[0].message, /auto could not prove/);
});

test("auto sees only accessible earlier proofs, even with a qualified import", t => {
  const lemma = `theorem twice : (b : Bool) -> True == True -> turn (turn b) == b
twice b _ =
    by
        cases b
        case True -> refl
        case False -> refl`;
  const use = "theorem reuse : (b : Bool) -> turn (turn b) == b\nreuse b = by auto";
  const laws = "module Laws exposing (..)\nimport Switch exposing (turn)\n\nanchor = ()\n\n" + lemma;
  const imported = "import Switch exposing (turn)\n";
  const app = project(t, {
    "src/Switch.elm": "module Switch exposing (turn)\n\nturn b =\n    if b then False else True\n",
    "src/Laws.felm": laws,
    [file]: source(imported + "import Laws as L\n\n" + use),
  });
  const { checked } = app.certificate(file);
  assert.ok(checked.at(-1).dependencies.includes("author/project:Laws:value:twice"));
  app.write("src/Laws.felm", laws.replace("(..)", "(anchor)"));
  assert.match(app.verify(file)[0].message, /theorem reuse proof error: auto could not prove/);
  app.write(file, source(imported + "\n" + use + "\n\n" + lemma));
  assert.match(app.verify(file)[0].message, /theorem reuse proof error: auto could not prove/);
});

test("auto stays an ordinary Elm identifier outside tactics", async t => {
  const app = project(t, {
    "src/Ordinary.elm": "module Ordinary exposing (auto)\n\nauto x =\n    x\n",
    [file]: source("import Ordinary exposing (auto)\n\ntheorem id : (b : Bool) -> auto b == b\nid b = by auto"),
    "src/Main.elm": project.worker("[ auto True ]", "import Ordinary exposing (auto)"),
  });
  app.certificate(file);
  assert.deepEqual(await app.output(), [true]);
});

for (const [description, body, reason] of [
  ["a false claim", "theorem lie : True == False\nlie = by auto"],
  ["a missing premise", "theorem missing : (p : Prop) -> (q : Prop) -> (p -> q) -> q\nmissing p q f = by auto"],
  ["a cycle", "theorem cycle : (p : Prop) -> (q : Prop) -> (p -> q) -> (q -> p) -> q\ncycle p q f g = by auto"],
  ["opposed equalities", "theorem cycle : (x : Nat) -> (y : Nat) -> x == y -> y == x -> x == Succ y\ncycle x y f g = by auto"],
  ["capture under a binder", "theorem all : (f : Nat -> Nat) -> (x : Nat) -> f x == x -> Eq (Nat -> Nat) (\\z -> f z) (\\z -> z)\nall f x atX = by auto"],
  ["the wrong index", "type Only : Nat -> Prop\n    = One : Only (Succ Zero)\n\ntheorem wrong : Only Zero\nwrong = by auto"],
  ["a duplicated linear value", "dup : (1 x : Bool) -> Bool\ndup x = andBool x x\n\ntheorem test : dup True == True\ntest = by auto", /linear/i],
  ["a trailing step", "theorem closed : True == True\nclosed =\n    by\n        auto\n        ?later", /unreachable/],
]) {
  test("reject " + description + " in an automated proof", t => {
    const app = project(t, { [file]: source(body) });
    const [problem] = app.verify(file);
    assert.match(problem.message, reason || /auto could not prove/);
    assert.doesNotMatch(problem.message, /exhausted/);
  });
}

test("constructor indices can come from the result of a local function", t => {
  const claim = source(`type Ticket : Bool -> Nat -> Prop
    = Unused : Ticket False Zero


type Ready : Bool -> Prop
    = WithTicket : (flag : Bool) -> (0 n : Nat) -> Ticket flag n -> Ready flag


theorem ready :
    (n : Nat) -> ((flag : Bool) -> flag == True -> Ticket flag n) -> Ready True
ready n obtain =
    by auto`);
  const app = project(t, { [file]: claim });
  app.certificate(file);
  app.write(file, claim.replace("flag == True", "flag == False"));
  assert.match(app.verify(file)[0].message, /auto could not prove/);

  // A binder belonging to the local function cannot escape into the goal.
  app.write(file, claim.replace("(flag : Bool) -> flag == True -> Ticket flag n",
    "(k : Nat) -> Ticket False k"));
  assert.match(app.verify(file)[0].message, /auto could not prove/);
});

test("an Elm function alias keeps its argument type in applications and proofs", t => {
  const claim = source(`import Callback exposing (Apply, run)


theorem runAlias :
    (f : Apply Bool)
    -> (x : Bool)
    -> f x == run f x
runAlias f x =
    by auto


theorem lambdaAlias :
    (x : Bool)
    -> run (\\y -> y) x == x
lambdaAlias x =
    by auto`);
  const app = project(t, {
    "src/Callback.elm": `module Callback exposing (Apply, run)


type alias Apply a =
    a -> a


run : Apply a -> a -> a
run f x =
    f x`,
    [file]: claim,
  });
  const { proof } = app.certificate(file);
  assert.deepEqual(proof.modules.at(-1).theorems.map(t => t.name), ["runAlias", "lambdaAlias"]);
  app.write(file, claim.replace("f x == run f x", "f [] == run f x"));
  assert.match(app.verify(file)[0].message, /runAlias/);
});

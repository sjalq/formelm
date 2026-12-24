"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const test = require("node:test");
const { audit } = require("../../scripts/formelm-replay");
const project = require("./Project");

const local = `module Local exposing (..)


theorem plusTwice : (n : Nat) -> (n + Zero) + Zero == n
plusTwice n =
    by
        let
            once =
                addNatZeroRight n

            twice : (m : Nat) -> (m + Zero) + Zero == m
            twice m =
                by
                    let
                        drop =
                            addNatZeroRight m
                    in
                    rewrite drop
                    exact drop

            finish : (n + Zero) + Zero == n
            finish =
                twice n
        in
        exact finish`;

const selective = `module Only exposing (..)


helper : Bool -> Bool
helper x =
    not x


outer : Bool -> Bool
outer x =
    helper x


theorem unfoldOne : (b : Bool) -> outer b == helper b
unfoldOne b =
    by
        simp [outer]
        ?here`;

function check(t, name, source, ...options) {
  const file = "src/" + name + ".felm";
  const app = project(t, { [file]: source });
  const errors = app.verify(file, "--certificate=proof.json", ...options);
  const proof = path.join(app.dir, "proof.json");
  assert.equal(fs.existsSync(proof), errors.length === 0);
  return { errors, proof };
}

test("local facts keep their own contexts, annotations, and bodies in the certificate", t => {
  const { errors, proof } = check(t, "Local", local);
  assert.deepEqual(errors, []);
  const cert = JSON.parse(fs.readFileSync(proof, "utf8"));
  assert.deepEqual(cert.modules[0].theorems.map(thm => thm.name), ["plusTwice"]);
  assert.ok(audit(cert).at(-1).dependencies.includes("addNatZeroRight"));
  const body = cert.declarations.at(-1)[3];
  assert.equal(body[0], "lam");
  assert.equal(body[3][0], "let");
  body[3][2] = "Triv";
  assert.throws(() => audit(cert), /mismatch|wrong|expected/i);
});

test("a hole in a nested local proof keeps its original row and facts", t => {
  const source = local.replace("exact drop", "?here");
  const { errors } = check(t, "Local", source);
  assert.equal(errors[0].line, source.split("\n").findIndex(row => row.includes("?here")) + 1);
  assert.match(errors[0].message, /Local proof 'twice'/);
  assert.match(errors[0].message, /drop : .*addNat m/);
});

test("simp leaves unrelated definitions visible even inside a neutral application", t => {
  const { errors } = check(t, "Only", selective);
  assert.match(errors[0].message, /Only.helper b.*==.*Only.helper b/);
  assert.doesNotMatch(errors[0].message, /outer|\.rec\(/);
});

test("a transparent predicate supplies the function type of an erased local proof", t => {
  const body = [
    "module Pred exposing (..)", "",
    "every : (x : Bool) -> Prop",
    "every x =",
    "    (y : Bool) -> y == x", "",
    "theorem use : (x : Bool) -> (0 h : every x) -> (y : Bool) -> y == x",
    "use x same y =",
    "    by",
    "        rewrite same y",
    "        refl",
  ].join("\n");
  const { errors, proof } = check(t, "Pred", body);
  assert.deepEqual(errors, []);
  const cert = JSON.parse(fs.readFileSync(proof, "utf8"));
  assert.equal(cert.modules.at(-1).theorems[0].type[3][1], 0);
  assert.equal(audit(cert).at(-1).kind, "theorem");
  const ordinary = body.replace("(y : Bool) -> y == x", "x == x");
  assert.match(check(t, "Pred", ordinary).errors[0].message, /Application of non-function/);
});

test("a lambda checks against the quantity and domain of a computed premise", t => {
  const body = [
    "module Probe exposing (..)", "",
    "identityAt : (p : Prop) -> Prop",
    "identityAt p =",
    "    (0 x : p) -> p", "",
    "theorem use : (p : Prop) -> (0 f : identityAt p -> p) -> p",
    "use p f =",
    "    by",
    "        exact (f (\\x -> x))",
  ].join("\n");
  const { errors, proof } = check(t, "Probe", body);
  assert.deepEqual(errors, []);
  const cert = JSON.parse(fs.readFileSync(proof, "utf8"));
  assert.equal(audit(cert).at(-1).kind, "theorem");
  const wrong = body.replace("\\x -> x", "\\x -> True");
  assert.match(check(t, "Probe", wrong).errors[0].message, /type mismatch/);
  const ordinary = body.replace("(0 x : p) -> p", "p");
  assert.match(check(t, "Probe", ordinary).errors[0].message, /Unexpected argument 'x'/);
});

test("a computed proof domain supplies a list type only after ordinary arguments fail", t => {
  const body = [
    "module Probe exposing (..)", "",
    "every : (x : Bool) -> Prop",
    "every x =",
    "    (ys : List Bool) -> x == x", "",
    "theorem use : (x : Bool) -> (0 h : every x) -> x == x",
    "use x same =",
    "    by",
    "        exact (same [])",
  ].join("\n");
  const { errors, proof } = check(t, "Probe", body);
  assert.deepEqual(errors, []);
  const cert = JSON.parse(fs.readFileSync(proof, "utf8"));
  assert.equal(audit(cert).at(-1).kind, "theorem");
  const written = check(t, "Probe", body.replace("same []", "same (Nil Bool)"));
  assert.deepEqual(written.errors, []);
  assert.deepEqual(fs.readFileSync(proof), fs.readFileSync(written.proof));
  const wrong = body.replace("same []", "same (Nil Nat)");
  assert.match(check(t, "Probe", wrong).errors[0].message, /type mismatch.*Nat.*Bool/);
  const neither = body.replace("(ys : List Bool) -> ", "");
  assert.match(check(t, "Probe", neither).errors[0].message, /Cannot infer element type of empty list/);
});

test("a record field supplies the element type for an empty list argument", t => {
  const body = [
    "module Service exposing (..)", "",
    "type alias Services =",
    "    { evaluate : List Bool -> Bool -> Bool }", "",
    "theorem checked : (svc : Services) -> svc.evaluate [] True == svc.evaluate (Nil Bool) True",
    "checked svc =",
    "    by refl",
  ].join("\n");
  const { errors, proof } = check(t, "Service", body);
  assert.deepEqual(errors, []);
  const cert = JSON.parse(fs.readFileSync(proof, "utf8"));
  assert.equal(audit(cert).at(-1).kind, "theorem");
  const written = check(t, "Service", body.replace("evaluate []", "evaluate (Nil Bool)"));
  assert.deepEqual(written.errors, []);
  assert.deepEqual(fs.readFileSync(proof), fs.readFileSync(written.proof));
  const wrong = body.replace("evaluate []", "evaluate (Nil Nat)");
  assert.match(check(t, "Service", wrong).errors[0].message, /type mismatch.*Nat.*Bool/);
});

test("reduction budgets fail explicitly and cannot override the kernel", t => {
  const proof = selective.replace("?here", "refl");
  const small = check(t, "Only", proof, "--proof-fuel=1");
  assert.match(small.errors[0].message, /exhausted.*1.*--proof-fuel/);
  assert.equal(small.errors[0].line, proof.split("\n").findIndex(row => row.includes("simp [")) + 1);
  const ample = check(t, "Only", proof, "--proof-fuel=40000");
  assert.deepEqual(ample.errors, []);
  assert.equal(audit(JSON.parse(fs.readFileSync(ample.proof, "utf8"))).at(-1).kind, "theorem");
  const wrong = proof.replace("== helper b", "== b");
  assert.match(check(t, "Only", wrong, "--proof-fuel=40000").errors[0].message, /refl/);
});

test("proof fuel must be a positive, exactly represented decimal number", t => {
  const app = project(t, { "src/Local.felm": local });
  for (const value of ["0", "-1", "15.1", "9007199254740992"]) {
    const result = app.run("verify", "src/Local.felm", "--proof-fuel=" + value);
    assert.notEqual(result.status, 0);
    assert.match(result.stdout + result.stderr, /positive.integer/);
  }
});

for (const [name, source, reason] of [
  ["a false unused fact", local.replace("once =", "once : True == False\n            once =")
    .replace("addNatZeroRight n", "Refl Bool True"), /Local proof 'once'/],
  ["an untyped local tactic block", local.replace("addNatZeroRight n", "by refl"), /signature/],
  ["a shadowed name", local.replace("once =", "n ="), /already a local name/],
  ["a missing in", local.replace("\n        in\n", "\n"), /aligned|align/i],
  ["a non-proposition", local.replace("addNatZeroRight n", "True"), /proposition|Prop/],
  ["a computed local value with guidance", local.replace("addNatZeroRight n", "Succ n"),
    /Local proof 'once'.*Prop.*'let' binds proofs only.*Inline.*top-level helper/],
  ["a hole after a closing tactic", local + "\n        ?forgotten", /unreachable/],
  ["a trailing case", local + "\n        case Nil -> refl", /outside the proof/],
  ["an unknown rewrite lemma", local.replace("exact finish", "simp [missing]"), /missing/],
  ["a hole in a simp list", local.replace("exact finish", "simp [?rule]"), /Hole/],
  ["an irrelevant rewrite", local.replace("exact finish", "rewrite (addNatZeroRight (Succ n))\n        exact finish"), /does not occur/],
]) {
  test("reject " + name, t => {
    const { errors } = check(t, "Local", source);
    assert.ok(errors.length);
    assert.match(errors[0].message, reason);
  });
}

const layout = `module Layout exposing (..)

theorem lift : (x : Nat) -> (y : Nat) -> x == y -> Succ x == Succ y
lift x y same =
    by
        cong
            Succ
        exact
            same


theorem plusOne : (n : Nat) -> Succ (n + Zero) == Succ n
plusOne n =
    by
        exact
            lift
                (n + Zero)
                n
                (addNatZeroRight n)


theorem plusTwo : (n : Nat) -> Succ ((n + Zero) + Zero) == Succ n
plusTwo n =
    by
        rewrite
            addNatZeroRight (n + Zero)
        apply
            plusOne n`;

test("indented tactic arguments elaborate to the same proof as inline arguments", t => {
  const inline = layout.replace("lift\n                (n + Zero)\n                n\n                (addNatZeroRight n)",
    "lift (n + Zero) n (addNatZeroRight n)").replace(/(cong|exact|apply|rewrite)\n +/g, "$1 ");
  const checkProof = source => {
    const { errors, proof } = check(t, "Layout", source);
    assert.deepEqual(errors, []);
    const cert = JSON.parse(fs.readFileSync(proof, "utf8"));
    audit(cert);
    return cert.declarations;
  };
  assert.deepEqual(checkProof(layout), checkProof(inline));
});

test("a tactic awaiting an expression rejects a dedented argument", t => {
  const wrong = layout.replace("            same", "        same");
  const { errors } = check(t, "Layout", wrong);
  assert.match(errors[0].message, /Indent.*exact/);
  assert.equal(errors[0].line, wrong.split("\n").indexOf("        exact") + 1);
});

test("an indented argument leaves a following hole visible", t => {
  const source = layout.replace("            same", "            same\n        ?after");
  const { errors } = check(t, "Layout", source);
  assert.match(errors[0].message, /unreachable/);
  assert.equal(errors[0].line, source.split("\n").indexOf("        ?after") + 1);
});

test("a closing simp rewrites with local equations, induction hypotheses and earlier facts", t => {
  const source = `module Local exposing (..)

theorem lifted : (x : Nat) -> (y : Nat) -> x == y -> Succ x == Succ y
lifted x y h =
    by simp


theorem liftedBackwards : (x : Nat) -> (y : Nat) -> y == x -> Succ x == Succ y
liftedBackwards x y h =
    by simp


theorem shrinking : (f : Nat -> Nat) -> (x : Nat) -> f x == x -> f (f x) == x
shrinking f x same =
    by simp


theorem viaEarlier : (n : Nat) -> (n + Zero) + Zero == n
viaEarlier n =
    by simp


theorem smallerChild : (xs : List a) -> xs ++ [] == xs
smallerChild xs =
    by
        induction xs
        case Nil -> refl
        case Cons x rest ih -> simp`;
  const { checked } = project(t, { "src/Local.felm": source }).certificate("src/Local.felm");
  const steps = checked.filter(d => d.name.includes(":Local:value:"));
  assert.ok(steps.find(d => d.name.endsWith(":viaEarlier")).dependencies.includes("addNatZeroRight"));
  assert.equal(steps.filter(d => d.kind === "theorem").length, 5);
});

const flipRule = `theorem twice : (b : Bool) -> turn (turn b) == b
twice b =
    by
        cases b
        case True -> refl
        case False -> refl`;

test("simp respects qualified imports, private lemmas and declaration order", t => {
  const use = "theorem reuse : (b : Bool) -> Just (turn (turn b)) == Just b\nreuse b = by simp";
  const laws = "module Laws exposing (..)\nimport Switch exposing (turn)\n\nanchor = ()\n\n" + flipRule;
  const file = "src/Client.felm";
  const app = project(t, {
    "src/Switch.elm": "module Switch exposing (turn)\n\nturn b =\n    if b then False else True\n",
    "src/Laws.felm": laws,
    [file]: "module Client exposing (..)\nimport Switch exposing (turn)\nimport Laws as L\n\n" + use,
  });
  const { checked } = app.certificate(file);
  assert.ok(checked.at(-1).dependencies.includes("author/project:Laws:value:twice"));
  app.write("src/Laws.felm", laws.replace("(..)", "(anchor)"));
  assert.match(app.verify(file)[0].message, /theorem reuse proof error/);
  app.write(file, "module Client exposing (..)\nimport Switch exposing (turn)\n\n" + use + "\n\n" + flipRule);
  assert.match(app.verify(file)[0].message, /theorem reuse proof error/);
});

test("a simp with a following tactic keeps the original local goal", t => {
  const source = "module Local exposing (..)\n\ntheorem use : (x : Nat) -> (y : Nat) -> x == y -> Succ x == Succ y\n" +
    "use x y same =\n    by\n        simp\n        ?after";
  const { errors } = check(t, "Local", source);
  assert.match(errors[0].message, /Hole \?after/);
  assert.match(errors[0].message, /Succ x.*==.*Succ y/);
});

test("opposed explicit simp rules report a cycle", t => {
  const source = "module Local exposing (..)\n\ntheorem cycle : (x : Nat) -> (y : Nat) -> x == y -> y == x -> x == y\n" +
    "cycle x y forward backward = by simp [forward, backward]";
  assert.match(check(t, "Local", source).errors[0].message, /rewrite in a cycle/);
});

test("the simplifier never captures an unrelated variable under a lambda", t => {
  const source = `module Local exposing (..)


theorem pointwise :
    (f : Nat -> Nat)
    -> (x : Nat)
    -> f x == x
    -> Eq (Nat -> Nat) (\\z -> f z) (\\z -> z)
pointwise f x atOnePoint =
    by simp`;
  assert.match(check(t, "Local", source).errors[0].message, /theorem pointwise proof error: refl/);
});

const induction = `module Induction exposing (..)


theorem appendRight : (xs : List a) -> xs ++ [] == xs
appendRight xs =
    by induction xs


theorem nested : (n : Nat) -> (x : Nat) -> x == x
nested n =
    by induction n`;

test("induction synthesizes ordinary recursors and replay checks their branches", t => {
  const file = "src/Induction.felm";
  const app = project(t, { [file]: induction });
  const { proof } = app.certificate(file);
  const law = proof.declarations.find(d => d[1] === "author/project:Induction:value:appendRight");
  const rec = law[3][3][3];
  assert.equal(rec[0], "rec");
  assert.equal(rec[1], "List");
  rec[5][1] = rec[5][0];
  assert.throws(() => audit(proof), /mismatch|expected|wrong/i);
});

test("failed induction displays the first unsolved goal and an editable case split", t => {
  const wrong = induction.replace("xs ++ [] == xs", "xs == []");
  const err = check(t, "Induction", wrong).errors[0];
  assert.equal(err.line, wrong.split("\n").indexOf("    by induction xs") + 1);
  assert.match(err.message, /could not finish the Cons case/);
  assert.match(err.message, /ih : .*t ==/);
  assert.match(err.message, /\|- .*Cons/);
  const skeleton = err.message.split("You can fill in these cases:\n\n")[1].split(" (line ")[0];
  assert.match(skeleton, /case Nil -> \?step\n +case Cons h t ih -> \?step/);
  const edited = skeleton.replace("?step", "refl").replace("?step", "simp");
  const fixed = induction.replace("    by induction xs", edited);
  assert.deepEqual(check(t, "Induction", fixed).errors, []);
});

test("a partial list of cases still requires each possible arm", t => {
  const partial = induction.replace("    by induction xs", "    by\n        induction xs\n        case Nil -> refl");
  assert.match(check(t, "Induction", partial).errors[0].message, /missing 'case Cons/);
});

test("an induction cannot manufacture a missing premise", t => {
  const wrong = induction.replace("(x : Nat) -> x == x", "(p : Prop) -> p");
  assert.match(check(t, "Induction", wrong).errors[0].message, /could not finish the Zero case/);
});

const unpacking = String.raw`module Unpack exposing (..)

theorem paired : (x : Bool) -> (label : String) -> (x == x) /\ (label == label)
paired x label =
    by
        split
        case Left -> refl
        case Right -> refl


theorem direct : (x : Bool) -> (x == x)
direct x =
    by
        destruct paired x " as " as first _
        exact first


theorem nested : (s : String) -> s == s
nested s =
    by
        destruct
            paired False s
            as _ second
        exact second`;

test("destruct uses a computed proof directly and keeps the dependency in replay", t => {
  const { errors, proof } = check(t, "Unpack", unpacking);
  assert.deepEqual(errors, []);
  const cert = JSON.parse(fs.readFileSync(proof, "utf8"));
  const checked = audit(cert);
  for (const name of ["direct", "nested"]) {
    const target = checked.find(d => d.name.endsWith(":" + name));
    assert.ok(target.dependencies.includes("author/project:Unpack:value:paired"));
  }
});

test("destruct reports ill-typed arguments and rejects an invalid field", t => {
  const bad = unpacking.replace("paired False s", "paired s False");
  assert.match(check(t, "Unpack", bad).errors[0].message, /nested kernel rejected: .*type mismatch/);
  const wrong = unpacking.replace("as _ second", "as second _");
  assert.match(check(t, "Unpack", wrong).errors[0].message, /nested kernel rejected: .*type mismatch/);
});

const inspect = `module Inspect exposing (..)


type Seen : Maybe ( Bool, Bool ) -> Prop
    = Absent : (0 x : Maybe ( Bool, Bool )) -> (0 missing : x == Nothing) -> Seen x
    | Present :
        (0 x : Maybe ( Bool, Bool )) -> (a : Bool) -> (b : Bool)
        -> (0 hit : x == Just ( a, b )) -> Seen x


theorem observe :
    (find : String -> Maybe ( Bool, Bool ))
    -> Seen (find "saved as pair")
observe find =
    by
        cases find "saved as pair" as found
        case Nothing ->
            exact (Absent (find "saved as pair") found)
        case Just pair ->
            destruct pair as a b
            exact (Present (find "saved as pair") a b found)
`;

test("cases on a call can name its equation through a dependent pair split", t => {
  const { errors, proof } = check(t, "Inspect", inspect);
  assert.deepEqual(errors, []);
  const cert = JSON.parse(fs.readFileSync(proof, "utf8"));
  assert.equal(audit(cert).length, cert.declarations.length);
  assert.ok(check(t, "Inspect", inspect.replace("a b found)", "b a found)")).errors.length);
});

test("a case equation needs exactly one name and cannot escape a branch", t => {
  for (const invalid of ["as", "as first second"]) {
    const { errors } = check(t, "Inspect", inspect.replace("as found", invalid));
    assert.match(errors[0].message, /name/i);
  }
  const { errors } = check(t, "Inspect", inspect +
    "\n\ntheorem escaped : True == False\nescaped = by exact found\n");
  assert.match(errors.at(-1).message, /found/);
});

"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const fs = require("node:fs");
const path = require("node:path");
const project = require("./Project");
const { worker } = project;

const { audit } = require("../../scripts/formelm-replay");

const guide = fs.readFileSync(path.resolve(__dirname, "../../../docs/formelm-syntax-todo.md"), "utf8");
const section = guide.split("## Joint induction\n")[1].split("\n## ")[0];
const [tree, inferred, proofs] = [...section.matchAll(/\x60{3}elm\n([\s\S]*?)\x60{3}/g)].map(match => match[1]);
const file = "src/Trees/Proofs.felm";
const source = "module Trees exposing (..)\n\n" + tree;
const companion = "module Trees.Proofs exposing (..)\n\nimport Trees exposing (..)\n\n" + proofs;
const automatic = companion.replace(proofs, inferred);
const joint = cert => cert.declarations.filter(d => d[0] === "theorem" && d.length === 5);

test("joint induction specializes the list hypothesis to the tree's element type", async t => {
  const app = project(t, {
    "src/Trees.elm": source, [file]: companion,
    "src/Main.elm": worker("[ copy (Node [ Node [], Leaf True ]) == Node [ Node [], Leaf True ] ]",
      "import Trees exposing (..)"),
  });
  const { proof, checked } = app.certificate(file);
  const [whole, list] = joint(proof);
  assert.deepEqual(whole[4], [[whole[1], [1]], [list[1], [1]]]);
  assert.ok(checked.find(d => d.name === whole[1]).dependencies.includes(list[1]));
  assert.ok(checked.find(d => d.name === list[1]).dependencies.includes(whole[1]));
  assert.deepEqual(await app.output(), [true]);
  app.write("src/Trees.elm", source.replace("List.map copy children", "[]"));
  assert.match(JSON.stringify(app.verify(file)), /copyTree/);
});

test("two one-line inductions cover a tree and its nested list in both directions", t => {
  const app = project(t, { "src/Trees.elm": source, [file]: automatic });
  const { proof, checked } = app.certificate(file);
  const [whole, list] = joint(proof);
  assert.ok(checked.find(d => d.name === whole[1]).dependencies.includes(list[1]));
  assert.ok(checked.find(d => d.name === list[1]).dependencies.includes(whole[1]));
  list[3] = list[1];
  assert.throws(() => audit(proof), /cycle without descent/);
  app.write("src/Trees.elm", source.replace("List.map copy children", "[]"));
  const [failure] = app.verify(file);
  assert.match(failure.message, /could not finish the Node case/);
  assert.doesNotMatch(failure.message, /\(0 copy(Tree|Children) :/);
});

test("an explicit exceptional arm can accompany an inferred neighbouring proof", t => {
  const listStart = "theorem copyChildren";
  const mixed = companion.slice(0, companion.indexOf(listStart)) + automatic.slice(automatic.indexOf(listStart));
  const app = project(t, { "src/Trees.elm": source, [file]: mixed });
  const { proof } = app.certificate(file);
  assert.equal(joint(proof).length, 2);
});

test("a joint induction hole shows both the element and tail goals", t => {
  const app = project(t, {
    "src/Trees.elm": source, [file]: companion.replace("simp [ first, others ]", "?children"),
  });
  const [problem] = app.verify(file);
  assert.match(problem.message, /Hole \?children/);
  assert.match(problem.message, /first : .*copy .*tree.* == tree/);
  assert.match(problem.message, /others : .*map .*copy.*rest.* == rest/);
});

const alternate = `module Alternate exposing (..)


type A = One | Next B


type B = Again A


left : A -> Bool
left a =
    case a of
        One ->
            True

        Next b ->
            right b


right : B -> Bool
right b =
    case b of
        Again a ->
            left a


theorem allLeft : (a : A) -> left a == True
allLeft a =
    by
        induction a
        case One -> refl
        case Next b ih -> exact ih


theorem allRight : (b : B) -> right b == True
allRight b =
    by
        induction b
        case Again a ih -> exact ih
`;
const other = "src/Alternate.felm";

function inferCases(text) {
  const result = text.replace(/    by\n        induction (\w+)\n[\s\S]*?(?=\n\ntheorem |$)/g, "    by induction $1\n");
  assert.notEqual(text, result);
  return result;
}

test("inferred mutual proofs never use either provisional claim as a local fact", t => {
  const claims = inferCases(alternate);
  const app = project(t, { [other]: claims });
  const { proof } = app.certificate(other);
  assert.equal(joint(proof).length, 2);
  app.write(other, claims.replace("One ->\n            True", "One ->\n            False"));
  const [failure] = app.verify(other);
  assert.match(failure.message, /could not finish the One case/);
  assert.doesNotMatch(failure.message, /\(0 all(Left|Right) :/);
});

test("the kernel rejects a self-reference on a rebuilt parent even inside a genuine induction", t => {
  const app = project(t, { [other]: alternate.replace("case Next b ih -> exact ih",
    "case Next b ih -> exact (allLeft (Next b))") });
  const diagnostics = JSON.stringify(app.verify(other, "--certificate=bad.json"));
  assert.match(diagnostics, /No argument gets smaller/);
  assert.ok(!fs.existsSync(path.join(app.dir, "bad.json")));
});

test("the checker rejects both proofs if one branch cannot prove its claim", t => {
  const app = project(t, { [other]: alternate.replace("One ->\n            True", "One ->\n            False") });
  const result = app.run("verify", other, "--report=json", "--certificate=partial.json");
  assert.equal(result.status, 1);
  assert.match(result.stdout, /allLeft/);
  assert.ok(!fs.existsSync(path.join(app.dir, "partial.json")));
});

test("replay never installs a cyclic proof on the strength of its claim or guards", t => {
  const { proof } = project(t, { [other]: alternate }).certificate(other);
  function rejects(edit, reason) {
    const copy = structuredClone(proof);
    edit(joint(copy), copy);
    assert.throws(() => audit(copy), reason);
  }
  rejects(([a]) => { a[3] = a[1]; }, /cycle without descent/);
  rejects(([a]) => { a[3][3] = ["app", a[1], 0]; }, /cycle without descent/);
  rejects(([a]) => { a[3] = "True"; }, /type mismatch/i);
  rejects(defs => { for (const d of defs) d[4][0][1] = []; }, /Incorrect structural arguments/);
  rejects(([a]) => { a[4].reverse(); }, /recursive (member|group)/);
  rejects(([a]) => { a[4].push(["extra", []]); }, /boundary/);
  rejects((_, cert) => { cert.format = "formelm-core-v10"; }, /Invalid recursive group/);
  rejects(([a], cert) => {
    a[2] = "Bool";
    cert.modules[0].theorems[0].type = a[2];
  }, /Theorem must state a proposition/);
});

test("a v10 archive still checks mutual computations", t => {
  const { proof } = project(t, { [other]: alternate.split("theorem allLeft")[0] }).certificate(other);
  proof.format = "formelm-core-v10";
  audit(proof);
});

const application = `module Applied exposing (..)

import FormElm.Kernel.Term exposing (..)
import BindingProofs exposing (..)


theorem canShiftZero : CanWeaken (Var 0)
canShiftZero =
    Index 0 (Refl Bool True) (Refl Bool True)


theorem canShiftLast : CanWeaken (Var 9007199254740990)
canShiftLast =
    Index 9007199254740990 (Refl Bool True) (Refl Bool True)


theorem fits :
    CanWeaken (Rec (RecApp "N" LProp [ Var 0 ] (Var 0) [ Var 0 ] [] (Var 9007199254740990)))
fits =
    Recurse "N" LProp [ Var 0 ] (Var 0) [ Var 0 ] [] (Var 9007199254740990)
        (Prepend (Var 0) [] canShiftZero EmptyList)
        canShiftZero
        (Prepend (Var 0) [] canShiftZero EmptyList)
        EmptyList
        canShiftLast


theorem nested :
    (d : Int)
    -> (x : Term)
    -> substitute d [ x ] (shiftAbove d 1 (Rec (RecApp "N" LProp [ Var 0 ] (Var 0) [ Var 0 ] [] (Var 9007199254740990))))
        == Rec (RecApp "N" LProp [ Var 0 ] (Var 0) [ Var 0 ] [] (Var 9007199254740990))
nested d x =
    cancel (Rec (RecApp "N" LProp [ Var 0 ] (Var 0) [ Var 0 ] [] (Var 9007199254740990))) fits d x
`;

test("the actual binding theorem covers every constructor, and its range premise is inhabited", t => {
  const files = { "src/Applied.felm": application };
  const { sources, suites } = require("../../proofs/obligations.json");
  for (const name of [...suites["BindingProofs.felm"].sources, "BindingProofs"]) {
    const file = sources[name]?.file || "proofs/" + name + ".felm";
    files[file.replace(/^proofs\//, "src/")] = fs.readFileSync(path.resolve(__dirname, "../..", file), "utf8");
  }
  const app = project(t, files);
  const { proof, checked } = app.certificate("src/Applied.felm");
  const terms = proof.declarations.find(d => d[1].endsWith(":FormElm.Kernel.Term:type:Term"));
  const room = proof.declarations.find(d => d[1].endsWith(":BindingProofs:type:CanWeaken"));
  const covered = room[5].map(ctor => {
    let head = ctor[2][0];
    while (head[0] === "app") head = head[1];
    return head;
  });
  assert.deepEqual(covered.sort(), terms[5].map(ctor => ctor[0]).sort());
  assert.ok(checked.at(-1).dependencies.includes("author/project:BindingProofs:value:cancel"));
  assert.deepEqual(joint(proof).map(d => d[4][0][1]), [[1], [1]]);
  for (const invalid of ["9007199254740991", "(-1)"]) {
    app.write("src/Applied.felm", application.replaceAll("9007199254740990", invalid));
    assert.match(JSON.stringify(app.verify("src/Applied.felm")), /canShiftLast kernel rejected/);
  }
});

const recordSource = `module Grove exposing (..)

type Tree a
    = Leaf a
    | Node (Branch a)


type alias Branch a =
    { right : List (Tree a)
    , tag : Bool
    , left : Tree a
    }


copy : Tree a -> Tree a
copy tree =
    case tree of
        Leaf a ->
            Leaf a

        Node branch ->
            Node (Branch (List.map copy branch.right) branch.tag (copy branch.left))
`;

const recordProofs = `module Laws exposing (..)

import Grove exposing (..)


theorem copyTree : (tree : Tree a) -> copy tree == tree
copyTree tree =
    by
        induction tree
        case Leaf x -> refl
        case Node branch ih -> exact ih


theorem copyBranch : (branch : Branch a) -> copy (Node branch) == Node branch
copyBranch branch =
    by
        induction branch
        case Branch right tag left copiesRight copiesLeft ->
            simp [ copiesRight, copiesLeft ]


theorem copyTrees : (trees : List (Tree a)) -> List.map copy trees == trees
copyTrees trees =
    by
        induction trees
        case Nil -> refl
        case Cons tree rest first others ->
            simp [ first, others ]
`;

test("record fields and hypotheses follow Elm declaration order in a joint induction", t => {
  const app = project(t, { "src/Grove.elm": recordSource, "src/Laws.felm": recordProofs });
  const { proof } = app.certificate("src/Laws.felm");
  assert.equal(joint(proof).length, 3);
  const hole = recordProofs.replace("simp [ copiesRight, copiesLeft ]", "?branches");
  app.write("src/Laws.felm", hole);
  const [error] = app.verify("src/Laws.felm");
  assert.match(error.message, /copiesRight : .*map .*copy.*right.* == right/);
  assert.match(error.message, /copiesLeft : .*copy .*left.* == left/);
});

test("one induction per family includes children reached through a record", t => {
  const app = project(t, { "src/Grove.elm": recordSource, "src/Laws.felm": inferCases(recordProofs) });
  const { proof } = app.certificate("src/Laws.felm");
  assert.equal(joint(proof).length, 3);
  app.write("src/Grove.elm", recordSource.replace("List.map copy branch.right", "[]"));
  assert.match(app.verify("src/Laws.felm")[0].message, /could not finish the .* case/);
});

test("a different record alias cannot stand in for the induction subject", t => {
  const other = recordSource.replace("copy : Tree", "type alias Other a = { right : List (Tree a), tag : Bool, left : Tree a }\n\n\ncopy : Tree");
  const app = project(t, { "src/Grove.elm": other, "src/Laws.felm": recordProofs.replace("case Branch", "case Other") });
  const [error] = app.verify("src/Laws.felm");
  assert.match(error.message, /unknown constructor.*Other/);
});

test("a parameter can stay fixed when adjacent inductions already work independently", t => {
  const statements = `module Laws exposing (..)

import Trees exposing (..)


theorem fixedTree : (tree : Tree Bool) -> (flag : Bool) -> flag == flag
fixedTree tree flag =
    by
        induction tree
        case Leaf item -> refl
        case Node contents -> refl


theorem fixedList : (trees : List (Tree Bool)) -> (flag : Bool) -> flag == flag
fixedList trees flag =
    by
        induction trees
        case Nil -> refl
        case Cons item rest ih -> exact ih
`;
  const app = project(t, { "src/Trees.elm": source, "src/Laws.felm": statements });
  app.certificate("src/Laws.felm");
});

"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const fs = require("node:fs");
const path = require("node:path");
const project = require("./Project");

const { worker } = project;

const transform = `module Transform exposing (..)


transform : (a -> b) -> List a -> List b
transform f xs =
    xs
        |> List.map f
        |> List.reverse


collect : List (Maybe a) -> List a
collect xs =
    List.filterMap identity xs


finish : List a -> List a -> List a
finish front back =
    front ++ List.reverse back


read : Result e (List (Maybe a)) -> Result e (List a)
read input =
    Result.map collect input
`;

const claims = `module Transform.Proofs exposing (..)

import Transform exposing (..)


theorem names :
    (xs : List a)
    -> transform identity xs == (xs |> List.map identity |> List.reverse)
names xs =
    by refl


theorem join :
    (xs : List a)
    -> (ys : List a)
    -> finish xs ys == xs ++ List.reverse ys
join xs ys =
    by refl


theorem simple :
    collect [ Just True, Nothing, Just False ] == [ True, False ]
simple =
    by refl


theorem keepError :
    (error : e)
    -> (fallback : List a)
    -> Result.withDefault fallback (read (Err error)) == fallback
keepError error fallback =
    by refl
`;

test("the same proof checks both standalone and against the real project interfaces", async t => {
  const app = project(t, {
    "src/Transform.elm": transform,
    "src/Transform/Proofs.felm": claims,
    "src/Main.elm": worker(
      "finish (transform not [ True, False ]) (Result.withDefault [] (read (Ok [ Just False, Nothing, Just True ])))",
      "import Transform exposing (..)"
    ),
  });
  const file = "src/Transform/Proofs.felm";
  const { checked, proof } = app.certificate(file);
  const same = app.certificate(file, "--standalone", "src/Transform.elm");
  assert.deepEqual(same.checked, checked);
  assert.equal(proof.modules.at(-1).theorems.length, 4);
  const names = checked.find(d => d.name.endsWith(":value:names"));
  assert.ok(names.dependencies.includes("formelm/standard:FormElm.Sequence:value:map"));
  assert.ok(names.dependencies.includes("formelm/standard:FormElm.Sequence:value:reverse"));
  assert.deepEqual(await app.output(), [true, false, true, false]);
  app.write("src/Transform.elm", transform.replace("        |> List.reverse", ""));
  assert.match(JSON.stringify(app.verify(file)), /names/);
});

test("an executable equation retains the list primitives, lambdas and pipelines", async t => {
  const file = "src/Build.felm";
  const app = project(t, {
    [file]: `module Build exposing (..)

build : (f : a -> b) -> (xs : List a) -> List b
build f xs =
    xs
        |> List.filterMap (\\x -> Just (f x))
        |> List.reverse


theorem example :
    build not [ True, True, False ] == [ True, False, False ]
example =
    by refl
`,
    "src/Main.felm": worker("build not [ True, True, False ]", "import Build exposing (build)"),
  });
  const { proof } = app.certificate(file, "--erase=Build.elm");
  assert.deepEqual(proof.modules[0].logical, []);
  const runtime = fs.readFileSync(path.join(app.dir, "Build.elm"), "utf8");
  assert.match(runtime, /List\.filterMap/);
  assert.doesNotMatch(runtime, /formelm\/standard|theorem/);
  assert.deepEqual(await app.output("src/Main.felm"), [true, false, false]);
});

test("a differently named lambda rewrites and changing its captured value does not", t => {
  const file = "src/Rename.felm";
  const law = `module Rename exposing (..)


theorem rename :
    (f : Bool -> Bool)
    -> (\\(x : Bool) -> f x) == identity
    -> List.map (\\other -> f other) [ False ] == [ False ]
rename f h =
    by
        rewrite h
        refl
`;
  const app = project(t, { [file]: law });
  app.certificate(file);
  app.write(file, law.replace("f other", "f True"));
  assert.match(JSON.stringify(app.verify(file)), /does not occur/);
});

for (const [name, from, to, reason] of [
  ["reversal", "foldl (\\x acc -> x :: acc) [] xs", "xs", "reverseOnto"],
  ["filtering", "y :: filterMap choose rest", "filterMap choose rest", "keepEveryResult"],
  ["append", "x :: append rest ys", "append rest ys", "appendEmpty"],
  ["associativity", "x :: append rest ys", "x :: ys", "appendAssociative"],
  ["composition", "f x :: map f rest", "f x :: f x :: map f rest", "mapComposition"],
  ["map", "f x :: map f rest", "map f rest", "mapIdentity"],
]) {
  test("a changed " + name + " breaks a universal proof", t => {
    const source = fs.readFileSync(path.resolve(__dirname, "../../src/FormElm/Sequence.elm"), "utf8");
    const suite = fs.readFileSync(path.resolve(__dirname, "../../proofs/SequenceProofs.felm"), "utf8");
    assert.ok(source.includes(from));
    const app = project(t, {
      "src/FormElm/Sequence.elm": source.replace(from, to),
      "src/SequenceProofs.felm": suite,
    });
    const errors = app.verify("src/SequenceProofs.felm");
    const failure = errors.find(e => e.message.startsWith("theorem " + reason + " "));
    assert.ok(failure, JSON.stringify(errors));
    if (name === "append" || name === "map") {
      assert.match(failure.message, /could not finish the Cons case/);
      assert.match(failure.message, /ih : .*==/);
    }
  });
}

"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const fs = require("node:fs");
const path = require("node:path");
const project = require("./Project");
const { audit } = require("../../scripts/formelm-replay");

function worker(body, imports = "", type = "List Bool") {
  return `port module Main exposing (main)

${imports}

port output : ${type} -> Cmd msg

main : Program () () Never
main =
    Platform.worker
        { init = \\_ -> ( (), output (${body}) )
        , update = \\msg _ -> never msg
        , subscriptions = \\_ -> Sub.none
        }
`;
}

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

function verify(app, file, ...flags) {
  assert.deepEqual(app.verify(file, "--certificate=proof.json", ...flags), []);
  const proof = JSON.parse(fs.readFileSync(path.join(app.dir, "proof.json"), "utf8"));
  const checked = audit(proof);
  return { checked, proof };
}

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
  const { checked, proof } = verify(app, file);
  const same = verify(app, file, "--standalone", "src/Transform.elm");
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
  const { proof } = verify(app, file, "--erase=Build.elm");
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
  verify(app, file);
  app.write(file, law.replace("f other", "f True"));
  assert.match(JSON.stringify(app.verify(file)), /does not occur/);
});

for (const [name, from, to, reason] of [
  ["reversal", "foldl (\\x acc -> x :: acc) [] xs", "xs", "reverseOnto"],
  ["filtering", "y :: filterMap choose rest", "filterMap choose rest", "keepEveryResult"],
  ["append", "x :: append rest ys", "append rest ys", "appendEmpty"],
]) {
  test("a changed " + name + " breaks a universal proof", t => {
    const source = fs.readFileSync(path.resolve(__dirname, "../../src/FormElm/Sequence.elm"), "utf8");
    const suite = fs.readFileSync(path.resolve(__dirname, "../../proofs/SequenceProofs.felm"), "utf8");
    assert.ok(source.includes(from));
    const app = project(t, {
      "src/FormElm/Sequence.elm": source.replace(from, to),
      "src/SequenceProofs.felm": suite,
    });
    assert.match(JSON.stringify(app.verify("src/SequenceProofs.felm")), new RegExp(reason));
  });
}

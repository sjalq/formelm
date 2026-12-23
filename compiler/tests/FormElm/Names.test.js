"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const test = require("node:test");
const { audit } = require("../../scripts/formelm-replay");
const project = require("./Project");

function certificate(app, ...files) {
  const cert = path.join(app.dir, "proof.json");
  const result = app.run("verify", ...files, "--strict", "--certificate=" + cert);
  assert.equal(result.status, 0, result.stderr);
  return audit(JSON.parse(fs.readFileSync(cert, "utf8")));
}

const left = `module Left exposing (flag, Box(..), unwrap)
type Box a = Box a

unwrap : Box a -> a
unwrap (Box a) = a

flag = True
secret = False
`;
const right = left.replace("module Left", "module Right").replace("flag = True", "flag = False");
const modules = ["src/Left.elm", "src/Right.elm"];

test("Elm and proof imports use the same module, even when every name collides", t => {
  const app = project(t, {
    "src/Left.elm": left, "src/Right.elm": right,
    "src/Compare.elm": `module Compare exposing (flags)
import Left as L
import Right as R

flags = (L.unwrap (L.Box L.flag), R.unwrap (R.Box R.flag))
`,
    "src/Proof.felm": `module Proof exposing (..)
import Left as L
import Right as R
import Compare exposing (flags)

theorem compares : flags == (True, False) = by refl
theorem different : (L.flag, R.flag) == (True, False) = by refl
theorem unwrapBox : (x : L.Box Bool) -> L.Box (L.unwrap x) == x =
    by
        intro x
        cases x
        case L.Box b -> refl
`,
  });
  const checked = certificate(app, ...modules, "src/Compare.elm", "src/Proof.felm");
  const flags = checked.find(d => d.name.endsWith(":Compare:value:flags"));
  for (const owner of ["Left", "Right"]) {
    // Constructor dependencies belong to the inductive declaration.
    assert.ok(flags.dependencies.includes("author/project:" + owner + ":type:Box"));
    for (const name of ["flag", "unwrap"]) {
      assert.ok(flags.dependencies.includes("author/project:" + owner + ":value:" + name));
    }
  }
  app.write("src/Right.elm", right.replace("flag = False", "flag = True"));
  assert.match(JSON.stringify(app.verify(...modules, "src/Compare.elm", "src/Proof.felm")), /compares/);
});

for (const [reason, imports, claim, message] of [
  ["missing imports", "", "flag == True", /flag/],
  ["a name omitted by exposing", "import Left exposing (unwrap)", "flag == True", /flag/],
  ["the wrong qualifier", "import Left as L", "Left.flag == True", /Left.flag/],
  ["a private value", "import Left as L", "L.secret == False", /L.secret/],
  ["an ambiguous reference", "import Left exposing (..)\nimport Right exposing (..)", "flag == True", /[Aa]mbiguous/],
  ["distinct nominal types", "import Left as L\nimport Right as R", "L.unwrap (R.Box True) == True", /mismatch|type|Type/],
]) {
  test("proof scope rejects " + reason, t => {
    const app = project(t, {
      "src/Left.elm": left, "src/Right.elm": right,
      "src/Proof.felm": "module Proof exposing (..)\n" + imports + "\n\ntheorem law : " + claim + " = by refl\n",
    });
    assert.match(JSON.stringify(app.verify(...modules, "src/Proof.felm")), message);
  });
}

test("only qualified proofs in the matching companion can name a private value", t => {
  const file = "src/Left/Proofs.felm";
  const app = project(t, { "src/Left.elm": left });
  const source = "module Left.Proofs exposing (..)\nimport Left as L\n\n";
  app.write(file, source + "theorem helper : L.secret == False = by refl\n");
  certificate(app, "src/Left.elm", file);
  for (const invalid of ["theorem helper : secret == False = by refl", "def leak : Bool = L.secret", "leak = L.secret"]) {
    app.write(file, source + invalid + "\n");
    assert.match(JSON.stringify(app.verify("src/Left.elm", file)), /secret/);
  }
});

test("proof-only exports follow Elm import syntax without exposing them as runtime values", t => {
  const app = project(t, {
    "src/Laws.felm": `module Laws exposing (yes)
theorem yes : True == True = by refl
theorem other : True == True = by refl
`,
    "src/Reuse.felm": `module Reuse exposing (yesAgain)
import Laws exposing (yes)
theorem yesAgain : True == True = yes
`,
  });
  const checked = certificate(app, "src/Laws.felm", "src/Reuse.felm");
  assert.ok(checked.at(-1).dependencies.includes("author/project:Laws:value:yes"));
  app.write("src/Reuse.felm", "module Reuse exposing (..)\nimport Laws\ntheorem no : True == True = Laws.other\n");
  assert.match(JSON.stringify(app.verify("src/Laws.felm", "src/Reuse.felm")), /other/);
});

test("a record alias constructor preserves declaration order in proofs and optimized Elm", async t => {
  const app = project(t, {
    "src/Flags.elm": `module Flags exposing (Flags, flipped)
type alias Flags a =
    { z : a, a : Bool }

flipped : Flags Bool
flipped = Flags False True
`,
    "src/Law.felm": `module Law exposing (..)
import Flags exposing (Flags, flipped)

theorem correct : flipped == { z = False, a = True } = by refl
theorem make : (b : Bool) -> Flags b False == { a = False, z = b }
make b = by refl
`,
    "src/Main.elm": `port module Main exposing (main)
import Flags
port output : (Bool, Bool) -> Cmd msg

main : Program () () Never
main =
    Platform.worker
        { init = \\_ -> ( (), output (Flags.flipped.z, Flags.flipped.a) )
        , update = \\msg _ -> never msg
        , subscriptions = \\_ -> Sub.none
        }
`,
  });
  const checked = certificate(app, "src/Flags.elm", "src/Law.felm");
  for (const role of ["value", "type"]) {
    assert.ok(checked.some(d => d.name === "author/project:Flags:" + role + ":Flags"));
  }
  assert.deepEqual(await app.output(), [false, true]);
});

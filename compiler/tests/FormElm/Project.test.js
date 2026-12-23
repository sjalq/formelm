"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const fs = require("node:fs");
const path = require("node:path");
const project = require("./Project");
const { replay } = require("../../scripts/formelm-replay");

function useDirectories(app, dirs) {
  const config = JSON.parse(fs.readFileSync(path.join(app.dir, "elm.json"), "utf8"));
  config["source-directories"] = dirs;
  app.write("elm.json", JSON.stringify(config));
}

const leaf = `module Data.Ready exposing (ready)
ready : Bool
ready = True
`;

const logical = `module Tools.Laws exposing
    ( flag
    , responds
    )

import Data.Ready as Ready
import Other

flag : Bool
flag = Ready.ready && Other.confirmed

theorem responds : flag == True = by refl
`;

const proof = `module Proof exposing (..)

{- import Not.A.Dependency -}
import Tools.Laws as L exposing
    ( responds
    , flag
    )

theorem checked : flag == True = responds
theorem checkedAgain : L.flag == True = L.responds
`;

const main = `port module Main exposing (main)

import Tools.Laws as L exposing (responds)

port output : Bool -> Cmd msg

main : Program () () Never
main =
    Platform.worker
        { init = \\_ -> ( (), output L.flag )
        , update = \\msg _ -> never msg
        , subscriptions = \\_ -> Sub.none
        }


theorem application : L.flag == True = responds
`;

function graph(t) {
  const app = project(t, {
    "lib/Data/Ready.elm": leaf,
    "lib/Other.elm": "module Other exposing (confirmed)\nimport Data.Ready as R\nconfirmed = R.ready\n",
    "src/Tools/Laws.felm": logical,
    "checks/Proof.felm": proof,
    "src/Main.felm": main,
  });
  useDirectories(app, ["src", "lib"]);
  return app;
}

test("a single companion finds a diamond across source roots and replays dependencies once", t => {
  const app = graph(t);
  const cert = path.join(app.dir, "proof.json");
  const exported = path.join(app.dir, "Erased.elm");
  const result = app.run("verify", "checks/Proof.felm", "--strict", "--report=evidence",
    "--certificate=" + cert, "--erase=" + exported);
  assert.equal(result.status, 0, result.stderr + result.stdout);
  const evidence = JSON.parse(result.stdout);
  assert.deepEqual(evidence.modules.map(m => m.name), ["Data.Ready", "Other", "Tools.Laws", "Proof"]);
  assert.ok(replay(JSON.parse(fs.readFileSync(cert, "utf8"))) > 0);
  const erased = fs.readFileSync(exported, "utf8");
  assert.match(erased, /import Tools\.Laws as L exposing\s*\(flag\)/);
  assert.doesNotMatch(erased, /responds/);
  // The input order is independent of the topological order.
  assert.deepEqual(app.verify("checks/Proof.felm", "lib/Other.elm", "lib/Data/Ready.elm"), []);
  assert.deepEqual(app.verify("checks/Proof.felm", "--project=elm.json"), []);
});

test("proof erasure never exposes a private runtime declaration", t => {
  const app = project(t, {
    "src/Private.felm": `module Private exposing (law)
secret = True
theorem law : secret == True = by refl
`,
  });
  const result = app.run("verify", "src/Private.felm", "--erase=Private.elm");
  assert.equal(result.status, 0, result.stderr);
  const erased = fs.readFileSync(path.join(app.dir, "Private.elm"), "utf8");
  assert.doesNotMatch(erased.split("\n")[0], /secret|law|\.\./);
  assert.match(erased, /secret = True/);
});

test("cached builds compile exactly the bodies that were checked, including imported proofs", async t => {
  const app = graph(t);
  const file = "lib/Data/Ready.elm";
  const date = new Date("2025-01-01T12:00:00Z");
  const set = body => {
    app.write(file, body);
    fs.utimesSync(path.join(app.dir, file), date, date);
  };
  set(leaf);
  const cached = app.run("make", file, "--output=/dev/null");
  assert.equal(cached.status, 0, cached.stderr);
  assert.equal(await app.output("src/Main.felm"), true);

  set(leaf.replace("True", "False"));
  const bad = app.run("make", "src/Main.felm", "--report=json", "--output=rejected.js");
  assert.equal(bad.status, 1, bad.stderr);
  assert.match(JSON.stringify(JSON.parse(bad.stderr.replace(/^Compiled in DEV mode.*\n/, ""))), /responds/);
  assert.equal(fs.existsSync(path.join(app.dir, "rejected.js")), false);

  app.write("src/Tools/Laws.felm", logical.replace("== True", "== False"));
  app.write("src/Main.felm", main.replace("== True", "== False"));
  assert.equal(await app.output("src/Main.felm"), false);

  app.write("src/Tools/Laws.felm", logical.replace("by refl", "by ?hole"));
  const hole = app.run("make", "src/Main.felm", "--output=rejected.js");
  assert.equal(hole.status, 1);
  assert.match(hole.stderr, /hole/);
});

for (const [name, change, error] of [
  ["cyclic dependencies", app => app.write("lib/Data/Ready.elm", "module Data.Ready exposing (..)\nimport Other\nready = Other.confirmed\n"), /Cyclic.*Other/],
  ["two extensions", app => app.write("src/Tools/Laws.elm", "module Tools.Laws exposing (..)\nflag = True\n"), /Ambiguous.*Laws/],
  ["same module in two roots", app => app.write("src/Data/Ready.elm", leaf), /Ambiguous.*Ready/],
  ["an incorrect module header", app => app.write("lib/Data/Ready.elm", leaf.replace("Data.Ready", "Data.Wrong")), /Ready.*Wrong/],
  ["a missing module", app => app.write("lib/Other.elm", "module Other exposing (..)\nimport Gone\nconfirmed = True\n"), /Gone/],
  ["a malformed imported proof", app => app.write("src/Tools/Laws.felm", logical.replace("by refl", "by potato")), /potato/],
]) {
  test("both verify and make reject " + name, t => {
    const app = graph(t);
    change(app);
    assert.match(JSON.stringify(app.verify("checks/Proof.felm")), error);
    const result = app.run("make", "src/Main.felm", "--output=invalid.js");
    assert.equal(result.status, 1);
    assert.match(result.stderr, error);
    assert.equal(fs.existsSync(path.join(app.dir, "invalid.js")), false);
  });
}

test("ordinary Elm cannot use a companion as an implementation module", t => {
  const app = project(t, {
    "src/Code.felm": "module Code exposing (..)\nflag = True\ntheorem here : flag == True = by refl\n",
    "src/Client.elm": "module Client exposing (..)\nimport Code\nuses = Code.flag\n",
  });
  assert.match(JSON.stringify(app.verify("src/Client.elm")), /cannot import Code.felm/);
  const compiled = app.run("make", "src/Client.elm", "--output=/dev/null");
  assert.equal(compiled.status, 1);
  assert.match(compiled.stderr, /cannot import Code.felm/);
});

test("standalone checks use sibling implementations without an Elm package cache", t => {
  const app = project(t, {
    "outside/A.elm": "module A exposing (x)\nx = True\n",
    "outside/Law.felm": "module Law exposing (..)\nimport A\ntheorem good : A.x == True = by refl\n",
  });
  fs.unlinkSync(path.join(app.dir, "elm.json"));
  assert.deepEqual(app.verify("--standalone", "outside/Law.felm"), []);
  assert.deepEqual(app.verify("outside/Law.felm"), []);
  assert.match(JSON.stringify(app.verify("outside/Missing.felm")), /Could not read/);
});

test("actual package interfaces allow ordinary imports while unverified calls remain visible", t => {
  const app = project(t, {
    "src/Code.elm": `module Code exposing (..)
import Dict

empty = Dict.empty

flag = True
`,
    "src/Laws.felm": "module Laws exposing (..)\nimport Code\ntheorem yes : Code.flag == True = by refl\n",
  });
  const result = app.run("verify", "src/Laws.felm", "--report=evidence");
  assert.equal(result.status, 0, result.stderr + result.stdout);
  const report = JSON.parse(result.stdout);
  assert.deepEqual(report.modules[0].uncertified.map(([n]) => n), ["empty"]);
  assert.match(JSON.stringify(app.verify("src/Laws.felm")), /Code.empty/);
});

test("package exposure checks proofs even with no explicit make target", t => {
  const app = project(t, {
    "src/Lib.felm": "module Lib exposing (flag, ok)\nflag = True\ntheorem ok : flag == True = by refl\n",
  });
  app.write("elm.json", JSON.stringify({
    type: "package", name: "author/proven", summary: "Verify a pure flag", license: "BSD-3-Clause",
    version: "1.0.0", "exposed-modules": ["Lib"], "elm-version": "0.19.0 <= v < 0.20.0",
    dependencies: { "elm/core": "1.0.0 <= v < 2.0.0" }, "test-dependencies": {},
  }));
  const verified = app.run("verify", "--strict", "--report=evidence", "src/Lib.felm");
  assert.equal(verified.status, 0, verified.stdout + verified.stderr);
  assert.equal(JSON.parse(verified.stdout).modules[0].identity, "author/proven:Lib");
  const good = app.run("make");
  assert.equal(good.status, 0, good.stdout + good.stderr);
  app.write("src/Lib.felm", "module Lib exposing (flag)\nflag = False\ntheorem ok : flag == True = by refl\n");
  const bad = app.run("make");
  assert.equal(bad.status, 1);
  assert.match(bad.stderr, /theorem ok/);
});

test("an external companion can target a named project and kernel application", t => {
  const app = project(t, {
    "app/src/Flag.elm": "module Flag exposing (value)\nvalue = True\n",
    "proof/Laws.felm": "module Laws exposing (..)\nimport Flag\ntheorem law : Flag.value == True = by refl\n",
  });
  fs.renameSync(path.join(app.dir, "elm.json"), path.join(app.dir, "app/elm.json"));
  const result = app.run("verify", "--project=" + path.join(app.dir, "app"), "--kernel-package=elm/example",
    "--builddir=ProofCache", "proof/Laws.felm", "--strict", "--report=evidence");
  assert.equal(result.status, 0, result.stdout + result.stderr);
  assert.deepEqual(JSON.parse(result.stdout).modules.map(m => m.identity), ["elm/example:Flag", "elm/example:Laws"]);
  assert.match(JSON.stringify(app.verify("--project=./app", "--standalone", "proof/Laws.felm")), /Choose either/);
});

test("Zed jumps through an alias and shows a failed imported proof on the open file", t => {
  const app = graph(t);
  app.write("src/Tools/Laws.felm", logical.replace("by refl", "by ?inspect"));
  const file = path.join(app.dir, "checks/Proof.felm");
  const uri = require("node:url").pathToFileURL(file).href;
  const textDocument = { uri, text: proof };
  const line = proof.split("\n").findIndex(l => l.includes("L.responds"));
  const character = proof.split("\n")[line].indexOf("L.responds") + 4;
  const input = [
    { method: "textDocument/didOpen", params: { textDocument } },
    { id: 1, method: "textDocument/definition", params: { textDocument, position: { line, character } } },
  ].map(request => {
    const message = JSON.stringify({ jsonrpc: "2.0", ...request });
    return "Content-Length: " + Buffer.byteLength(message) + "\r\n\r\n" + message;
  }).join("");
  const result = require("node:child_process").spawnSync(process.execPath,
    [path.join(__dirname, "../../../zed-formelm/lsp/formelm-lsp.js")], { input, encoding: "utf8" });
  assert.equal(result.status, 0, result.stderr);
  const messages = result.stdout.split(/Content-Length: \d+\r\n\r\n/).filter(Boolean).map(x => JSON.parse(x));
  const locations = messages.find(m => m.id === 1).result;
  assert.equal(locations.length, 1);
  assert.ok(locations[0].uri.endsWith("/src/Tools/Laws.felm"));
  const diagnostics = messages.find(m => m.method === "textDocument/publishDiagnostics").params;
  assert.equal(diagnostics.uri, uri);
  assert.match(diagnostics.diagnostics[0].message, /Tools\/Laws\.felm.*\n.*inspect/);
});

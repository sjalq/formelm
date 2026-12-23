"use strict";

const assert = require("node:assert/strict");
const { spawn } = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");
const test = require("node:test");
const { pathToFileURL } = require("node:url");
const project = require("./Project");

const file = "src/Proof.felm";
const header = "module Proof exposing (..)\n\n";
const append = header + `theorem right : (xs : List a) -> xs ++ [] == xs
right xs =
    by ?right`;

function languageServer(t) {
  const processLsp = spawn(process.execPath, [path.resolve(__dirname, "../../../zed-formelm/lsp/formelm-lsp.js")]);
  t.after(() => processLsp.kill());
  let errors = "";
  processLsp.stderr.setEncoding("utf8").on("data", data => { errors += data; });

  async function* read() {
    let buffer = Buffer.alloc(0);
    for await (const data of processLsp.stdout) {
      buffer = Buffer.concat([buffer, data]);
      for (;;) {
        const boundary = buffer.indexOf("\r\n\r\n");
        if (boundary < 0) break;
        const length = Number(buffer.toString("ascii", 0, boundary).match(/Content-Length: (\d+)/i)[1]);
        const end = boundary + 4 + length;
        if (buffer.length < end) break;
        yield JSON.parse(buffer.toString("utf8", boundary + 4, end));
        buffer = buffer.subarray(end);
      }
    }
    throw new Error("The language server stopped. " + errors);
  }

  const messages = read();
  function send(method, params, id) {
    const body = JSON.stringify({ jsonrpc: "2.0", id, method, params });
    processLsp.stdin.write("Content-Length: " + Buffer.byteLength(body) + "\r\n\r\n" + body);
  }
  async function request(method, params, id) {
    send(method, params, id);
    const { value } = await messages.next();
    assert.equal(value.id, id);
    return value.result;
  }
  async function published() {
    const { value } = await messages.next();
    assert.equal(value.method, "textDocument/publishDiagnostics");
    return value.params.diagnostics;
  }
  return { send, request, published };
}

test("Zed offers an exact, versioned edit for a saved proof and clears it on change", async t => {
  const app = project(t, { [file]: append });
  const textDocument = { uri: pathToFileURL(path.join(app.dir, file)).href };
  const lsp = languageServer(t);
  const { capabilities } = await lsp.request("initialize",
    { capabilities: { workspace: { workspaceEdit: { documentChanges: true } } } }, 1);
  assert.deepEqual(capabilities.codeActionProvider.codeActionKinds, ["quickfix"]);
  lsp.send("textDocument/didOpen", { textDocument: { ...textDocument, version: 7, text: append } });
  const [diagnostic] = await lsp.published();
  const range = { start: { line: 4, character: 7 }, end: { line: 4, character: 13 } };
  assert.deepEqual(diagnostic.range, range);
  const hover = await lsp.request("textDocument/hover", { textDocument, position: range.start }, 2);
  assert.match(hover.contents.value, /xs : .*List/);
  assert.match(hover.contents.value, /Replace \?right with .auto./);
  const actions = { textDocument, range, context: { diagnostics: [diagnostic] } };
  const [action] = await lsp.request("textDocument/codeAction", actions, 3);
  assert.equal(action.kind, "quickfix");
  assert.deepEqual(action.edit.documentChanges,
    [{ textDocument: { ...textDocument, version: 7 }, edits: [{ range, newText: "auto" }] }]);
  const elsewhere = { line: 3, character: 0 };
  assert.deepEqual(await lsp.request("textDocument/codeAction",
    { ...actions, range: { start: elsewhere, end: elsewhere } }, 4), []);
  const fixed = append.replace("?right", "auto");
  lsp.send("textDocument/didChange", { textDocument: { ...textDocument, version: 8 }, contentChanges: [{ text: fixed }] });
  assert.deepEqual(await lsp.published(), []);
  assert.deepEqual(await lsp.request("textDocument/codeAction", actions, 5), []);
  app.write(file, fixed);
  lsp.send("textDocument/didSave", { textDocument, text: fixed });
  assert.deepEqual(await lsp.published(), []);
  app.certificate(file);
});

function applyEdit(text, edit) {
  const lines = text.split("\n");
  const row = lines[edit.line - 1];
  assert.equal(edit.line, edit.endLine);
  assert.equal(row.slice(edit.column - 1, edit.endColumn - 1), edit.hole);
  lines[edit.line - 1] = row.slice(0, edit.column - 1) + edit.suggestion + row.slice(edit.endColumn - 1);
  return lines.join("\n");
}

for (const [description, body, replacement] of [
  ["a local fact in a tactic", "theorem id : (p : Prop) -> p -> p\nid p yes = by ?finish", "exact yes"],
  ["a local fact in a term", "theorem id : (p : Prop) -> p -> p\nid p yes = ?finish", "yes"],
  ["an exact argument", "theorem id : (p : Prop) -> p -> p\nid p yes = by exact ?finish", "yes"],
  ["a whole proof", "theorem right : (xs : List a) -> xs ++ [] == xs\nright xs =\n    ?right", "by auto"],
  ["a bare question mark", "theorem t : True == True\nt = by ?", "auto"],
  ["a branch with an induction hypothesis", `theorem right : (xs : List a) -> xs ++ [] == xs
right xs =
    by
        induction xs
        case Nil -> refl
        case Cons h rest ih -> ?next`, "auto"],
  ["a local proof", `theorem step : (b : Bool) -> b == b
step b =
    by
        let
            local : b == b
            local = by ?fill
        in
        exact local`, "auto"],
]) {
  test("a checked replacement for " + description + " replays only after editing", t => {
    const text = header + body;
    const app = project(t, { [file]: text });
    const [hole] = app.verify(file, "--certificate=unfinished.json", "--erase=unfinished.elm");
    assert.equal(hole.title, "FORMELM PROOF HOLE");
    assert.equal(hole.suggestion, replacement);
    assert.ok(hole.goal);
    assert.ok(Array.isArray(hole.facts));
    if (hole.hole === "?next") {
      assert.ok(hole.facts.includes("ih : ((rest ++ []) == rest)"));
      assert.ok(hole.facts.includes("rest : (List a)"));
    }
    assert.equal(fs.readFileSync(path.join(app.dir, file), "utf8"), text);
    for (const output of ["unfinished.json", "unfinished.elm"]) {
      assert.ok(!fs.existsSync(path.join(app.dir, output)));
    }
    app.write(file, applyEdit(text, hole));
    app.certificate(file);
  });
}

test("positions ignore literals, nested comments and line comments and use UTF-16 offsets", t => {
  const row = 'theorem t : "🌲?x" == "🌲?x" = by {- nested {- ?x -} -} ?x -- ?x';
  const text = (header + "-- ?x\n" + row + "\n").replaceAll("\n", "\r\n");
  const app = project(t, { [file]: text });
  const [hole] = app.verify(file);
  assert.equal(hole.column, row.indexOf("?x --") + 1);
  assert.equal(hole.line, 4);
  assert.equal(hole.suggestion, "auto");
  app.write(file, applyEdit(text, hole));
  app.certificate(file);
});

test("a location or hole marker in data cannot redirect a proof edit", t => {
  const text = header + 'theorem echo : "Hole ?x (line 7)" == "Hole ?x (line 7)" = by ?x';
  const app = project(t, { [file]: text });
  const [hole] = app.verify(file);
  assert.equal(hole.line, 3);
  assert.equal(hole.column, text.split("\n").at(-1).lastIndexOf("?x") + 1);
  assert.equal(hole.goal, '("Hole ?x (line 7)" == "Hole ?x (line 7)")');
  app.write(file, applyEdit(text, hole));
  app.certificate(file);
});

test("the CLI underlines the token and gives the checked edit", t => {
  const app = project(t, { [file]: append });
  const output = app.run("verify", "--strict", file);
  assert.equal(output.status, 1);
  const message = (output.stdout + output.stderr).replace(/\x1b\[[0-9;]*m/g, "");
  assert.match(message, /\^\^\^\^\^\^\s*\n/);
  assert.match(message, /Replace \?right with .auto./);
});

test("one unsolved step never makes a broken proof or a later error look successful", t => {
  const app = project(t, { [file]: append });
  for (const [text, ...flags] of [
    [append.replace("xs ++ [] == xs", "xs == []")],
    [append, "--search-steps=1"],
    [append, "--proof-fuel=1"],
    [append + "\n\ntheorem lie : True == False\nlie = by refl"],
    [append + "\n\ntheorem later : True == True\nlater = by ?later"],
    [append + "\n       refl"],
  ]) {
    app.write(file, text);
    const errors = app.verify(file, ...flags);
    assert.ok(errors.some(d => d.hole === "?right" && d.suggestion === null), JSON.stringify(errors));
  }
});

test("the compiler checks the actual imports before suggesting an edit", t => {
  const imported = "src/Flag.elm";
  const elm = "module Flag exposing (keep)\n\nkeep b = b\n";
  const text = header + "import Flag exposing (keep)\n\ntheorem kept : (b : Bool) -> keep b == b\nkept b = by ?proof";
  const app = project(t, { [file]: text, [imported]: elm });
  const [checked] = app.verify(file);
  assert.equal(checked.suggestion, "auto");
  app.write(imported, elm.replace("keep b = b", "keep b = True"));
  const [open] = app.verify(file);
  assert.equal(open.hole, "?proof");
  assert.equal(open.suggestion, null);
});

test("an executable hole reports the linear binder without choosing its implementation", t => {
  const text = header + "keep : (1 b : Bool) -> Bool\nkeep b = ?answer";
  const app = project(t, { [file]: text });
  const [hole] = app.verify(file);
  assert.deepEqual(hole.facts, ["(1 b : Bool)"]);
  assert.equal(hole.goal, "Bool");
  assert.equal(hole.suggestion, null);
});

test("a hole imported from another file has no quick fix in the caller", async t => {
  const other = "src/Other.felm";
  const text = header + "import Other exposing (keep)\n\nexample = keep True";
  const app = project(t, {
    [file]: text,
    [other]: "module Other exposing (..)\n\nkeep b = b\n\ntheorem ok : True == True\nok = by ?proof",
  });
  const lsp = languageServer(t);
  const textDocument = { uri: pathToFileURL(path.join(app.dir, file)).href };
  lsp.send("textDocument/didOpen", { textDocument: { ...textDocument, text, version: 1 } });
  const [diagnostic] = await lsp.published();
  assert.match(diagnostic.message, /Other.felm/);
  assert.equal(diagnostic.data, undefined);
  const params = { textDocument, range: diagnostic.range, context: { diagnostics: [diagnostic] } };
  assert.deepEqual(await lsp.request("textDocument/codeAction", params, 1), []);
});

#!/usr/bin/env node
"use strict";

/**
 * FormElm LSP server (stdio JSON-RPC 2.0) for Zed and other LSP editors.
 *
 * Provides:
 *   - Live diagnostics on open/save via `eco verify --report=json`
 *   - Checked proof replacements via `textDocument/codeAction`
 *   - Go-to-definition (`textDocument/definition`) across `.felm` and imported `.elm` files
 *   - Hover (`textDocument/hover`) showing theorem/function/type signatures & `?hole` goals
 *   - Document symbols (`textDocument/documentSymbol`) for outline & Cmd+Shift+O navigation
 */

const fs = require("fs");
const path = require("path");
const { execFile } = require("child_process");

const ECO_BIN =
  process.env.FORMELM_ECO_BIN ||
  path.resolve(__dirname, "..", "..", "compiler", "bin", "index.js");

const diagnosticsByUri = new Map();
const openTextByUri = new Map();
const activeChecks = new Map();
const versions = new Map();
let versionedEdits = false;
let buffer = Buffer.alloc(0);

function sendMessage(obj) {
  const json = JSON.stringify(obj);
  const bytes = Buffer.byteLength(json, "utf8");
  process.stdout.write(`Content-Length: ${bytes}\r\n\r\n${json}`);
}

function uriToPath(uri) {
  if (!uri.startsWith("file://")) return uri;
  return decodeURIComponent(uri.slice("file://".length));
}

function pathToUri(p) {
  return "file://" + encodeURI(path.resolve(p));
}

function readDocText(uri) {
  if (openTextByUri.has(uri)) return openTextByUri.get(uri);
  try {
    return fs.readFileSync(uriToPath(uri), "utf8");
  } catch (_) {
    return "";
  }
}

// Navigation also works on an unfinished buffer. Verification itself uses
// the compiler's parser, including for imports in a dependency.
function importedFiles(file, src, qualifier) {
  let dir = path.dirname(file);
  let roots = [dir];
  for (;;) {
    const manifest = path.join(dir, "elm.json");
    if (fs.existsSync(manifest)) {
      try {
        const project = JSON.parse(fs.readFileSync(manifest, "utf8"));
        roots = (project["source-directories"] || ["src"]).map(d => path.resolve(dir, d));
      } catch (_) {
        // The compiler reports malformed project files.
      }
      break;
    }
    const parent = path.dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }
  const found = [];
  for (const match of src.matchAll(/^import\s+([A-Z][\w.]*)(?:\s+as\s+([A-Z]\w*))?/gm)) {
    if (qualifier && (match[2] || match[1]) !== qualifier) continue;
    const stem = match[1].split(".").join(path.sep);
    for (const root of roots) {
      for (const ext of [".elm", ".felm"]) {
        const candidate = path.join(root, stem + ext);
        if (fs.existsSync(candidate)) found.push(candidate);
      }
    }
  }
  return found;
}

/**
 * Indexes all top-level definitions (theorem, def, refine, total, type, type alias,
 * constructors, and Elm value definitions) in a source string.
 */
function signatureAt(lines, start) {
  const parts = [lines[start].trimEnd()];
  if (/\s=(?!=)/.test(parts[0])) return parts[0].trim();
  for (let i = start + 1; i < lines.length; i++) {
    const line = lines[i];
    if (!/^\s+\S/.test(line) || /^\s*(?:by\b|--|\{-|=(?!=))/.test(line)) break;
    parts.push(line.trimEnd());
    if (/\s=(?!=)/.test(line)) break;
  }
  return parts.join("\n").trim();
}

function signatureEnd(definition) {
  const lines = definition.detail.split("\n");
  return { line: definition.line + lines.length - 1, character: lines[lines.length - 1].length };
}

function indexDefinitions(filePath, text) {
  const defs = [];
  const lines = text.split(/\r?\n/);
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];

    // A qualified signature strengthens an existing Elm function.
    let m = line.match(/^(?:refine\s+)?((?:[A-Z]\w*\.)+[a-z][A-Za-z0-9_']*)\s*:/);
    if (m) {
      defs.push({ name: m[1], kind: 11, detail: signatureAt(lines, i),
        filePath, line: i, col: line.indexOf(m[1]) });
      continue;
    }

    // theorem / def / refine / total
    m = line.match(/^(theorem|def|refine|total)\s+([a-z][A-Za-z0-9_']*)\b/);
    if (m) {
      defs.push({
        name: m[2],
        kind: m[1] === "refine" ? 11 : 12,
        detail: signatureAt(lines, i),
        filePath,
        line: i,
        col: line.indexOf(m[2], m[1].length),
      });
      continue;
    }

    // type alias Name
    m = line.match(/^type\s+alias\s+([A-Z][A-Za-z0-9_']*)\b/);
    if (m) {
      defs.push({
        name: m[1],
        kind: 23,
        detail: line.trim(),
        filePath,
        line: i,
        col: line.indexOf(m[1]),
      });
      continue;
    }

    // type Name (including indexed GADT `type Vec a : Nat -> Type`)
    m = line.match(/^type\s+([A-Z][A-Za-z0-9_']*)\b/);
    if (m) {
      defs.push({
        name: m[1],
        kind: 10,
        detail: line.trim(),
        filePath,
        line: i,
        col: line.indexOf(m[1]),
      });
      continue;
    }

    // Union / GADT constructor `    = Ctor ...` or `    | Ctor ...`
    m = line.match(/^\s+[=|]\s+([A-Z][A-Za-z0-9_']*)\b/);
    if (m) {
      defs.push({
        name: m[1],
        kind: 9,
        detail: line.trim(),
        filePath,
        line: i,
        col: line.indexOf(m[1]),
      });
      continue;
    }

    // Standard Elm top-level type annotation `foo : ...`
    m = line.match(/^([a-z][A-Za-z0-9_']*)\s*:/);
    if (m) {
      defs.push({
        name: m[1],
        kind: 12,
        detail: signatureAt(lines, i),
        filePath,
        line: i,
        col: 0,
      });
      continue;
    }
  }
  return defs;
}

function wordAtPosition(text, lineNum, charNum) {
  const lines = text.split(/\r?\n/);
  const line = lines[lineNum] || "";
  if (charNum < 0 || charNum > line.length) return null;
  let start = charNum;
  let end = charNum;
  const isIdent = (c) => /[A-Za-z0-9_']/.test(c);
  while (start > 0 && isIdent(line[start - 1])) start--;
  while (end < line.length && isIdent(line[end])) end++;
  const word = line.slice(start, end);
  const prefix = line.slice(0, start).match(/(?:^|[^\w.])([A-Z]\w*(?:\.[A-Z]\w*)*)\.$/);
  return word.length > 0 ? { word, qualifier: prefix?.[1] } : null;
}

function findDefinitionsForWord(uri, { word, qualifier }) {
  const filePath = uriToPath(uri);
  const text = readDocText(uri);
  const filesToSearch = [{ path: filePath, text }];
  for (const imp of importedFiles(filePath, text, qualifier)) {
    try {
      filesToSearch.push({ path: imp, text: readDocText(pathToUri(imp)) });
    } catch (_) {}
  }

  const matches = [];
  for (const f of filesToSearch) {
    for (const d of indexDefinitions(f.path, f.text)) {
      if (d.name === (qualifier && f.path === filePath ? qualifier + "." + word : word)) {
        matches.push(d);
      }
    }
  }
  return matches;
}

function savedText(uri) {
  try {
    return fs.readFileSync(uriToPath(uri), "utf8");
  } catch (_) {
    return null;
  }
}

function clearDiagnostics(uri) {
  activeChecks.delete(uri);
  diagnosticsByUri.delete(uri);
  sendMessage({ jsonrpc: "2.0", method: "textDocument/publishDiagnostics", params: { uri, diagnostics: [] } });
}

function verifyDocument(uri) {
  const filePath = uriToPath(uri);
  if (!filePath.endsWith(".felm")) return;
  const snapshot = savedText(uri);
  if (snapshot !== readDocText(uri)) return clearDiagnostics(uri);

  const args = [ECO_BIN, "verify", filePath, "--report=json"];
  const check = Symbol(uri);
  activeChecks.set(uri, check);
  execFile(process.execPath, args, { cwd: path.dirname(filePath), maxBuffer: 4 * 1024 * 1024 }, (err, stdout, stderr) => {
    if (activeChecks.get(uri) !== check) return;
    activeChecks.delete(uri);
    if (snapshot !== savedText(uri) || snapshot !== readDocText(uri)) return clearDiagnostics(uri);
    const lines = String(stdout || "").trim().split(/\r?\n/);
    let parsed = [];
    for (let i = lines.length - 1; i >= 0; i--) {
      const l = lines[i].trim();
      if (l.startsWith("[") && l.endsWith("]")) {
        try {
          parsed = JSON.parse(l);
          break;
        } catch (_) {}
      }
    }

    if (err && !parsed.length) {
      parsed.push({ title: "Verification failed", message: String(stderr || err.message).trim() });
    }
    const sourceLines = snapshot.split(/\r?\n/);
    const lspDiags = parsed.map(d => {
      const dependency = d.path && path.resolve(path.dirname(filePath), d.path) !== path.resolve(filePath);
      const line = dependency ? 0 : Math.max(0, (d.line || 1) - 1);
      const column = dependency ? 0 : Math.max(0, (d.column || 1) - 1);
      const where = dependency ? d.path + ":" + (d.line || 1) + "\n" : "";
      const message = where + d.title + ": " + d.message + (d.hint ? "\n\nHint: " + d.hint : "");
      const row = sourceLines[line] || "";
      const end = !dependency && d.endLine === d.line && d.endColumn ? d.endColumn - 1 : row.length;
      const diagnostic = {
        range: { start: { line, character: column }, end: { line, character: end } },
        severity: d.severity === "info" ? 3 : 1,
        source: "formelm",
        message,
      };
      if (!dependency && d.suggestion && d.hole && row.slice(column, end) === d.hole) {
        diagnostic.data = { token: d.hole, replacement: d.suggestion };
      }
      return diagnostic;
    });

    diagnosticsByUri.set(uri, lspDiags);
    sendMessage({
      jsonrpc: "2.0",
      method: "textDocument/publishDiagnostics",
      params: { uri, diagnostics: lspDiags },
    });
  });
}

function codeActions({ textDocument: { uri }, range, context }) {
  if (context?.only && !context.only.includes("quickfix")) return [];
  if (!openTextByUri.has(uri) || savedText(uri) !== openTextByUri.get(uri)) return [];
  const actions = [];
  for (const diagnostic of diagnosticsByUri.get(uri) || []) {
    const { start, end } = diagnostic.range;
    if (!diagnostic.data || range.end.line < start.line || range.start.line > end.line) continue;
    if (range.end.line === start.line && range.end.character < start.character) continue;
    if (range.start.line === end.line && range.start.character >= end.character) continue;
    const { token, replacement } = diagnostic.data;
    const edits = [{ range: diagnostic.range, newText: replacement }];
    const edit = versionedEdits
      ? { documentChanges: [{ textDocument: { uri, version: versions.get(uri) ?? null }, edits }] }
      : { changes: { [uri]: edits } };
    actions.push({
      title: "Replace " + token + " with " + replacement,
      kind: "quickfix", diagnostics: [diagnostic], isPreferred: true, edit,
    });
  }
  return actions;
}

function handleMessage(msg) {
  if (msg.method === "initialize") {
    versionedEdits = !!msg.params?.capabilities?.workspace?.workspaceEdit?.documentChanges;
    sendMessage({
      jsonrpc: "2.0",
      id: msg.id,
      result: {
        capabilities: {
          textDocumentSync: { openClose: true, change: 1, save: { includeText: true } },
          codeActionProvider: { codeActionKinds: ["quickfix"] },
          hoverProvider: true,
          definitionProvider: true,
          documentSymbolProvider: true,
        },
        serverInfo: { name: "formelm-lsp", version: "0.2.0" },
      },
    });
    return;
  }

  if (msg.method === "shutdown") {
    sendMessage({ jsonrpc: "2.0", id: msg.id, result: null });
    return;
  }

  if (msg.method === "exit") {
    process.exit(0);
  }

  if (msg.method === "textDocument/didOpen" && msg.params && msg.params.textDocument) {
    versions.set(msg.params.textDocument.uri, msg.params.textDocument.version);
    openTextByUri.set(msg.params.textDocument.uri, msg.params.textDocument.text || "");
    verifyDocument(msg.params.textDocument.uri);
    return;
  }

  if (msg.method === "textDocument/didChange" && msg.params && msg.params.textDocument) {
    const changes = msg.params.contentChanges || [];
    if (changes.length > 0 && typeof changes[changes.length - 1].text === "string") {
      const { uri, version } = msg.params.textDocument;
      versions.set(uri, version);
      openTextByUri.set(uri, changes[changes.length - 1].text);
      if (activeChecks.has(uri) || diagnosticsByUri.has(uri)) clearDiagnostics(uri);
    }
    return;
  }

  if (msg.method === "textDocument/didClose" && msg.params?.textDocument) {
    const { uri } = msg.params.textDocument;
    versions.delete(uri);
    openTextByUri.delete(uri);
    clearDiagnostics(uri);
    return;
  }

  if (msg.method === "textDocument/didSave" && msg.params && msg.params.textDocument) {
    if (typeof msg.params.text === "string") {
      openTextByUri.set(msg.params.textDocument.uri, msg.params.text);
    }
    verifyDocument(msg.params.textDocument.uri);
    return;
  }

  if (msg.method === "textDocument/codeAction" && msg.params?.textDocument) {
    sendMessage({ jsonrpc: "2.0", id: msg.id, result: codeActions(msg.params) });
    return;
  }

  if (msg.method === "textDocument/definition" && msg.params && msg.params.textDocument) {
    const uri = msg.params.textDocument.uri;
    const pos = msg.params.position || { line: 0, character: 0 };
    const word = wordAtPosition(readDocText(uri), pos.line, pos.character);
    if (!word) {
      sendMessage({ jsonrpc: "2.0", id: msg.id, result: null });
      return;
    }
    const defs = findDefinitionsForWord(uri, word);
    const locations = defs.map((d) => ({
      uri: pathToUri(d.filePath),
      range: {
        start: { line: d.line, character: d.col },
        end: { line: d.line, character: d.col + d.name.length },
      },
    }));
    sendMessage({ jsonrpc: "2.0", id: msg.id, result: locations.length > 0 ? locations : null });
    return;
  }

  if (msg.method === "textDocument/documentSymbol" && msg.params && msg.params.textDocument) {
    const uri = msg.params.textDocument.uri;
    const defs = indexDefinitions(uriToPath(uri), readDocText(uri));
    const symbols = defs.map((d) => ({
      name: d.name,
      detail: d.detail,
      kind: d.kind,
      range: {
        start: { line: d.line, character: 0 },
        end: signatureEnd(d),
      },
      selectionRange: {
        start: { line: d.line, character: d.col },
        end: { line: d.line, character: d.col + d.name.length },
      },
    }));
    sendMessage({ jsonrpc: "2.0", id: msg.id, result: symbols });
    return;
  }

  if (msg.method === "textDocument/hover" && msg.params && msg.params.textDocument) {
    const uri = msg.params.textDocument.uri;
    const pos = msg.params.position || { line: 0, character: 0 };
    const diags = diagnosticsByUri.get(uri) || [];
    const matchingDiags = diags.filter(d => d.range.start.line === pos.line &&
      (!d.data || (d.range.start.character <= pos.character && pos.character < d.range.end.character)));
    const blocks = [];

    if (matchingDiags.length > 0) {
      blocks.push("```text\n" + matchingDiags.map((d) => d.message).join("\n\n") + "\n```");
    }

    const word = wordAtPosition(readDocText(uri), pos.line, pos.character);
    if (word) {
      const defs = findDefinitionsForWord(uri, word);
      if (defs.length > 0) {
        const d = defs[0];
        blocks.push("```elm\n" + d.detail + "\n```\n*Defined in `" + path.basename(d.filePath) + ":" + (d.line + 1) + "`*");
      }
    }

    if (blocks.length > 0) {
      sendMessage({
        jsonrpc: "2.0",
        id: msg.id,
        result: { contents: { kind: "markdown", value: blocks.join("\n\n---\n\n") } },
      });
    } else {
      sendMessage({ jsonrpc: "2.0", id: msg.id, result: null });
    }
  }
}

process.stdin.on("data", (chunk) => {
  buffer = Buffer.concat([buffer, chunk]);
  while (true) {
    const headerEnd = buffer.indexOf("\r\n\r\n");
    if (headerEnd === -1) break;
    const header = buffer.slice(0, headerEnd).toString("utf8");
    const m = header.match(/Content-Length:\s*(\d+)/i);
    if (!m) {
      buffer = buffer.slice(headerEnd + 4);
      continue;
    }
    const len = parseInt(m[1], 10);
    if (buffer.length < headerEnd + 4 + len) break;
    const body = buffer.slice(headerEnd + 4, headerEnd + 4 + len).toString("utf8");
    buffer = buffer.slice(headerEnd + 4 + len);
    try {
      handleMessage(JSON.parse(body));
    } catch (_) {}
  }
});

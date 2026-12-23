#!/usr/bin/env node
"use strict";

/**
 * FormElm LSP server (stdio JSON-RPC 2.0) for Zed and other LSP editors.
 *
 * Provides:
 *   - Live diagnostics on open/save via `eco verify --report=json`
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

/**
 * Resolves imported `.elm` files for a `.felm` file by searching:
 *   1. Same directory (e.g. `MultiverseCore.elm`)
 *   2. Ancestor `src/` directories (e.g. `compiler/src/FormElm/CoreRules.elm`)
 *   3. `elm.json` `source-directories` if found in an ancestor directory
 */
function collectImportedElmFiles(felmPath, srcText) {
  const src = srcText || (() => { try { return fs.readFileSync(felmPath, "utf8"); } catch (_) { return ""; } })();
  const dir = path.dirname(felmPath);
  const searchRoots = new Set([dir]);

  // Walk up looking for `src/` or `elm.json`
  let cur = dir;
  for (let i = 0; i < 6; i++) {
    const srcCandidate = path.join(cur, "src");
    if (fs.existsSync(srcCandidate)) searchRoots.add(srcCandidate);
    const elmJson = path.join(cur, "elm.json");
    if (fs.existsSync(elmJson)) {
      try {
        const parsed = JSON.parse(fs.readFileSync(elmJson, "utf8"));
        for (const sd of parsed["source-directories"] || []) {
          searchRoots.add(path.resolve(cur, sd));
        }
      } catch (_) {}
    }
    const parent = path.dirname(cur);
    if (parent === cur) break;
    cur = parent;
  }

  const found = [];
  const seen = new Set();
  for (const line of src.split(/\r?\n/)) {
    const m = line.match(/^import\s+([A-Z][A-Za-z0-9_.]*)/);
    if (!m) continue;
    const modRel = m[1].split(".").join(path.sep) + ".elm";
    for (const root of searchRoots) {
      const candidate = path.join(root, modRel);
      if (fs.existsSync(candidate) && !seen.has(candidate)) {
        seen.add(candidate);
        found.push(candidate);
        break;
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

    // theorem / def / refine / total
    let m = line.match(/^(theorem|def|refine|total)\s+([a-z][A-Za-z0-9_']*)\b/);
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
  return word.length > 0 ? word : null;
}

function findDefinitionsForWord(uri, word) {
  const filePath = uriToPath(uri);
  const text = readDocText(uri);
  const filesToSearch = [{ path: filePath, text }];
  for (const imp of collectImportedElmFiles(filePath, text)) {
    try {
      filesToSearch.push({ path: imp, text: fs.readFileSync(imp, "utf8") });
    } catch (_) {}
  }

  const matches = [];
  for (const f of filesToSearch) {
    for (const d of indexDefinitions(f.path, f.text)) {
      if (d.name === word) {
        matches.push(d);
      }
    }
  }
  return matches;
}

function verifyDocument(uri) {
  const filePath = uriToPath(uri);
  if (!filePath.endsWith(".felm")) return;

  const args = [
    ECO_BIN,
    "verify",
    ...collectImportedElmFiles(filePath, readDocText(uri)),
    filePath,
    "--report=json",
  ];

  execFile(process.execPath, args, { maxBuffer: 4 * 1024 * 1024 }, (_err, stdout) => {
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

    const lspDiags = parsed
      .filter((d) => !d.path || path.resolve(d.path) === path.resolve(filePath) || filePath.endsWith(d.path))
      .map((d) => {
        const line0 = Math.max(0, (d.line || 1) - 1);
        const col0 = Math.max(0, (d.column || 1) - 1);
        const msg = d.hint ? `${d.title}: ${d.message}\n\nHint: ${d.hint}` : `${d.title}: ${d.message}`;
        return {
          range: {
            start: { line: line0, character: col0 },
            end: { line: line0, character: 200 },
          },
          severity: d.severity === "info" ? 3 : 1,
          source: "formelm",
          message: msg,
        };
      });

    diagnosticsByUri.set(uri, lspDiags);
    sendMessage({
      jsonrpc: "2.0",
      method: "textDocument/publishDiagnostics",
      params: { uri, diagnostics: lspDiags },
    });
  });
}

function handleMessage(msg) {
  if (msg.method === "initialize") {
    sendMessage({
      jsonrpc: "2.0",
      id: msg.id,
      result: {
        capabilities: {
          textDocumentSync: 1,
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
    openTextByUri.set(msg.params.textDocument.uri, msg.params.textDocument.text || "");
    verifyDocument(msg.params.textDocument.uri);
    return;
  }

  if (msg.method === "textDocument/didChange" && msg.params && msg.params.textDocument) {
    const changes = msg.params.contentChanges || [];
    if (changes.length > 0 && typeof changes[changes.length - 1].text === "string") {
      openTextByUri.set(msg.params.textDocument.uri, changes[changes.length - 1].text);
    }
    return;
  }

  if (msg.method === "textDocument/didSave" && msg.params && msg.params.textDocument) {
    if (typeof msg.params.text === "string") {
      openTextByUri.set(msg.params.textDocument.uri, msg.params.text);
    }
    verifyDocument(msg.params.textDocument.uri);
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
    const matchingDiags = diags.filter((d) => d.range.start.line === pos.line);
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

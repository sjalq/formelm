#!/usr/bin/env node
"use strict";

/**
 * FormElm LSP server (stdio JSON-RPC 2.0) for Zed and other LSP editors.
 *
 * Wraps `eco verify --report=json` to provide:
 *   - Live diagnostics on open/save (Elm-pretty messages & hints)
 *   - Interactive `?hole` goal display as Information diagnostics + Hover
 */

const fs = require("fs");
const path = require("path");
const { execFile } = require("child_process");

const ECO_BIN =
  process.env.FORMELM_ECO_BIN ||
  path.resolve(__dirname, "..", "..", "compiler", "bin", "index.js");

const diagnosticsByUri = new Map();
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

function collectSiblingElmImports(felmPath) {
  try {
    const dir = path.dirname(felmPath);
    const src = fs.readFileSync(felmPath, "utf8");
    const imports = [];
    for (const line of src.split(/\r?\n/)) {
      const m = line.match(/^import\s+([A-Z][A-Za-z0-9_.]*)/);
      if (!m) continue;
      const modRel = m[1].split(".").join(path.sep) + ".elm";
      const candidate = path.join(dir, modRel);
      if (fs.existsSync(candidate)) {
        imports.push(candidate);
      }
    }
    return imports;
  } catch (_) {
    return [];
  }
}

function verifyDocument(uri) {
  const filePath = uriToPath(uri);
  if (!filePath.endsWith(".felm")) return;

  const args = [
    ECO_BIN,
    "verify",
    ...collectSiblingElmImports(filePath),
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
        },
        serverInfo: { name: "formelm-lsp", version: "0.1.0" },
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
    verifyDocument(msg.params.textDocument.uri);
    return;
  }

  if (msg.method === "textDocument/didSave" && msg.params && msg.params.textDocument) {
    verifyDocument(msg.params.textDocument.uri);
    return;
  }

  if (msg.method === "textDocument/hover" && msg.params && msg.params.textDocument) {
    const uri = msg.params.textDocument.uri;
    const line = msg.params.position ? msg.params.position.line : 0;
    const diags = diagnosticsByUri.get(uri) || [];
    const matching = diags.filter((d) => d.range.start.line === line);
    if (matching.length > 0) {
      sendMessage({
        jsonrpc: "2.0",
        id: msg.id,
        result: {
          contents: {
            kind: "markdown",
            value: "```text\n" + matching.map((d) => d.message).join("\n\n") + "\n```",
          },
        },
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

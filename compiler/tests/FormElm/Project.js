"use strict";

const assert = require("node:assert/strict");
const { spawnSync } = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { audit } = require("../../scripts/formelm-replay");

const compiler = path.resolve(__dirname, "../../bin/index.js");
const elmJson = path.resolve(__dirname, "../../../examples/formelm/verified-queue-app/elm.json");

// Use a fresh project per test, including a real compiler cache on subsequent calls.
module.exports = function project(t, files) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "formelm-app-"));
  t.after(() => fs.rmSync(dir, { recursive: true, force: true }));
  fs.copyFileSync(elmJson, path.join(dir, "elm.json"));
  function write(file, source) {
    const target = path.join(dir, file);
    fs.mkdirSync(path.dirname(target), { recursive: true });
    fs.writeFileSync(target, source);
  }
  for (const [file, source] of Object.entries(files)) write(file, source);
  function run(...args) {
    const result = spawnSync(process.execPath, [compiler, ...args], { cwd: dir, encoding: "utf8" });
    if (result.error) throw result.error;
    assert.equal(result.signal, null, result.stderr);
    return result;
  }
  function verify(...inputs) {
    const result = run("verify", "--strict", "--report=json", ...inputs);
    assert.ok([0, 1].includes(result.status), result.stderr);
    const errors = JSON.parse(result.stdout);
    assert.equal(result.status, errors.length ? 1 : 0, result.stderr);
    return errors;
  }
  async function output(main = "src/Main.elm") {
    const result = run("make", main, "--optimize", "--output=worker.js");
    assert.equal(result.status, 0, result.stdout + result.stderr);
    const worker = path.join(dir, "worker.js");
    delete require.cache[require.resolve(worker)];
    const app = require(worker).Elm.Main.init();
    return new Promise(resolve => app.ports.output.subscribe(resolve));
  }
  function certificate(file, ...flags) {
    assert.deepEqual(verify(file, "--certificate=proof.json", ...flags), []);
    const proof = JSON.parse(fs.readFileSync(path.join(dir, "proof.json"), "utf8"));
    return { checked: audit(proof), proof };
  }
  return { dir, run, write, verify, output, certificate };
};

module.exports.worker = function worker(body, imports = "", type = "List Bool") {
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
};

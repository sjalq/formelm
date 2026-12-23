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

const labels = String.raw`module Labels exposing (..)

import String as S


tag : String -> Char
tag value =
    case value of
        "--" ->
            '?'

        "hello" ->
            '\u{1F600}'

        _ ->
            '='


quote : Char -> String
quote c =
    case c of
        '\n' ->
            "\\n"

        '"' ->
            "\""

        _ ->
            S.fromChar c


fields : String -> List String
fields line =
    S.split ":" line


suffix : String -> Int -> String
suffix key i =
    key ++ ":" ++ S.fromInt i


boundary : String
boundary =
    "\u{FFFF}"
`;

const claims = String.raw`module Labels.Proofs exposing (..)

import Labels exposing (..)


theorem marker : tag "--" == '?' = by refl


theorem fallback : tag "?" == '=' = by refl


theorem smile : tag "hello" == '😀' = by refl


theorem units : String.length "😀" == 2 = by refl


theorem chars : String.toList "😀?" == [ '😀', '?' ] = by refl


theorem code : Char.toCode (tag "hello") == 128512 = by refl


theorem bmp : String.toList boundary == [ '\u{FFFF}' ] = by refl


theorem escape : quote '\n' == "\\n" = by refl


theorem double : quote '"' == "\"" = by refl


theorem afterComparison : 2 >= 1 = by refl


theorem words : fields ":x::y:" == [ "", "x", "", "y", "" ] = by refl


theorem name : suffix "x" (-12) == "x:-12" = by refl


theorem comment :
    quote ';' ++ "?--{-" == ";?--{-" -- ?outside
comment =
    by refl
`;

function verify(app, file, ...flags) {
  assert.deepEqual(app.verify(file, "--certificate=proof.json", ...flags), []);
  const proof = JSON.parse(fs.readFileSync(path.join(app.dir, "proof.json"), "utf8"));
  const checked = audit(proof);
  return { checked, proof };
}

test("a companion checks imported text operations against the running Elm program", async t => {
  const file = "src/Labels/Proofs.felm";
  const app = project(t, {
    "src/Labels.elm": labels,
    [file]: claims,
    "src/Main.elm": worker(
      String.raw`fields ":x::y:" ++ [ suffix "x" (-12), quote '\n', quote '"', quote (tag "hello"), boundary ]`,
      "import Labels exposing (..)", "List String"
    ),
  });
  const { checked, proof } = verify(app, file);
  const same = verify(app, file, "--standalone", "src/Labels.elm");
  assert.deepEqual(same.checked, checked);
  assert.equal(proof.modules.at(-1).theorems.length, 13);
  const name = checked.find(d => d.name.endsWith(":value:suffix"));
  assert.ok(name.dependencies.includes("formelm/standard:FormElm.Text:value:fromInt"));
  assert.deepEqual(await app.output(), ["", "x", "", "y", "", "x:-12", "\\n", '"', "😀", String.fromCodePoint(65535)]);
  app.write("src/Labels.elm", labels.replace('S.split ":"', 'S.split ","'));
  assert.match(JSON.stringify(app.verify(file)), /words/);
});

test("erased dependent equations use ordinary Elm text and preserve literal spelling", async t => {
  const file = "src/Greet.felm";
  const app = project(t, {
    [file]: String.raw`module Greet exposing (..)


greet : (c : Char) -> (who : String) -> String
greet c who =
    String.cons c ("?--\"😀" ++ who ++ "'\n")


names : (line : String) -> List String
names line =
    String.split ":" line


theorem escaped : greet '\\' "Elm" == "\\?--\"\u{1F600}Elm'\n" = by refl


theorem split : names "a:b" == [ "a", "b" ] = by refl
`,
    "src/Main.felm": worker(String.raw`greet '\\' "Elm" :: names "a:b"`, "import Greet exposing (..)", "List String"),
  });
  const { proof } = verify(app, file, "--erase=Greet.elm");
  assert.deepEqual(proof.modules[0].logical, []);
  const runtime = fs.readFileSync(path.join(app.dir, "Greet.elm"), "utf8");
  assert.match(runtime, /String\.cons/);
  assert.doesNotMatch(runtime, /formelm\/standard|theorem/);
  assert.deepEqual(await app.output("src/Main.felm"), ["\\?--\"😀Elm'\n", "a", "b"]);
});

test("a quoted question mark, semicolon and comment stay inside a tactic", t => {
  const file = "src/Quoted.felm";
  const source = String.raw`module Quoted exposing (..)


theorem text : "?;--{-" == "?;--{-"
text =
    by
        exact (Refl String "?;--{-")
`;
  const app = project(t, { [file]: source });
  verify(app, file);
  app.write(file, source.replace('exact (Refl String "?;--{-")', "?goal"));
  assert.match(JSON.stringify(app.verify(file)), /goal/);
});

for (const [name, statement, reason] of [
  ["a broken escape", String.raw`"\q" == ""`, /escape|literal|term|parse/i],
  ["a surrogate", String.raw`'\u{D800}' == 'a'`, /surrogate|scalar|character/i],
  ["an empty separator", 'String.split "" "a" == [ "a" ]', /separator|scalar|character/i],
  ["a compound separator", 'String.split "::" "a" == [ "a" ]', /separator|scalar|character/i],
  ["a variable separator", '(s : String) -> String.split s "" == []', /separator|scalar|character/i],
  ["a code point count posing as a UTF-16 length", 'String.length "😀" == 1', /refl/],
]) {
  test("reject " + name, t => {
    const file = "src/Invalid.felm";
    const app = project(t, { [file]: "module Invalid exposing (..)\n\ntheorem bad : " + statement + " = by refl\n" });
    assert.match(JSON.stringify(app.verify(file)), reason);
  });
}

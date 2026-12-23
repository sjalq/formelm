"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const fs = require("node:fs");
const path = require("node:path");
const project = require("./Project");
const { worker } = project;

const { audit } = require("../../scripts/formelm-replay");

const positions = `module Positions exposing (..)

import List as L


parse : String -> Maybe Int
parse token =
    if String.length token <= 15 then
        String.toInt token

    else
        Nothing


triple : Int -> Int
triple n =
    if n >= -1000 && n <= 1000 then
        n * 3

    else
        0


middle : Int -> Int -> List ( Int, Int )
middle low high =
    L.range low high
        |> L.indexedMap Tuple.pair
        |> L.drop 1
        |> L.take 2
`;

const proof = `module Verified exposing (..)

import Positions exposing (..)


theorem indexed : middle (-2) 2 == [ ( 1, -1 ), ( 2, 0 ) ] = by refl

theorem empty : List.length (middle 2 (-1)) == 0 = by refl

theorem positive : parse "+77" == Just 77 = by refl

theorem negative : parse "-99" == Just (-99) = by refl

theorem missing : parse "+" == Nothing = by refl

theorem digit : Char.isDigit '0' == True = by refl

theorem skip : Char.isDigit '𝟜' == False = by refl

theorem product : triple (-1000) == -3000 = by refl

theorem past : triple 1001 == 0 = by refl

theorem arithmetic : 1 + 2 * 3 - 4 == 3 = by refl
`;

test("ordinary Elm positions, decimal parsing and guarded multiplication agree with their proofs", async t => {
  const app = project(t, {
    "src/Positions.elm": positions,
    "src/Verified.felm": proof,
    "src/Main.elm": worker(`[ middle -2 2 == [ ( 1, -1 ), ( 2, 0 ) ]
          , List.length (middle 2 -1) == 0
          , parse "+77" == Just 77
          , parse "-99" == Just -99
          , parse "+" == Nothing
          , Char.isDigit '0'
          , not (Char.isDigit '𝟜')
          , triple -1000 == -3000
          , triple 1001 == 0
          , 1 + 2 * 3 - 4 == 3
          ]`, "import Positions exposing (..)"),
  });
  const { proof: cert } = app.certificate("src/Verified.felm");
  assert.equal(cert.modules.at(-1).theorems.length, 10);
  assert.deepEqual(await app.output(), Array(10).fill(true));
  app.write("src/Positions.elm", positions.replace("L.drop 1", "L.drop 2"));
  assert.match(JSON.stringify(app.verify("src/Verified.felm")), /indexed/);
});

for (const [name, problem] of [["parse", /Decimal input/], ["triple", /outside the exact Elm range/]]) {
  test("replay checks the guard on " + name + " independently", t => {
    const file = "src/Positions.elm";
    const { proof: cert } = project(t, { [file]: positions }).certificate(file);
    const guard = cert.declarations.find(d => d[1].endsWith(":Positions:value:" + name))[3][3];
    assert.equal(guard[0], "rec");
    guard[7] = "True";
    assert.throws(() => audit(cert), problem);
  });
}

for (const [description, type, body] of [
  ["missing length guard", "String -> Maybe Int", "String.toInt"],
  ["length guard on another value", "String -> String -> Maybe Int",
    "\\x y -> if String.length x <= 6 then String.toInt y else Nothing"],
  ["weak length guard", "String -> Maybe Int", "\\s -> if String.length s <= 16 then String.toInt s else Nothing"],
  ["unbounded parsing callback", "List String -> List Int", "List.filterMap String.toInt"],
  ["overlong literal", "Maybe Int", 'String.toInt "9007199254740992"'],
  ["unbounded multiplication", "Int -> Int", "\\n -> n * -3"],
  ["one-sided guard", "Int -> Int", "\\n -> if n <= 40 then n * -3 else n"],
  ["product as a callback", "Int -> Int", "(*) 2"],
]) {
  test("strict checking rejects " + description, t => {
    const file = "src/Risky.elm";
    const app = project(t, { [file]: "module Risky exposing (..)\n\nvalue : " + type + "\nvalue =\n    " + body + "\n" });
    const errors = app.verify(file, "--certificate=bad.json");
    assert.match(JSON.stringify(errors), /String.toInt|integer multiplication|exact Elm range/i);
    assert.ok(!fs.existsSync(path.join(app.dir, "bad.json")));
  });
}

test("a larger reduction budget reaches final conversion as well as the tactic", t => {
  const file = "src/Decimal.felm";
  const app = project(t, { [file]: `module Decimal exposing (..)

theorem digits : String.fromInt 12345678901234 == "12345678901234" = by refl
` });
  assert.match(JSON.stringify(app.verify(file, "--proof-fuel=500000")), /exhausted its budget/);
  app.certificate(file, "--proof-fuel=2000000");
});

"use strict";

const assert = require("node:assert/strict");
const test = require("node:test");
const fs = require("node:fs");
const path = require("node:path");
const project = require("./Project");
const { worker } = project;

const locals = `module Locals exposing (..)


last : a -> List a -> a
last fallback xs =
    let
        find more =
            case more of
                [] ->
                    fallback

                [ x ] ->
                    x

                _ :: rest ->
                    find rest
    in
    find xs


keep : Bool -> List a -> List a
keep test xs =
    let
        run ys acc =
            case ys of
                [] ->
                    acc

                item :: more ->
                    run more (if test then item :: acc else acc)
    in
    run xs []


pick : ( a, ( b, c ) ) -> ( c, a )
pick triple =
    let
        ( first, ( _, lastValue ) ) =
            triple
    in
    ( lastValue, first )


useTwice : Bool -> ( Bool, String )
useTwice b =
    let
        select : a -> a -> a
        select x y =
            if b then
                x

            else
                y
    in
    ( select True False, select "x" "y" )


theorem used : last False [ False, True ] == True = by refl


theorem none : last True [] == True = by refl


theorem reversed : keep True [ False, True ] == [ True, False ] = by refl


theorem nested : pick ( False, ( False, True ) ) == ( True, False ) = by refl


theorem general : useTwice False == ( False, "y" ) = by refl
`;

test("checked local functions capture values and instantiate their own parameters at each use", async t => {
  const file = "src/Locals.felm";
  const app = project(t, {
    [file]: locals,
    "src/Main.felm": worker(
      "[ last True [], last False [ False, True ], Tuple.first (useTwice False), Tuple.first (pick ( False, ( True, True ) )) ] ++ keep True [ False, True ]",
      "import Locals exposing (..)"
    ),
  });
  const { proof } = app.certificate(file);
  assert.equal(proof.modules[0].theorems.length, 5);
  assert.deepEqual(await app.output("src/Main.felm"), [true, true, false, true, true, false]);
  app.write(file, locals.replace("if b then", "if not b then"));
  assert.match(JSON.stringify(app.verify(file)), /general/);
});

for (const [name, call] of [
  ["the whole argument", "find more"],
  ["the captured outer list", "find xs"],
  ["a reconstructed list", "find (fallback :: rest)"],
  ["an indirect call", "(identity find) rest"],
]) {
  test("a recursive helper rejects " + name, t => {
    const file = "src/Locals.elm";
    const app = project(t, { [file]: locals.split("theorem")[0].replace("find rest", call) });
    assert.match(JSON.stringify(app.verify(file)), /non-structural recursion|unbound local/);
  });
}

const compare = `module Structural exposing (..)


type Tree a
    = Tip a
    | Fork (Tree a) (Tree a)


type alias Entry =
    { valid : Bool, name : String }


same : Tree String -> Tree String -> Bool
same x y =
    x == y


match : List (Maybe Entry) -> List (Maybe Entry) -> Bool
match xs ys =
    xs == ys


contains : List (List String) -> Bool
contains x =
    List.member [ "one" ] x


twice : List (List Bool) -> List (List Bool) -> Bool
twice =
    (==)


theorem tip : same (Tip "x") (Tip "x") == True = by refl


theorem fork :
    same (Fork (Tip "a") (Tip "b")) (Fork (Tip "a") (Tip "c")) == False
fork =
    by refl


theorem shape :
    same (Fork (Tip "a") (Tip "b")) (Tip "b") == False
shape =
    by refl


theorem entries :
    match [ Just (Entry True "xx"), Nothing ] [ Just (Entry False "xx"), Nothing ] == False
entries =
    by refl


theorem found : contains [ [ "two" ], [ "one" ] ] == True = by refl


theorem twiceMatch : twice [ [ True ] ] [ [ False ] ] == False = by refl


theorem present : List.member "x" [ "a", "x" ] == True = by refl`;

test("constructor equality handles two recursive fields, aliases, lists and erased parameters", async t => {
  const file = "src/Structural.felm";
  const app = project(t, {
    [file]: compare,
    "src/Main.felm": worker(
      '[ same (Fork (Tip "a") (Tip "b")) (Fork (Tip "a") (Tip "c")), match [ Just (Entry True "x") ] [ Just (Entry True "x") ], contains [ [ "one" ] ], twice [ [ True ] ] [ [ False ] ] ]',
      "import Structural exposing (..)"
    ),
  });
  const { proof } = app.certificate(file);
  assert.equal(proof.modules[0].theorems.length, 7);
  assert.deepEqual(await app.output("src/Main.felm"), [false, true, true, false]);
  app.write(file, compare.replace('same x y =\n    x == y', 'same x y =\n    x == x'));
  assert.match(JSON.stringify(app.verify(file)), /fork/);
});

test("plain type parameters stay explicit when provided and ambiguous record values stay values", t => {
  const file = "src/Boxes.felm";
  const app = project(t, {
    [file]: `module Boxes exposing (..)


type alias Box a =
    { value : a }


theorem boxes :
    Just (Box True) == Just (Box Bool) (Box True)
boxes =
    by refl
`,
  });
  app.certificate(file);
});

test("a function hidden in a data constructor prevents structural equality", t => {
  const file = "src/Secret.elm";
  const app = project(t, {
    [file]: `module Secret exposing (..)


type Secret
    = Hidden (Bool -> Bool)
    | Plain Bool


compare : Secret -> Secret -> Bool
compare x y =
    x == y
`,
  });
  assert.match(JSON.stringify(app.verify(file)), /ordinary fields|function|equality/i);
});

const predicates = `module Checked exposing (..)


greeting : (name : String) -> String
greeting value =
    if value == "" then
        "Hello"

    else
        "Hi " ++ value


unlike : (x : Char) -> Char -> Bool
unlike x y =
    x /= y


same : (x : List Bool) -> List Bool -> Bool
same x y =
    x == y


seen : (s : String) -> List String -> Bool
seen s names =
    List.member s names


theorem hello : greeting "" == "Hello" = by refl


theorem diff : unlike 'x' 'y' == True = by refl


theorem keep : same [ True ] [ True ] == True = by refl


theorem finds : seen "a" [ "a", "b" ] == True = by refl`;

test("the projection recovers checked equality and leaves a distinct case expression alone", async t => {
  const file = "src/Checked.felm";
  const app = project(t, {
    [file]: predicates + `


different : (x : Bool) -> Bool -> Bool
different x y =
    case x of
        False ->
            not y

        True ->
            False
`,
    "src/Main.felm": worker(
      '[ greeting "" == "Hello", unlike \'x\' \'y\', same [ True ] [ False ], seen "b" [ "a", "b" ], different True True ]',
      "import Checked exposing (..)"
    ),
  });
  const { proof } = app.certificate(file, "--erase=Checked.elm");
  assert.deepEqual(proof.modules[0].logical, []);
  const runtime = fs.readFileSync(path.join(app.dir, "Checked.elm"), "utf8");
  assert.match(runtime, /if name == "" then/);
  assert.match(runtime, /same x y =\s+x == y/);
  assert.match(runtime, /x \/= y/);
  assert.match(runtime, /List\.member s names/);
  assert.deepEqual(await app.output("src/Main.felm"), [true, true, false, true, false]);
});

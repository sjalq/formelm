<p align="center">
  <img src="assets/formelm-logo.svg" alt="FormElm Logo" width="112" height="112" />
</p>

# FormElm (built on Eco)

**FormElm** extends the [Eco](https://eco-lang.org/) Elm compiler with a dependent type-theory proof kernel (QTT `0`/`1`/`ω`, indexed GADTs, `Prop` proof irrelevance, dedicated Quotients, tactics, and refinement contracts) while keeping **ordinary `.elm` files 100% untouched**.

All proofs, refinements, linear definitions, and indexed GADTs live in companion **`.felm`** modules that import ordinary `.elm` modules one-way (`.felm -> .elm`). Proofs are erased before runtime compilation. Use ordinary Elm tools on the `.elm` files.

---

## Quick Start

Pass the companion to `verify`. FormElm follows its local imports using the project’s `elm.json`.

```bash
# Check all reviewed compiler obligations during the build
cmake --build build --target guida

# Inspect one suite and save its checked core declarations
eco verify compiler/proofs/UniverseProofs.felm \
    --strict --report=evidence --certificate=universe.json

# Replay every derivation independently of the compiler
node compiler/scripts/formelm-replay.js universe.json

# Set the tactic reduction budget for this invocation
eco verify compiler/proofs/UniverseProofs.felm --strict --proof-fuel=40000

# Verify the Multiverse 80/20 security & MITI showcase (19 theorems, 0 axioms)
cd examples/formelm/multiverse-verified
eco verify src/VerifiedMultiverse.felm
eco make src/VerifiedMultiverse.felm --output=dist/multiverse.js

# Verify the persistent two-list FIFO Queue + Vec GADT showcase (11 theorems and a checked contract)
cd ../verified-queue-app
eco verify src/VerifiedQueue.felm
eco make src/VerifiedQueue.felm --output=dist/app.js
```

Use `--strict` to reject uncertified declarations in the local dependency
graph and uses of the quotient assumption. A package interface makes an
import available to Elm. A theorem still needs the checked implementation
of a function it uses. Independent replay supports direct
recursive fields and rejects quotient terms and partial coverage. Add
`--report=json` to the replay command for checked signatures and dependencies.
The default reduction budget is 500000. A smaller `--proof-fuel` limits
tactics. A larger value also pays for conversion of the generated proof.
Running out of fuel fails the check.
The default `verify` command allows partial coverage
and lists any uncertified declarations. Use `--report=evidence` to inspect
the checked statements and coverage or `--report=json` for editor diagnostics.

```bash
eco verify src/VerifiedQueue.felm --report=json
```

---

Use `--project=../app` for a companion outside its project.
`--kernel-package`, `--local-package` and `--builddir` work as in `make`.
For an offline proof with no project, `--standalone` searches beside
the named inputs and uses a small built-in set of core interfaces.
A `.felm` module can import another companion and expose its theorems.
Computational equations with Elm representations can run in that same
module or in another companion. Ordinary Elm imports only Elm. Use
`--erase=out/Vectors.elm` to export an ordinary Elm module, or keep
shared implementations in a `.elm` file and import them in a companion.
A local `Foo.Proofs` companion importing `Foo` can refer to
`Foo.privateHelper` in its theorems.

`make` rechecks the local implementations each time it builds a companion
and compiles the verified snapshot without reusing cached Elm bodies.
Ordinary Elm builds keep their incremental cache.

## Write a companion

Put the extra information in the signature. The equation can read like Elm.

```elm
keep : (1 x : a) -> a
keep x =
    x


theorem keepsValue : (b : Bool) -> keep b == b
keepsValue b =
    by refl
```

The compiler checks that `x` is used once. The type parameter `a` is erased.
For an indexed type like `Vec a n`, the compiler can also infer the
length parameter. A recursive equation with the signature
`map : (a -> b) -> Vec a n -> Vec b n` promises to preserve length.
A `head : Vec a (Succ n) -> a` equation can match just `VCons`.
The exported Elm function takes a pair so that even an ordinary caller
must supply a first element.
Explicit `def` and direct proof terms still work. See the
[syntax examples](docs/formelm-syntax-todo.md) and
[verified queue](examples/formelm/verified-queue-app/src/VerifiedQueue.felm).

An imported signature can require evidence from each caller.

```elm
Queue.peek0 : (q : Queue Nat) -> Nat
    requires pop q /= Nothing


theorem peekSingleton : (x : Nat) -> peek0 (push x empty) == x
peekSingleton x =
    by refl
```

The signature must match the checked implementation. A precondition says
when callers can use it. A theorem says what the implementation does.
The compiler checks all calls in the local graph reached from the inputs,
including calls in `Queue.elm`. Include other clients as inputs to check
them too. Compiling an Elm client on its own leaves it unchanged.

### Lists and results

Use pipelines, lambdas, and `++` in companion proofs. This is a checked
law from [SequenceProofs](compiler/proofs/SequenceProofs.felm), where
`reverseTwice` proves the general case by induction over a list.

```elm
theorem elmRoundTrip :
    (xs : List a)
    -> (xs |> List.reverse |> List.reverse) == xs
elmRoundTrip xs =
    by exact (reverseTwice xs)
```

The checked library includes `List.map`, `List.filterMap`, both folds,
`List.length`, `List.range`, `List.take`, `List.drop`, `List.indexedMap`,
`Maybe.map`, `Result.andThen`, and the other operations in
[Sequence](compiler/src/FormElm/Sequence.elm). See
[the mapping to elm/core](compiler/src/FormElm/Interfaces.elm) for their Elm names.

A local `let` can destructure a tuple or record and define a recursive
helper. A recursive call must consume a direct subterm such as the tail
of the matched list. A helper can capture outer variables and have its
own type parameters.

Use `==`, `/=` and `List.member` to test concrete data. The checker
derives Boolean equality from the constructors and rejects comparisons
that could reach a function field. In a theorem, `==` still states a
proposition. No equality instance or new declaration is required.

### Strings and characters

Use Elm literals, patterns and `String` functions in both modules. To
reason about the letters of a string, open it once with `destruct`.

```elm
theorem elmRoundTrip :
    (s : String)
    -> (s |> String.toList |> String.fromList) == s
elmRoundTrip s =
    by
        destruct s as letters
        refl
```

`String.toList "😀"` gives one character. `String.length "😀"` counts
two UTF-16 units. The checked subset models Unicode scalar values and
supports `String.split` with a one-character literal separator.
[TextProofs](compiler/proofs/TextProofs.felm) also covers concatenation,
reversal and decimal rendering.

For executable `String.toInt`, show that the input has at most 15 UTF-16
units. This keeps every decimal step within the exact integer range. An Elm
guard suffices, as in [Levels](compiler/src/FormElm/Levels.elm).

```elm
parseLevel : String -> Maybe Int
parseLevel token =
    if String.length token <= 6 then
        String.toInt token

    else
        Nothing
```

[CountProofs](compiler/proofs/CountProofs.felm) connects the checked
arithmetic to list positions, decimal parsing and multiplication.

### Integer arithmetic

Use Elm integers in ordinary implementations and companion proofs. For
example, this function can live in `Counter.elm`.

```elm
towardZero : Int -> Int
towardZero n =
    if n < 0 then
        n + 1

    else if n > 0 then
        n - 1

    else
        0
```

Import it in a companion.

```elm
module Counter.Proofs exposing (..)

import Counter exposing (towardZero)


theorem negativeStep : towardZero (-2) == -1
negativeStep =
    by refl
```

The proof model uses signed binary integers. Executable inputs, results
and intermediate sums, differences or products must fit between -9007199254740991
and 9007199254740991. Branches and local bindings can establish bounds.
For example, an unrestricted `n + 1` could overflow. Strict verification
rejects it in ordinary Elm. A dependent definition with that body
can still be used in mathematics and appears under `proofOnly` in
`--report=evidence`. The range check is conservative. It can reject a
safe program when the bounds do not follow from the comparisons it sees.

## Core Architecture

- **Trusted Kernel (`compiler/src/FormElm/Kernel.elm` + `compiler/src/FormElm/CoreRules.elm`)**:
  Opaque `VerifiedEnv`, fixed non-cumulative universe hierarchy (`Prop`, `Type 0`, `Type 1`, ...), strict positivity + uniform recursive parameters, QTT `0` erasure + `1` linearity, `Prop` proof irrelevance, opaque effect families (`Cmd`, `Sub`, `Program`, `Html`, `JsonValue`) with zero recursors, dedicated Quotient primitives with transitive axiom tracking, and checked zero-axiom stdlib (`wfNatRec`, `leNatTrans`, `addNatZeroRight`, `addNatSuccRight`, Bool laws).
- **Checked Elm Bridge (`compiler/src/FormElm/Bridge.elm`)**:
  Lifts Eco's typed canonical Elm AST (`Can.Module` + `annotations` + `PostSolve.nodeTypes`) into primitive checked recursors (`K.Rec`), supporting ADTs, closed records/updates/accessors, total ordered pattern-matrix compilation, structural `(==)`/`(/=)`, `(|>)`/`(<|)`/`(<<)`/`(>>)`, lambdas, local `let` functions, and 2/3-tuples.
- **Proof-Producing Tactics (`compiler/src/FormElm/Tactic.elm`)**:
  `intro`, `refl`, `simp [lemmas]`, `exact`, `apply`, `rewrite` / `rewrite <-`, `induction`, `cases` (including wildcard `case _ ->`), `split`, `left`, `right`, `destruct`, `contradiction`, `omega` (certified `Nat` arithmetic), `decide` (bounded finite-domain solver), `discriminate`, `injection`, `cong`, `generalize`, and `?hole` interactive goal inspection.
- **Elm-Pretty Diagnostics (`compiler/src/FormElm/Report.elm`)**:
  Renders parse, proof, tactic, hole, kernel, totality, and refinement diagnostics via Eco's `Compiler.Reporting.Doc` with colored header bars, source snippets, underlines, and friendly hints.
- **Zed Extension (`zed-formelm/`)**:
  Tree-sitter `.felm` syntax highlighting (extending `tree-sitter-elm`) plus a stdio Node LSP server (`zed-formelm/lsp/formelm-lsp.js`) wrapping `eco verify --report=json`.

---

## Self-Verification & Examples

| Suite / Example | Files | Verified Claims |
|---|---|---|
| **Compiler rules** | [Obligations](compiler/proofs/obligations.json), [plan and trust boundary](plans/formelm-self-verification.md) | Checked laws about core helpers, indexed types and linear definitions. Kernel correctness and end-to-end compilation remain open. |
| **Multiverse 80/20 Showcase** | `examples/formelm/multiverse-verified/` | 19 theorems proving delegation ceilings, fail-closed `ModelAccess` policy, staged-before-publish transaction MITI, B19 blocking-holes gate, and natural-number rank lemmas |
| **Verified FIFO Queue** | `examples/formelm/verified-queue-app/` | 11 theorems, `Vec` GADT and a `Queue.peek0` contract, 0 axioms |

---

## Upstream Eco Lineage

FormElm is forked from [eco-lang/eco-compiler](https://github.com/eco-lang/eco-compiler) by Rupert Smith (which itself builds on Guida and Evan Czaplicki's Elm compiler) and preserves Eco's native MLIR/LLVM, JavaScript, and JVM backends, `THEORY.md` invariants, and 0-folder-cycle layering. See [THEORY.md](THEORY.md) and [docs/getting-started.md](docs/getting-started.md) for Eco build and backend details.

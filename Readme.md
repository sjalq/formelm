<p align="center">
  <img src="assets/formelm-logo.svg" alt="FormElm Logo" width="112" height="112" />
</p>

# FormElm (built on Eco)

**FormElm** extends the [Eco](https://eco-lang.org/) Elm compiler with a standalone, zero-axiom dependent type-theory proof kernel (QTT `0`/`1`/`ω`, indexed GADTs, `Prop` proof irrelevance, dedicated Quotients, tactics, and refinement contracts) while keeping **ordinary `.elm` files 100% untouched**.

All proofs, refinements, linear definitions, and indexed GADTs live in companion **`.felm`** modules that import ordinary `.elm` modules one-way (`.felm -> .elm`). Every proof erases to **0 bytes** in compiled JavaScript/native output, so `elm-format`, `elm-review`, Elm LSPs, and Eco's native/JS/JVM backends continue to work unchanged on `.elm`.

---

## Quick Start

Verify a pure `.elm` module and its companion `.felm` proof suite:

```bash
# Verify FormElm's own self-verified kernel rules (59 theorems, 3 indexed GADTs, 2 linear defs, 0 axioms)
eco verify compiler/src/FormElm/CoreRules.elm compiler/proofs/UniverseProofs.felm
eco verify compiler/src/FormElm/CoreRules.elm compiler/proofs/QttSoundnessProofs.felm
eco verify compiler/src/FormElm/CoreRules.elm compiler/proofs/ScopedTermGadtProofs.felm
eco verify compiler/src/FormElm/CoreRules.elm compiler/proofs/PositivityProofs.felm

# Verify the Multiverse 80/20 security & MITI showcase (19 theorems, 0 axioms)
cd examples/formelm/multiverse-verified
eco verify src/MultiverseCore.elm src/VerifiedMultiverse.felm
eco make src/VerifiedMultiverse.felm --output=dist/multiverse.js

# Verify the persistent two-list FIFO Queue + Vec GADT showcase (9 theorems + refine)
cd examples/formelm/verified-queue-app
eco verify src/Queue.elm src/VerifiedQueue.felm
eco make src/VerifiedQueue.felm --output=dist/app.js
```

For editors and LSPs, pass `--report=json`:

```bash
eco verify src/MultiverseCore.elm src/VerifiedMultiverse.felm --report=json
```

---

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
| **FormElm Self-Verification** | `compiler/src/FormElm/CoreRules.elm`, `compiler/proofs/*.felm` | 59 theorems + 3 indexed GADTs (`Fin`, `ScopedTerm`, `Vec`) + 2 linear `def`s proving live kernel rules (`imax`, `uLeq`, `natMax`, `canUseVar`, `argCheckMode`, `combineSeq`, `combineBranch`, `dischargeLin`, `allowLargeElimRule`, `shiftIdx`, `ctxLookup`, `composePolarity`), 0 axioms |
| **Multiverse 80/20 Showcase** | `examples/formelm/multiverse-verified/` | 19 theorems proving delegation ceilings, fail-closed `ModelAccess` policy, staged-before-publish transaction MITI, B19 blocking-holes gate, and DAG rank acyclicity, 0 axioms |
| **Verified FIFO Queue** | `examples/formelm/verified-queue-app/` | 9 theorems + `Vec` GADT + `refine peek0` call-site contract, 0 axioms |

---

## Upstream Eco Lineage

FormElm is forked from [eco-lang/eco-compiler](https://github.com/eco-lang/eco-compiler) by Rupert Smith (which itself builds on Guida and Evan Czaplicki's Elm compiler) and preserves Eco's native MLIR/LLVM, JavaScript, and JVM backends, `THEORY.md` invariants, and 0-folder-cycle layering. See [THEORY.md](THEORY.md) and [docs/getting-started.md](docs/getting-started.md) for Eco build and backend details.

# TODO for the main agent: simplify FormElm syntax

Improve on this proposal while preserving every existing capability. Aim for
syntax an Elm developer can read on first sight. Treat two new keywords as a
design hypothesis. Keep an explicit keyword wherever it prevents ambiguity
or makes a guarantee easier to understand.

- [ ] Keep `theorem` and `by` for claims and tactic proofs. Preserve direct proof terms.
- [ ] Explore ordinary Elm equations for dependent `def` declarations. Let the
  signature specify which arguments are linear or erased.
- [ ] Explore automatic totality checking for definitions used in proofs.
  Preserve the ability to demand totality even when no proof uses a function.
- [ ] Explore stronger signatures for imported Elm functions in companion
  files. Make the precondition explicit, prove the implementation meets the
  contract and check callers. Reject ambiguous names and unproved assumptions.

For example, could both forms below express the same checked linear identity?

```elm
def identity : (1 x : Bool) -> Bool = \(1 x : Bool) -> x
```

```elm
identity : (1 x : Bool) -> Bool
identity x =
    x
```

## Acceptance checks

- [ ] Leave ordinary `.elm` syntax, tooling and runtime behaviour unchanged.
  Existing `.felm` files must keep working, including indexed GADTs, dependent
  types, linearity, erasure, refinements, tactics and proof holes.
- [ ] Compare old and proposed forms using the compiler proofs, queue and
  Multiverse examples. Check equivalent elaboration, proof obligations and
  erased output. Keep negative tests for dropped or duplicated linear values,
  invalid vector lengths, nontermination and calls that violate a contract.
- [ ] Update diagnostics and editor support alongside any accepted syntax.
  Record which alternatives were rejected and why.

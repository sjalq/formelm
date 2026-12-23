# Elm equations in FormElm

Improve on this proposal while preserving every existing capability. Aim for
syntax an Elm developer can read on first sight. Treat two new keywords as a
design hypothesis. Keep an explicit keyword wherever it prevents ambiguity
or makes a guarantee easier to understand.

- [x] Keep `theorem` and `by` for claims and tactic proofs. Preserve direct proof terms.
- [x] Explore ordinary Elm equations for dependent `def` declarations. Let the
  signature specify which arguments are linear or erased.
- [x] Explore automatic totality checking for definitions used in proofs.
  Preserve the ability to demand totality even when no proof uses a function.
- [ ] Explore stronger signatures for imported Elm functions in companion
  files. Make the precondition explicit, prove the implementation meets the
  contract and check callers. Reject ambiguous names and unproved assumptions.

These two forms produce the same checked linear identity.

```elm
def identity : (1 x : Bool) -> Bool = \(1 x : Bool) -> x
```

```elm
identity : (1 x : Bool) -> Bool
identity x =
    x
```

## What the compiler accepts

An ordinary Elm signature stays ordinary. A named binder such as
`(1 x : Bool)` in a companion signature opts the equation into dependent
checking. The 1 means the body must use its argument exactly once. A 0
marks an argument that disappears at runtime. Put quantities only in the
signature. A name in the equation can differ from its name in the signature.

```elm
keep : (0 a : Type) -> (1 x : a) -> a
keep value =
    value


theorem keepsTrue : keep True == True =
    by refl


theorem keepsValue : (b : Bool) -> keep b == b
keepsValue b =
    Refl Bool b
```

An equation may bind all parameters, or omit the leading erased parameters
when it names all remaining arguments. A lambda such as `\x -> x` uses the
same rule for the expected argument type. A theorem equation introduces its
arguments for a direct term or a `by` block. The original single declaration
with `=` is still convenient for a short theorem or for a proof that needs
to choose when to introduce a variable.

Keep `theorem` to distinguish a claim from executable Elm. Keep `by` to
distinguish a tactic script from a term. Requiring `def` and repeating every
quantity on a lambda added no information. Inferring dependent syntax from a
name such as `Type`, a record field or a comment would change valid Elm.
An unused declaration can still demand termination with `total`. A proof
already requires checked definitions for everything it uses.

## Acceptance checks

- [x] Leave ordinary `.elm` syntax, tooling and runtime behaviour unchanged.
  Existing `.felm` files must keep working, including indexed GADTs, dependent
  types, linearity, erasure, refinements, tactics and proof holes.
- [ ] Compare old and proposed forms using the compiler proofs, queue and
  Multiverse examples. Check equivalent elaboration, proof obligations and
  erased output. Keep negative tests for dropped or duplicated linear values,
  invalid vector lengths, nontermination and calls that violate a contract.
- [x] Update diagnostics and editor support alongside any accepted syntax.
  Record which alternatives were rejected and why.

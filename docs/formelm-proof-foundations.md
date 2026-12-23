# Prove more of FormElm in FormElm

Build the six capabilities below, then use them to prove **at least two
new, substantive theorems about the compiler's own implementation**.
Finish by checking those proofs in the compiler build and replaying them
independently. The examples below are design targets. Turn them into
checked fixtures as you implement each feature.

Use Rupert Smith's [Elm Exactly specification](https://elm-test-suite.netlify.app/standard/)
and [mechanisation](https://github.com/eco-lang/elm-test-suite/tree/740bcf6a8051a2aa939345391109b51eeab27400/definition/mechanisation/standard-elm-mech)
as external references. Aim to write fresh FormElm proofs of the same
claims. Record any changes to hypotheses or conclusions. A Lean importer
and a port of Mathlib are outside this task.

Read the [self-verification plan](../plans/formelm-self-verification.md)
and [companion syntax guide](formelm-syntax-todo.md) first. Check what
has landed since this brief was written. Extend the production paths and
reuse existing evidence.

## The design constraint

**Write ordinary Elm whenever it says everything the checker needs.**
Keep ordinary `.elm` parsing, type inference, imports and execution intact.
Allow a separate `.felm` companion to prove the actual imported implementation.
Keep mixed and standalone `.felm` modules working. Preserve indexed GADTs,
quantities, erasure, contracts, explicit proof terms, tactics and holes.

Aim for zero new reserved words. Let the compiler infer information it can
check. When inference fails, show the missing fact, its local context and
the smallest way to supply it. Give tools the same information in structured
diagnostics. Never let a failed inference silently weaken a claim.

## 1. Mutually inductive types

Use the same declarations an Elm programmer would write today.

```elm
type Expr
    = Literal Bool
    | Block (List Statement)


type Statement
    = Return Expr
    | Branch Expr (List Statement)
```

Discover the group from references. Keep the module import graph acyclic.
Check all headers together, then check uniform parameters, constructor
indices, universe bounds and strict positivity across the entire group.
Support recursion through established positive containers such as `List`.
Prove the container's positivity before relying on it.

Derive joint induction with a motive per family and hypotheses for nested
children. Keep `cases` and `induction` as the entry points. Infer companion
motives from related theorem signatures where possible. Reject an indirect
negative occurrence, even through an alias. The kernel and replay checker
must accept or reject the whole group atomically.

## 2. Mutually recursive functions

Use the compiler's existing dependency groups. No grouping delimiters,
forward declarations or special recursive call syntax.

```elm
even : Nat -> Bool
even n =
    case n of
        Zero ->
            True

        Succ previous ->
            odd previous


odd : Nat -> Bool
odd n =
    case n of
        Zero ->
            False

        Succ previous ->
            even previous
```

Check the group as one terminating computation. Allow a call that keeps
the same measure when every complete cycle decreases. Include local
helpers, partially applied references and higher-order callbacks in the
analysis. Reject any escape whose termination cannot be justified.
Generate checked unfolding equations. An unchecked cycle must never
become a proof by referring to itself.

## 3. General termination proofs

Try direct structural descent first, then infer a shared natural measure
or a lexicographic tuple. A merge may consume either input. Its author
should usually write only the ordinary `merge` implementation.

If inference needs help, let the author define a normal Elm function.
Here `ctxDepth` and `natAdd` come from `FormElm.CoreRules`.

```elm
remaining : List a -> List b -> Nat
remaining left right =
    natAdd (ctxDepth left) (ctxDepth right)
```

Prefer a checked library combinator taking the measure and decrease proofs.
If attaching a measure to an existing Elm definition needs syntax, try this
single contextual line in its companion, reusing `total`.

```elm
total Merge.merge
    by remaining
```

This is the proposed fallback for an imported function. Keep existing
`total` signatures valid. The measure is a hint. Generate a strict-decrease
goal at each required call site with its path facts. Discharge easy cases
automatically and allow ordinary named lemmas for the rest. Support
well-founded relations with explicit evidence when a natural measure is
insufficient. Reuse the checked natural recursor where applicable.
Reject a constant measure on a cycle and an unproved decrease.

## 4. Structural equality

Keep the existing equality spelling. Let the expected type distinguish
an executable Boolean test from a proposition.

```elm
same : Expr -> Expr -> Bool
same left right =
    left == right


theorem sameReflexive : (e : Expr) -> same e e == True
```

Extend the existing equality derivation to mutual and nested data.
Prove that the generated test returns `True` exactly when the represented
values are equal, for each supported domain. Check agreement with Elm
execution. Reject unsupported fields, including functions, even inside
rare constructors. Keep floating-point comparisons separate wherever
reflexivity fails. No user-written instances or deriving clauses.

## 5. Scalable proof by computation

Keep the ordinary proof language. Let the checker decide how to share work.

```elm
theorem threeIsOdd : odd (Succ (Succ (Succ Zero))) == True
threeIsOdd =
    by decide
```

Reuse checked declarations and shared subterms. Avoid evaluating unused
branches and recomputing unchanged dependencies. Stream or partition large
certificates when useful. Bind cached results to the statement, transitive
dependencies, assumptions and checker semantics, including universe
instantiations and the local context of open terms.

Benchmark cold and incremental verification plus independent replay on
real compiler proofs and a representative Elm Exactly derivation. Record
peak resident memory, elapsed time and certificate size with reproducible
commands. Compare the same obligations and trust assumptions. Corrupt a
certificate, change a dependency and exhaust fuel. None may yield success
from the affected evidence. Keep native evaluation outside the trusted
base unless its result can be independently checked.

## 6. Universe polymorphism

Infer levels in dependent signatures and theorems. Keep the common case
as short as ordinary polymorphism.

```elm
keep : (1 x : a) -> a
keep x =
    x


theorem keepValue : (x : a) -> keep x == x
keepValue x =
    by refl
```

The explicit spelling of the same signature should be available when
the level matters.

```elm
keep : (0 a : Type u) -> (1 x : a) -> a
```

Bind `u` implicitly in level positions. Preserve the current meanings of
bare `Type`, `Type 0` and `Prop`. Use `Type (u + 1)` and `Type (max u v)`
only when necessary. Keep level expressions decidable. Avoid a universe
declaration, explicit level arguments at ordinary call sites and any
runtime representation of levels.

Check symbolic levels, substitution, generalization and instantiation in
the kernel and independent replay. Preserve the existing product rule for
`Prop`. Cover equality, containers, constructors and recursors. Check a
single declaration at two distinct levels and an abstract level. Reject
cyclic level constraints, escaping variables, forged instantiations and
`Type u : Type u`. Specializing at a few concrete levels alone cannot
establish a universally quantified theorem.

## Prove the compiler with the result

After implementing the six features, add at least two new universal
theorems under `compiler/proofs/`. Import the production modules. Use
the new capabilities in the proofs and show which ones each proof
exercises. Aim for these two results.

1. **Substitution cancels weakening.** For every well-scoped core term
   `t`, valid cutoff `k` and well-scoped replacement `x`, prove
   `Kernel.substitute k [ x ] (Kernel.shiftAbove k 1 t) == t`.
   State the scope and machine-integer bounds needed for all intermediate
   operations. Cover binders, recursive branches, lists of subterms and
   quotients. Exercise joint induction or mutually recursive traversals
   where the real representation requires them.
2. **Universe normalization preserves meaning.** For every well-formed
   symbolic level expression and admissible assignment of its variables,
   prove that interpreting the production normalizer's result gives the
   same level as interpreting the original expression. Define the
   interpretation independently. Include successor, maximum and the
   product rule wherever the implementation represents it. Exercise this
   law through a real polymorphic compiler declaration.

If the implementation changes, choose equally strong production laws
and record why. A theorem about a model counts only with a checked
connection to the implementation. Examples, tests, reflexive identities
and counting existing theorems again cannot discharge these obligations.

## Finish and publish

- Add positive and negative tests for all six capabilities. Compare
  concise and explicit forms at the checked core and erased program.
  Compile and run the ordinary Elm and mixed companion examples.
- Add the new proof suites and reviewed statements to the existing
  compiler obligations and build gate. Require strict verification and
  independent replay with zero new assumptions. Mutate the implementation
  behind each new theorem in isolation and show the corresponding proof
  fails. Keep proof holes and stale artifacts out of successful builds.
- Run the Elm and CLI suites and the compiler bootstrap. Check the final
  fixed point. Report the exact claims proved, remaining trusted components
  and outstanding gaps against Elm Exactly.
- Commit and push each verified milestone. Keep the syntax guide and
  editor support in step with any syntax that survives implementation.

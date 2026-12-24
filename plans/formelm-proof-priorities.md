---
status: partial
remaining: "Prove kernel acceptance soundness and connect it to the supported Elm subset."
updated: 2026-12-24
---

# Prove the prover first

Prioritize one guarantee that every compiler and Multiverse proof can reuse.

> Whenever the production `checkTheorem env name claim proof` succeeds in a
> valid environment, the independent typing rules derive that proof of the
> claim in the original environment, and the resulting environment is valid.

Use this to order the [self-verification plan](formelm-self-verification.md)
and [proof foundations work](../docs/formelm-proof-foundations.md). Keep the
existing commitments. When choosing between features, prefer the one that
unblocks the next proof about the actual [kernel](../compiler/src/FormElm/Kernel.elm).

## Current dependency

The [registration proof](formelm-self-verification.md#theorem-storage-and-locally-checked-instances)
connects the production checks to the exact update and discharges the
theorem table, bounds storage, quotient mark and event laws. Generalize
the local equality pair to several checked levels without changing raw
freshness. Preserve the local context when transporting proof arguments.
Use the variable and global inference results to address further syntax
cases. Initial declarations, general typed comparison and the service
laws for an actual evaluation still need proofs.

## Initial milestones

At `77a83184`, the compiler checks mutually inductive declarations including
`Value`, `Neutral` and `Closure`. Joint induction over nested children and
termination for mutually recursive functions remain open. The plan reports
43 of 145 kernel declarations certified. That measures coverage. The main
measure of progress is which premises of the guarantee above have been proved.

Finish the induction and recursion support needed to prove this first law
against the imported production functions, for every well-scoped term,
valid cutoff and suitably scoped replacement within exact machine bounds.

```elm
substitute cutoff [ replacement ] (shiftAbove cutoff 1 term) == term
```

Cover nested recursor fields and binders. Check that a change to the binder
depth breaks the proof. Keep the planned universe interpretation law alongside
this work as a prerequisite for checking sorts.

## Seven priorities

1. **Binding and substitution.** Extend the cancellation law to weakening
   and typed substitution over whole terms. Relate indices, context entries
   and closure environments so a binder cannot capture a free variable.
2. **Evaluation and normalization.** Prove that successful evaluation and
   quotation preserve meaning under the specified substitution. Include
   open terms and stuck recursors. Fuel exhaustion must propagate as failure.
3. **Definitional equality.** Prove that every successful conversion implies
   equality under the independent rules. Cover proof irrelevance, dependent
   functions, quantities and indexed families. Track subject reduction and
   injectivity explicitly wherever the proof relies on them.
4. **Type checking soundness.** Define typing judgments independently of
   the algorithm. Prove the inference and checking cases for the production
   code. Start with variables, functions and application. Assemble the
   full acceptance theorem as priorities 5 and 6 land.
5. **Inductives and termination.** Justify positivity, universe bounds,
   indexed elimination and computation rules. Require descent on every
   recursive cycle, including calls through callbacks. For fuel-based
   groups, prove that success never returns more fuel than it received.
6. **Environment integrity.** Prove initialization produces a valid
   environment and each accepted extension preserves earlier judgments.
   Include opaque declarations, mutual groups, definitions, theorem
   registration and transitive assumption tracking.
7. **Elm translation.** Connect the checked term to the actual imported Elm
   definition. Prove agreement with source evaluation for the supported
   constructs, including branch order, records, strict arguments and
   short-circuiting. Prove erasure preserves observable results.

## What counts as a milestone

**Verified kernel.** Close priorities 1 through 6 for a stated profile.
Begin with the zero-assumption profile and keep quotient-dependent results
separate. State any open hypotheses on the theorem. A derivation under the
rules establishes checker soundness. Consistency of those rules requires
its own argument.

**Verified Elm prover.** Add priority 7 for a documented subset. Use
[`apiCredentialCannotMerge`](../examples/formelm/multiverse-verified/src/VerifiedMultiverse.felm)
as an early end-to-end example. Trace the claim to the imported bodies of
`resolveModelAccess` and `canMerge`. Change the implementation to permit a
credential to merge and require the unchanged claim to fail. Keep the
compiler proofs, Queue and Multiverse running throughout.

For each result, pin the statement and production dependency, run strict
verification, replay the certificate independently and test a change that
should invalidate it. Keep ordinary Elm unchanged and put proofs in
`.felm` companions. Preserve indexed GADTs and infer routine evidence.

Keep parser, editor, tactic and backend implementation proofs behind these
milestones unless one blocks the next result. Track trusted boundaries
explicitly. Extending the guarantee to emitted JavaScript, native code and
JVM programs remains a separate compiler preservation goal.

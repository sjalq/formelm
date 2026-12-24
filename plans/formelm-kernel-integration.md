---
status: partial
remaining: "Instantiate typed comparison, inference and metadata laws, cover multiple checked instances and prove initialization."
updated: 2026-12-24
---

# Integrate the parallel proofs into the production kernel

Make the next published kernel milestone a proof about a production call
path. Start with direct recursive fields. Keep the performance work in
flight and land it separately when ready.

This is a sequencing note for section 5 of the
[self-verification plan](formelm-self-verification.md). Keep the
[proof priorities](formelm-proof-priorities.md) and their acceptance goal.
If `checkTheorem` succeeds in a valid environment, the original environment
must admit a derivation of the claim and the extended environment must
remain valid. For each batch, identify the premise it establishes and
the hypotheses still needed to use it.

## Current integration boundary

The production [registration path](formelm-self-verification.md#theorem-storage-and-locally-checked-instances)
now shares its event decoder, table operations, checking services, scope
traversal and scheme updates with the imported proofs. The table laws are
proved for any bucket route. Check each remaining inference case
against the original context and the successful call. A local definition
needs its value when typing the body. An explicit universe instance needs
its raw owner, checked argument vector and derived type. A proposition
used as a type of proofs must be distinguished from the sort of propositions.
Keep the independent typing rules separate from the executable checker.

The current equality judgment allows one derived family and constructor
pair. Test two different levels in either order, a repeated level and a
wrong-level use. Carry the earlier checked pairs across a new raw binding.
Preserve freshness of the raw signature and a single observer for the
entire history. Keep these obligations separate from the service laws for
conversion under binders and context extension.

## Why integrate now

At `4b1cfd54f`, the reviewed inventory contains 882 theorems in 53 suites.
The three proof worktrees started at `70e266c8f`. A snapshot found 548
additional theorem declarations across 26 files outside the inventory.
Recount by module and statement before merging. Some files are drafts,
some are dependencies and some may already have passed local checks.
Only count a result once the integrated candidate passes the gate.

The worktrees already differ from the main tree in `Application.elm`,
`Recursor.elm` and `Spine.elm`. The integrated code shares callback types
such as `Evaluator`, `ComputeMinor` and `Apply`. Compare those interfaces
before copying files. Port the new proofs onto the current implementation
and preserve any intentional behavior changes for separate review.

## First handoff

1. Ask each worker for a stable snapshot of its next coherent change,
   including untracked files, exact imports, production call sites,
   theorem statements, open premises, test commands and mutation results.
   Keep ongoing edits isolated. Avoid resetting or replacing a live tree.
2. Have the lead own shared interfaces, integration into
   [Kernel.elm](../compiler/src/FormElm/Kernel.elm), the
   [reviewed inventory](../compiler/proofs/obligations.json) and publication.
   Let workers resolve missing dependencies and prove the callback laws
   required by the batch currently being integrated.
3. Start with `Direct.elm` and `DirectProofs.felm` from the closures tree.
   The implementation imports only `Kernel.Term`. Both `MinorSoundnessProofs`
   and `NeutralConversionProofs` depend on these facts. Check the relation
   to `isDirectRecArgWithParams`, including its parameter and index checks.
   Show that the production path uses the proved computation. If a wrapper
   remains, record its exact correspondence obligation.

The lead collected the three worktrees by module, imports and statement
at the first handoff. The snapshot included 678 distinct theorem entries
outside the published inventory, including drafts. The existing callback
aliases in `Application`, `Spine` and `Recursor` remain the shared interface.
The [direct field batch](formelm-self-verification.md#direct-recursive-fields)
at `0f1eeb11e` uses the implementation from the closures tree. Its 24
claims count once. The [evaluator batch](formelm-self-verification.md#evaluation-and-unfolding)
at `d9995660e` adds 143 claims. Direct dispatch and the explicit stack
share the same code for all twelve term forms.

The [integrated handoffs](formelm-self-verification.md#recursors-readback-and-conversion)
add 798 claims, bringing the inventory to 1,847 in 123 suites.
The kernel runs the recursor and conversion stacks. The readback result
composes the bounded evaluator and reader. The production reader keeps
its existing traversal. The five fuel examples that passed replay include a successful
recursor call that spends its last unit. A longer example expanding the
full iteration width exceeded the independent checker's call stack and
stays outside the inventory.

## Production call paths

The next 369 statements in 40 suites use 12 newly pinned Elm modules.
The original 1,847 statements retain their exact types. The [host loop
proofs](formelm-self-verification.md#production-loops-and-registration)
remove the finite-run premises for successful execution. Check the next
interfaces in this order.

1. Use `RegistrationProofs.success` and `CheckingTypingProofs.registrationTyping`
   on the same old state. Derive closed scope for the claim and proof.
   Supply this evidence to the theorem insertion step of `ValidStateProofs`.
2. Instantiate the checking laws with the real context, value and closure
   representations. Cover every inference query, including lambdas below
   products, indexed elimination, level instantiation and opaque lookups.
3. Prove typed comparison from the actual exposure, irrelevance and
   recursor services. A nonincreasing balance alone cannot justify equality.
4. Construct a single history view for the concrete tables. Check
   initialization in declaration order, including definitions after the
   first theorem. Preserve the raw theorem syntax, guards, universe bounds
   and quotient dependencies.

## Follow the dependency graph

Treat these as parallel paths after the first handoff. Recompute imports
on the current sources. Publish a ready batch without waiting for an
unrelated path.

| Path | Integration order | Evidence to demand |
| --- | --- | --- |
| Evaluation | Quotient syntax and evaluation helpers, then evaluator dispatch, globals and unfolding. | Ties to the independent meaning relation, saved environments, failure propagation and decreasing fuel. |
| Recursors | Fields, occurrences, hypotheses and minor selection, then minor soundness and recursor meaning. | The selected branch receives the right fields and induction hypotheses in order. |
| Readback | Binder and readback laws, neutral quotation from the telescope tree, then value quotation from the extensions tree. | Fresh variables retain their identity under binders and stuck terms retain every field. |
| Conversion | Neutral, head, spine and binder comparisons, then their production dispatcher. | Successful comparison implies the specified equality, with subject reduction and injectivity explicit wherever used. |

Keep quotient syntax coverage separate from use of quotient principles.
Preserve the strict profile. A theorem conditional on correct callbacks
remains conditional until the actual callbacks satisfy those premises.
Use the resulting lemmas to connect inference and checking to typing,
then connect the abstract signature results to production registration
and environment validity. Keep Elm translation, erasure and backend
preservation in their existing order after the kernel work.

## Publish each coherent batch

- Review changed statements, implementation bodies, imports and assumptions
  against the last published inventory. Explain every changed fingerprint.
- Compile and run the affected strict proofs against the integrated
  candidate. Break a relevant implementation detail in a disposable copy
  and confirm the intended proof fails even without a fingerprint check.
- Run the existing full gate with independent batch and isolated suite
  replay. Retain Queue, Multiverse, compiler tests and the JavaScript
  bootstrap fixed point as required by the main plan. Reuse valid results
  for that candidate and distinguish skipped stages from fresh checks.
- Record the commit, checked statements, actual production call path,
  remaining premises and next dependency in the main plan. Commit and
  push at the verified milestone. Report locally checked and integrated
  work separately.

Continue the [performance plan](formelm-performance.md) in its own
worktree. Use the existing checker for integration while benchmarking
changes to replay. Compare a replay optimization on identical certificates,
including invalid cases and undeclared cross-suite references. Keep
isolated replay mandatory. Escalate performance work ahead of the next
kernel batch when measurements show it blocks verification.

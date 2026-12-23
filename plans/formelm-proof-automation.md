---
status: done
updated: 2026-12-23
---

# Make routine FormElm proofs disappear

Start with one real compiler proof. Make the following replacement for the
existing proof in [SequenceProofs](../compiler/proofs/SequenceProofs.felm)
check, replay and fail when the implementation is broken.

```elm
theorem appendEmpty : (xs : List a) -> append xs [] == xs
appendEmpty xs =
    by induction xs
```

The empty branch reduces by computation.
In the cons branch, rewrite the recursive call using the induction
hypothesis and finish by reflexivity. Use the same machinery to solve
`mapIdentity` without a rule specific to either function.

## Why this comes first

Across seven milestones from `58bc464f` to `d834af24`, the proof diff
added 499 case lines, 337 rewrites and 197 introductions. Foreground
tool calls occupied about 9 of 137 minutes. Builds often ran alongside
other work. Those measurements leave the cost of proof design and editing
unresolved. Test whether eliminating repetitive branches speeds up the
next [kernel proofs](formelm-proof-priorities.md).

## Implementation order

1. **Reuse local facts in simplification.** Extend the matching and
   rewriting in [Tactic.elm](../compiler/src/FormElm/Tactic.elm). Start
   with local equalities, induction hypotheses and explicit `simp [f, law]`
   entries. Index accessible earlier lemmas by the canonical head of their
   conclusion. In automatic mode prefer smaller terms, reject rewrites
   that introduce unknown variables and detect cycles. Keep commutativity
   and expanding rules explicit. Preserve the meaning of existing scripts
   with following tactics. Never unfold opaque definitions.

2. **Close routine induction branches.** Reuse [Eliminate](../compiler/src/FormElm/Eliminate.elm)
   for motives, indices and branch contexts. When an induction has no
   explicit arms, try introductions, matching local evidence, computation,
   rewriting and congruence in each branch. Preserve explicit arms and
   existing syntax. On failure show the first remaining goal, available
   hypotheses and an editable case skeleton. Ship the two list proofs here.

3. **Extend arithmetic evidence.** Keep the current natural-number
   `omega` behavior. Add signed linear expressions, equalities and strict
   and non-strict bounds. Begin with successor, predecessor and transitive
   inequalities from [IndexProofs](../compiler/proofs/IndexProofs.felm)
   and [ContextProofs](../compiler/proofs/ContextProofs.felm). Reconstruct
   each inference using checked arithmetic lemmas. Handle Elm Boolean
   comparisons explicitly. Mathematical integer reasoning does not
   discharge executable overflow checks on its own.

4. **Compose these steps as `by auto`.** Add one contextual tactic in
   [Surface](../compiler/src/FormElm/Surface.elm) and
   [Parse](../compiler/src/FormElm/Parse.elm). Try cheap closers first,
   then matching constructors and earlier theorems, arithmetic,
   contradiction and finally induction on a decreasing argument of a
   blocked recursive call. Share a finite search budget across branches.
   Respect reduction fuel separately. Use stable tie-breaking. Failed
   alternatives must restore locals, substitutions and linear usage.
   Report exhaustion separately from an unsolved goal.

5. **Derive structural proof steps.** Reuse [Joint](../compiler/src/FormElm/Joint.elm)
   to pair recursive children with their induction hypotheses, including
   nested lists and mutual families. Infer repeated constructor arguments
   from the target and prove side conditions with earlier steps. Exercise
   `mapScope` and `mapList` in [ScopeProofs](../compiler/proofs/ScopeProofs.felm).
   Preserve explicit proofs for exceptional branches. Never infer an
   induction hypothesis for a field without checked descent evidence.

6. **Offer checked suggestions.** Reuse the existing `?hole` syntax.
   Return the remaining goal, scoped facts, source span and a short
   replacement through CLI diagnostics and the
   [editor](../zed-formelm/lsp/formelm-lsp.js). Reparse and check a
   suggestion in its original context before presenting it as solved.
   A hole left in the source must still fail verification.

## Keep proof search outside the trust boundary

Every successful path produces an ordinary proof term. The existing
kernel must check the complete declaration and the independent
[replay checker](../compiler/scripts/formelm-replay.js) must accept its
certificate in the strict profile. No new axioms, trusted solver answers,
unchecked recursion or proof shortcuts. Exclude the current theorem,
later declarations and hidden imports from search. Preserve indexed
families, quantity checks, proof erasure and ordinary Elm source.

Add regression cases beside [Tactics.test.js](../compiler/tests/FormElm/Tactics.test.js).
Test a false conclusion, a missing premise, cyclic rewrites, binder capture,
duplicate linear use, an impossible index, exhausted search and a changed
production body. Confirm that corrupted proof terms fail independent replay.
Keep explicit proofs working and recheck Queue and Multiverse.

## Measure the payoff

Before editing, freeze the baseline revision, theorem names, statements,
assumptions and budgets. Keep `appendAssociative`, `mapComposition` and
one new kernel lemma out of the tuning set. Compare explicit and automated
versions in separate runs, replacing each original proof in place so search
cannot simply cite it. Keep the reviewed statement inventory intact.

For each milestone report solved goals, handwritten proof lines, failed
edit/check cycles, authoring time, verification time, replay time and
certificate size. Count helper lemmas and custom hints. Aim for 75% fewer
handwritten proof lines on the repetitive sample. Evaluate the larger
10x goal by elapsed time to a new checked, replayed theorem with its
negative test. Report the measured gain even when the target is missed.

Commit and push each passing milestone separately. Coordinate shared tactic
and parser edits with the main kernel work. Keep the first change small
enough to review through the two list proofs.

## Results

### Frozen comparison

Revision `2372be3f` fixes the 581 claims, their types and their production
dependencies in [obligations.json](../compiler/proofs/obligations.json).
Each measurement runs the entire affected suite once in a fresh process
with `--standalone --strict --proof-fuel=500000` and a second process for
independent replay. Compare the names and types in the certificate with
the baseline and require zero assumptions. The search allowance is 512
steps per automated proof, separate from reduction. Times include startup
and depend on concurrent builds. Sizes cover the complete certificate.

Count nonblank proof lines from `by` through the last tactic, including
case headers. Keep the equation and statement unchanged. Record elapsed
authoring time from starting a change through its first measured result,
including work on the prover, and count failed edit and check rounds.
Earlier manual authoring times were never recorded.

- Tune on `appendEmpty` and `mapIdentity`. For arithmetic use `stepBack`,
  `beforeStep`, `addAfterSubtract`, `lessBoth` and `belowSelf`.
  For nested recursion use `mapScope` and `mapList`.
- Reserve `appendAssociative`, `mapComposition` and a new kernel law
  `lookupMapped` for the final comparison. The third states that
  `ctxLookupWith previous index (List.map f entries)` equals
  `resolveIndex previous (\_ -> Nothing) (\x -> Just (f x)) index entries`
  for every predecessor function, index, list and map function.

### Closing simp

The two list proofs took 13 lines with explicit congruence. Giving each
cons branch a single `simp` took 8 lines, including the explicit cases.
Both runs solved all 30 sequence theorems. The original took 939 ms
to verify and 252 ms to replay, with 322,094 bytes. The intermediate
version took 507 ms and 151 ms, with 320,636 bytes. No helper lemmas or
hints were added. The first measured run took 7 min 7 s of development
including baseline capture, with one failed check round. The faster
process times alone do not measure a proof authoring speedup.

A closing `simp` first respects the named rules and definitions. It can
then use smaller rewrites from local facts and visible checked theorems.
A following tactic still sees the goal produced by the explicit script.
A provisional signature from a joint proof is excluded from search.

### Induction without arms

`appendEmpty` and `mapIdentity` now use one line each, down from 13 to 2
for the pair (85% fewer lines). All four branches closed without helpers
or hints. The run solved all 30 sequence theorems with the same claims
and zero assumptions. Verification took 489 ms, replay took 136 ms and
the certificate used 322,238 bytes. The initial implementation took
1 min 53 s to the first measured run, with one failed compilation.

Dropping the first element in the production `append` or `map` breaks
the corresponding proof in a project. Replacing the checked cons branch
with the empty branch also fails independent replay. The explicit case
form remains available, including when editing a generated skeleton.

### Signed integer laws

[LinearProofs](../compiler/proofs/LinearProofs.felm) proves induction up
and down from zero, the laws of addition and negation, and how Boolean
comparisons encode bounds. The compiler still has to justify the range
of every executable operation. The algebra concerns the mathematical
model used in a proof.

The library checks 62 laws in 473 proof lines. Of these, 21 laws (233
lines) moved from existing proofs, leaving one-line references behind.
There are 41 new helpers (240 lines), no custom solver hints and no
assumptions. The original 581 statements remain unchanged. One failed
proof round preceded the checked basis. Development through the first
full replay took 8 min 29 s.

Including the library as a normal import increased the complete context
suite certificate from 4,041,766 to 6,821,306 bytes. Both runs solved all
21 context claims. Verification took 1,377 and 2,624 ms respectively,
replay 344 and 631 ms. These runs precede the automated arithmetic
comparison. They isolate the cost of carrying the checked laws.

### Signed omega

All five selected proofs now use `by omega`, reducing their bodies from
33 lines to 5 (85% fewer). No further helpers or hints were needed.
All 21 context claims and 24 index claims retained their exact statements
and replayed without assumptions. Time from starting reconstruction to
the first measured result was 3 min 54 s with no failed checks of the
five claims. The first boundary stress run exposed a replay slowdown.
Comparing applications of a common function by congruence before
unfolding them keeps a blocked sum from copying a large closed number
into each recursive branch.

The paired rerun with that replay change used the frozen compiler on the
explicit version and the candidate on the automated version. Verification
took 2,484 and 3,436 ms respectively, replay 595 and 833 ms, with
4,041,766 and 6,947,155 bytes. The automatic run carries the new library.
The proof author writes less. The machine checks more.

The tactic sums non-strict bounds, accounts for the unit difference in a
strict bound, and reconstructs rearrangement and cancellation with the
binary laws. The search is incomplete. A v13 certificate can carry one
checked copy of the companion before the first module needing it. The
replayer verifies its identity and checks all 62 theorem bodies. Clients
using only natural arithmetic do not load it. Neither the solver nor its
proof library can relax the independent range checks on executable Elm.

### Bounded search

`by auto` found the same proofs as `by induction xs` for both initial
claims. The entire declaration streams matched. Three further compiler
laws, `map2Self`, `keepEverything` and `keepEveryResult`, went from 18
nonblank proof lines to 3 with no new helpers or hints. Development
through the first measured replay of the original pair took 5 min 11 s
with one failed compilation. All three additional proofs checked on
the first attempt.

In a paired run of all 30 sequence claims the explicit version verified
in 476 ms and replayed in 125 ms with 322,094 bytes. The version with
two inductions and three automatic proofs took 473 ms and 127 ms with
322,366 bytes. All statements matched and both runs had zero assumptions.

Search spends one step per goal, matching application, induction, argument
recovery or arithmetic path. Failed alternatives keep the reduced
allowance. For `xs ++ [] == xs` it costs four steps to visit the goal,
choose the split and check both cases. A limit of three fails. Reduction
has a separate limit. The tests also corrupt a proof, hide a lemma,
change the implementation, and run an ordinary Elm function named `auto`.

### Joint induction

Both `mapScope` and `mapList` now use `by induction scope`. Fourteen
branches went from 78 proof lines to 2 (97% fewer) without new helpers
or hints. Three failed proof checks preceded the first complete replay,
3 min 39 s after starting the joint implementation. The initial two
diagnostic probes used the previous compiler. All five claims matched.
The original took 552 ms to verify and 136 ms to replay with 521,622
bytes. The inferred version took 670 ms and 121 ms with 529,137 bytes.

An exposed index can reveal the constructor of a computed term. Matching
its fields sometimes also needs a record projection or a transparent
definition in a hypothesis. The kernel checks the result at the original
type. Only genuine recursive children get hypotheses. In particular,
the proof for a recursor consumes three separate list hypotheses.

Changing the binder depth, dropping either mapped list of indices or
minors, and skipping a quotient argument each failed in the affected
case. Replay also rejects replacing a generated proof with a reference to
its own claim. The mixed version with written cases and automatic steps
checks too, as does the full pair at a reduction limit of 2,200.

### Checked hole edits

Starting from the frozen sequence suite, replace the seven lines of
`appendEmpty` by `by ?suggest`. The CLI reported the goal and its facts,
tested the replacement `auto` in the same project, returned it in 635 ms
and failed the unfinished file without writing a certificate. With the
one edit applied, all 30 claims verified in 467 ms and replayed in 123 ms
with 322,094 bytes. There were no new lemmas or hints. The first
measurement took 5 min 55 s of development with no failed proof rounds.
A subsequent test of a literal containing a location marker failed and
was fixed before publication.

A replacement is offered only when the edited project passes, including
the original imports and budgets. The remaining hole still fails the
actual run. The LSP uses one-based compiler spans as zero-based editor
ranges, gives the client a versioned edit when supported and discards a
stale suggestion on any buffer change. A fix in an imported file cannot
overwrite the open file.

### Held-out benchmarks

The comparison froze the automated compiler at `70e266c8f` before trying
these three laws. The reference compiler and original sequence proofs
came from `2372be3f`. Both compilers checked the same production bodies.
All runs below used zero assumptions and passed independent replay.

**Two existing list laws.** In the original suite, replace only the bodies
of `appendAssociative` and `mapComposition` by `by auto`. Both passed on
the first try, taking 2 lines instead of 12. The first comparison took
12 seconds including setup. No new helper or hint was needed. Neither
generated proof referenced another sequence theorem. All 30 statements
matched. The explicit suite took 480 ms to verify and 130 ms to replay
with 322,094 bytes. The automated suite took 473 ms and 141 ms with
321,827 bytes. Dropping the recursive append or duplicating each mapped
element broke the intended law in both versions.

**One new kernel law.** [Mapped lookup](../compiler/proofs/LookupMapProofs.felm)
asks what happens when we transform every context entry before lookup.
Prepare the statement, runner and mutation first. Time from writing the
proof through strict checking, independent replay and rejection of a
lookup that always returns `Nothing`.

| Run in order | Lines | Failed rounds | Verify | Replay | Mutation | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Assisted | 11 | 3 | 370 ms | 86 ms | 1,262 ms | 25.781 s |
| Explicit | 13 | 0 | 358 ms | 83 ms | 330 ms | 5.653 s |

The assisted version needed two generalizations, a case split and
`exact (ih prior)`. Both versions used the same hints and no new helpers.
They produced identical declaration streams in 156,075-byte certificates.
The assisted run includes a runner reporting fix after its first proof
failure. The explicit run benefited from knowing the proof by then.

The **10x elapsed-time target was missed**. This one ordered comparison
measured 0.22x. Any improvement on this example after the freeze is a
regression test, no longer an unseen benchmark.

Across the nine repetitive tuning proofs, handwritten bodies fell from
124 lines to 9, a **92.7% reduction** against a 75% target. That measure
excludes the one-time cost of the 41 new arithmetic helpers (240 lines)
and the search implementation. It measures proof size alone.

### After the benchmark

`lookupMapped` now takes one line, `by auto`. Search can quantify data
arguments of a blocked recursive call, expose the result of a case and
split once on a shared computed discriminator. It uses the ordinary
eliminator for both steps. A constructor can take an index from the
conclusion of a local hypothesis even when a different argument has
changed. The full premise is then proved again. A variable bound by the
hypothesis cannot become a free index in the result.

On this now familiar example the one-line version verified in 1,253 ms,
replayed in 178 ms and used 156,021 bytes with zero assumptions. The
changed lookup still fails. Those process times include concurrent test
work. The earlier elapsed-time benchmark stands.

The telescope proofs also exposed an expensive fallback in arithmetic
search. Opening subtraction before loading the signed laws could duplicate
the remaining computation at each binary digit. Both `omega` and `auto`
now prove that `i <= 9007199254740991 - k` implies
`k <= 9007199254740991 - i`. Changing the conclusion to strict inequality
fails. The explicit `simp` and `decide` tactics keep full normalization.

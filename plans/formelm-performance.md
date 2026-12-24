---
status: partial
remaining: "Paired regression checks, a measured optimization and new authoring trials."
updated: 2026-12-24
---

# Keep FormElm verification fast as the proof library grows

Extend the [self-verification plan](formelm-self-verification.md) and
[proof automation benchmarks](formelm-proof-automation.md). Keep the
[kernel proofs](formelm-proof-priorities.md) moving. Start by measuring
the checks that already run. Use the results to choose the next optimization.

## What success looks like

An author editing one proof gets quick feedback and can see which work
ran again. A maintainer reviewing a compiler change can tell whether an
existing proof became more expensive, the library grew, or the machine
was busy. Every published compiler still passes strict verification,
isolated independent replay and the bootstrap fixed point.

The shared compiler batch removed repeated compilation across 265 module
occurrences representing 43 distinct modules. It checked 644 claims in
37.3 seconds in one run. That historical observation gives context only.
Establish a fresh baseline from a pinned revision. The arithmetic library
also showed that shorter proofs can cost more to check. Track authoring
effort separately from verifier performance.

## Measure one build

With an existing JavaScript build, choose a fresh filename per run.

```sh
node compiler/scripts/verify-formelm-self.js --measure=build/gate.json build/compiler/build-xhr/bin/guida.js
node compiler/scripts/verify-formelm-self.js --measure=build/work.json --count-work build/compiler/build-xhr/bin/guida.js
node compiler/scripts/formelm-replay.js --measure=build/replay.json proof.json
```

To collect stage reports during a bootstrap, configure CMake with
`-DECO_FORMELM_MEASURE=ON` and build `eco-boot-verify`. Only stages that
run write a report in `build/compiler/formelm-metrics/`. A file from a
previous invocation cannot show that a stage ran this time.

The [observer](../compiler/scripts/formelm-measure.js) writes separate
JSON. Normal CLI output and certificate bytes stay the same.

- `wallMs` is elapsed wall time. The gate includes compilation, inventory
  checks, one full replay and a fresh replay of each suite with just its
  declared dependencies. The full replay times declaration groups together
  when they are mutually recursive. A suite's standalone compiler time
  includes its imports. Shared batch time has no per-theorem attribution.
- `process.peakBytes` is the maximum resident set reported by Node for
  that process, converted from KiB. The compiler's measurement is in
  `verification[0].process`. Each replay in the gate runs in the parent.
- `certificateBytes` is the actual file size. `preludeBytes`,
  `linearLibraryBytes`, `programBytes`, `metadataBytes` and `closureBytes`
  count separate JSON encodings. Closures overlap. Only the batch goes to
  disk in the gate.
- `--count-work` uses V8 block coverage on the same unmodified compiler
  in a separate run. Count calls to `Auto.solve`, unsuccessful alternatives
  in `Search.choose`, calls to `Search.runWith` and the actual debits in
  `Search.step` and `Search.explore`. The latter are also broken out as
  `worklistSteps`. `reductionFuel` counts executed unit decrements in
  kernel evaluation, quotation, weak-head reduction and conversion. The
  report lists them by function and records the number of sites. Review
  these sites when changing kernel fuel accounting or the JS emitter.
  Counts cover the whole invocation, including library checking and
  retries. Coverage timings are unsuitable for a speed comparison.

For example, appending an empty list on the right took four search steps
with a limit of twelve. At three, the verifier tried twice, once with
arithmetic available, spent six steps in total and returned the expected
search diagnostic. Both the stock and bootstrapped compilers agreed.
The [focused checks](../compiler/tests/FormElm/Performance.test.js) also
exercise insufficient reduction fuel, altered evidence and byte counts.

### First instrumented bootstrap

With the proof corpus at `f14bfdf27`, all four compiler stages ran strict
verification and 54 replays each (the batch plus 53 closures). Each
wrote 53,434,281 bytes and verified 882 theorems with zero assumptions.
Ninja's command log and the gate receipts give these elapsed seconds.

| Stage | Whole stage | Proof gate | Verify | Batch replay | Isolated replays |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stock | 182.28 | 179.51 | 67.42 | 10.72 | 99.57 |
| Bootstrap | 202.12 | 95.56 | 41.37 | 7.36 | 45.77 |
| Second | 92.24 | 65.97 | 20.27 | 4.45 | 40.50 |
| Third | 66.48 | 64.63 | 18.79 | 4.41 | 40.65 |
| Byte comparison | 0.03 | | | | |

The whole build took 543.22 seconds. The last two JavaScript files
matched byte for byte. The last compiler process peaked at 1,073 MiB
and the gate at 1,204 MiB. Other tests ran concurrently during the first
stages. Use the paired comparison for performance decisions.

### Compact export, name lookup and early rejection

On the 244 modules from `2c1a8b3f1`, finishing each declaration as a
compact string inside the left fold reduced the observed end-of-output
heap from 3,283 to 2,040 MiB. The initial heap differed between runs.
The rebuilt exporter matched the original 289,340,837 bytes and module
report, and independent replay checked 3,663 declarations. Preserve the
layout, escaping and input order. Require all four fresh certificate
files to agree before accepting a new bootstrap.

On a 74-module registration closure the first name table took 111.1 s
to verify. Computing the route from the length and a bounded suffix and
sharing the bit paths took 85.4 s. The report and certificate matched
and both replayed 1,393 declarations. The earlier compiler using `Dict`
took 85.6 s on that input. These are individual observations. The proof
of retrieval after insertion does not depend on how routes are chosen.

Optional source hashes select a changed leaf with a single Elm dependency
for an early comparison. A preview cannot approve a candidate. On the
same published JavaScript compiler the two build rejection tests took
about one second together, down from 499.6 s. Retain the original
negative tests and require the full batch and every isolated replay for
success, including a harmless edit or a missing hint.

## 1. Measure six things

| Metric | Capture | Why |
| --- | --- | --- |
| Verification and replay | Wall time for each phase, suite and fixed proof sample. | Locate slow proofs and separate checking from replay. |
| Peak memory | Peak resident bytes for each process, with the platform and measurement method. | Catch runaway normalization and oversized batches. |
| Certificate size | Serialized bytes per suite, shared library bytes and total bytes actually written. | Identify duplication and growing proof terms. |
| Search complexity | Goals visited, unsuccessful alternatives, search steps and reduction fuel consumed. | Catch exploding search before it becomes a timeout. |
| Bootstrap | Elapsed time for each stage and the whole build, including proof checks and final byte comparison. | Identify what delays publishing a compiler. |
| Edit feedback | Time from a controlled edit to a verified result or useful diagnostic, plus modules rechecked. | Measure the ordinary development loop. |

Instrument the [build gate](../compiler/scripts/verify-formelm-self.js)
and [replayer](../compiler/scripts/formelm-replay.js) behind an opt-in
measurement flag. Keep metrics outside certificates and normal diagnostic
output. Count proof-search steps separately from kernel reduction. A
configured limit is not a measurement of consumption. Where individual
theorem timings are unavailable, label suite time divided by claim count
as an average. Do not sum concurrent process peaks or overlapping time.

## 2. Build a repeatable benchmark

Add a Node runner under `compiler/scripts/` and document one command each
for a quick local comparison and a full release comparison. Accept explicit
baseline and candidate revisions, workload and output directory. Use
isolated build directories. Never clean or rewrite a developer's checkout.

Run two workloads. Freeze a small common corpus for comparisons across
revisions. Also run the current [reviewed inventory](../compiler/proofs/obligations.json)
to show total cost as coverage grows. Report changed statements, source
dependencies and missing cases separately. Never silently drop a failing
case to make two revisions comparable.

Start the fixed corpus with these existing examples.

- List induction and `lookupMapped` exercise simple and changing arguments.
- `mapScope` and `mapList` exercise joint induction over nested syntax.
- Signed arithmetic near 9007199254740991 exercises symbolic bounds.
- A failing beta or let rewrite exercises the earlier memory failure.
  Require the expected diagnostic under the existing 768 MB heap limit.
  A crash, timeout or exhausted heap is a failure.
- Queue and Multiverse exercise real project imports and companion proofs.

Measure a cold build, an unchanged rerun, a leaf proof edit, a shared
dependency edit and a broken implementation. Use temporary copies. Record
which dependencies were checked and why. If a path rechecks everything,
report that baseline. Check each warm result against a clean run. Include
changes to the compiler, imported bodies, proof budgets and project
configuration in invalidation tests before introducing persistent reuse.

## 3. Catch regressions without slowing every edit

**Every change.** Run focused deterministic tests for search limits,
reduction bounds, malformed certificates and expected failures. Retain
the case where isolated replay rejects an undeclared cross-suite dependency.
Fail on changed claims, new assumptions, missing replay, invalid cache hits
or altered executable behavior regardless of performance.

**Milestones.** Compare baseline and candidate on the same machine with
the same toolchain, heap, flags and concurrency. Alternate their order,
separate cold and warm runs and record all samples. Start with five paired
warm runs. Report medians, spread, absolute differences and ratios. Flag
a slowdown for review when it exceeds both observed run-to-run variation
and a meaningful absolute cost. Repeat on an idle machine before blocking
publication. Keep noisy timing checks advisory until the baseline is stable.

**Publication.** Record the real `eco-boot-verify` stage timings and
whether each stage actually ran. An up-to-date build stamp cannot count
as a fresh bootstrap. Retain the full proof gate and byte comparison.
Reuse measurements from required builds whenever possible.

Write machine-readable samples and a short comparison listing the largest
regressions, saved time and new coverage. Include commit IDs, corpus
fingerprint, hardware, OS, compiler and Node versions, build mode, flags,
worker count and cache state. Keep raw runs out of Git. Commit a compact
reviewed baseline with the reproduction command. Explain baseline changes
in the same review as the feature that justifies them.

## 4. Demonstrate that the checks work

1. Compare the baseline with itself. Establish normal variance and confirm
   that an unchanged build does not report a spurious improvement.
2. Exercise a known expensive proof and a deliberately insufficient search
   budget. Show which metric detects the change and preserve the failure.
3. Modify a shared dependency in a temporary project. Confirm every affected
   proof is rechecked and that a false claim cannot reuse earlier success.
4. Profile the largest measured delay. Optimize it and publish paired
   results with unchanged statements, assumptions and replay outcomes.

Land measurement, regression checks and the first measured optimization
as separate verified milestones. Link the results from the main plan.
Judge the 10x authoring goal separately on several new, comparable laws,
including failed attempts, replay and mutation tests. Shorter scripts or
more concurrent agents alone cannot establish that result.

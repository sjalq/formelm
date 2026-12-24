---
status: partial
remaining: "Discharge typed comparison, inference, metadata and registration premises, then establish kernel acceptance, Elm translation and compilation semantics."
updated: 2026-12-24
---

# Verify the FormElm compiler in FormElm

An Elm developer must be able to leave an ordinary module alone, import it
from a companion `.felm` file, and prove properties of the implementation that
ships. Use this same path to verify the compiler. Keep indexed families, linear
and erased arguments, dependent definitions, tactics, and ordinary Elm tooling.
[Prove the prover first](formelm-proof-priorities.md) sets the order of work.
The [binding](../compiler/proofs/BindingProofs.felm) and
[universe](../compiler/proofs/NormalizationProofs.felm) laws now check
against production code. The acceptance goal for `checkTheorem`
is a derivation in the original environment and preservation of that
environment's validity. Record which premises each result establishes.

## Baseline and standard of evidence

At `de9e5ab9` the compiler build runs four suites against `FormElm.CoreRules`.
The gate prints fixed counts after four successful exits. The kernel uses some
of those helpers. It also has a separate integer lookup, alternative paths for
shifts and universes, set-based usage tracking, and its own positivity traversal.
The verification driver can succeed with uncertified definitions. The terminal
has a small hand-written interface table. Direct verification of `Kernel.elm`
fails during import resolution. The erased program compiled by the builder and
the module checked by the verifier must agree.

Track each obligation by source module, declaration, intended statement,
dependencies, accepted assumptions and verifier. Classify evidence as a
kernel-checked theorem, independently checked derivation, executable regression
or outstanding obligation. A theorem about a model needs a connection to the
implementation. Testing a connection leaves its proof outstanding. No amount
of successful compilation alone counts as a proof of semantic preservation.
Keep a record of the trusted code and hypotheses at each milestone.

## 1. Make verification a reliable build condition

* Produce structured evidence from verification, including module identity,
  certified and uncertified declarations, dependent definitions, inductives,
  theorem names and axiom use. Keep editor diagnostics compatible.
* Add strict verification for the full supplied source closure. Reject
  uncertified code, unresolved imports, duplicate names with ambiguous
  referents, and unapproved assumptions. Report partial coverage clearly in
  ordinary mode. Distinguish a GADT's erased representation from a collision.
* Replace hard-coded success counts with a reviewed obligation inventory and
  measured results. Build with the actual candidate compiler, check each
  suite against its intended sources, and publish only successful output.
  Changes, additions and deletions of proof inputs must invalidate the build.
  Verify that missing statements, stale artifacts, initialization failures,
  rejected terms and deleted suites all prevent success.

Keep the stock Elm entry point in ordinary Elm. Fold the wrapper's four
claims into the reviewed suites. Check candidates at every bootstrap stage
that produces a runnable compiler, including the JVM and native builds. Make
the candidate and previous known good compiler distinct artifacts. A failed
check must stop publication without deleting an arbitrary caller-supplied file.

## 2. Replay proof certificates independently

Capture checked terms before the kernel discards their bodies. Export a
versioned, ordered certificate with the declarations, derivations, statement
identities, universe and quantity information and assumptions needed to replay
them. Tie the expected conclusions and inputs to the reviewed obligations.
An independent small checker should consume these without invoking FormElm,
its tactics, parser or evaluator. Check the primitive rules and all referenced
dependencies. Reject unknown constructs, missing, reordered or altered
premises, unsupported assumptions and changed conclusions. Run this on the
build proofs. A previous compiler is useful as a regression oracle, but still
shares the same logical implementation. Keep the independent checker and its
foundational rules in the trust inventory.

Start replay with the first proofs. Include the ordered bootstrap declarations
from `initEnv`, even the bodies of standard library theorems. Pin the permitted
primitive families and elimination flags. Require a well-formed context before
checking a body. Preserve quantities through binders, constructor arguments,
recursive hypotheses and conversion. Specify proof irrelevance, equality
reduction and eta explicitly. Keep quotients out of the zero-axiom build.
Version any extension of this language. A checker that only handles part of a
certificate must reject the entire certificate.

## 3. Share the binding and safety rules

* Specify zero shift, a single new binder, shifting under a binder, the cutoff
  boundary, lookup after extension and composition. Include both in-range and
  missing lookups. Retain the small counterexample where ignoring a nonzero
  delta passes the original zero-shift law.
* Factor the production choices into pure ordinary Elm definitions. Share
  these between kernel and proofs. Avoid converting unbounded machine integers
  to unary naturals. Specify and check the relation at the representation
  boundary, including negative input, overflow and the historical 64 cutoff.
  Remove duplicate paths or prove equivalence.
* Apply the same treatment to universe ordering, usage across sequencing and
  alternatives, erasure, recursive parameters, positivity and elimination.
  An impossible branch can discharge an obligation in its own computation.
  Returning a closure cannot claim that its suspended body has run. Account
  separately for the field binders entered by a recursor.
  Test the real entry points with deliberately incorrect implementations in
  isolated copies. Valid deep inputs must remain practical.

Keep the verified rules parametric in the concrete representation where
possible. Make the machine adapters visible in the trust inventory. Restrict
portable integer claims to exact inputs, intermediates and results with
absolute value at most 9007199254740991. Treat host JS numbers and native
and JVM signed 64-bit operations separately outside this range.

## Surface design throughout the work

Use [the syntax checklist](../docs/formelm-syntax-todo.md) as a release
criterion. Leave ordinary Elm alone. In a companion, a signature can describe
dependencies and argument uses once. Prefer an Elm equation beneath it.
Keep explicit `def` as a compatible spelling and compare checked terms and
erased output in tests. Keep `theorem`, direct proofs, `by`, holes and
explicit `total`. Automatically check every proof dependency. An imported
signature needs a precise implementation and caller obligation. Introduce
a new word only if existing syntax cannot convey that distinction clearly.
Exercise changes against the compiler proofs, queue, Multiverse and Zed.

## 4. Verify projects and indexed programs

* Resolve globals by package, module, namespace and declaration throughout lifting,
  elaboration, refinement, reporting and replay. Handle imports, aliasing,
  exposure and distinct modules defining the same short name. Reject ambiguous
  or unsupported identities before an obligation can attach to the wrong body.
  Permit `type Box a = Box a` and closed record alias constructors. Resolve
  the two uses of `Box` from the type or value position.
* Resolve the transitive graph using Elm module headers, import identities,
  project roots, source directories and actual package interfaces. Traverse
  dependencies once in order. Diagnose missing, conflicting and cyclic inputs
  before canonicalization. Keep the one-way boundary from companions to Elm.
  Make verification and compilation use the same sources, including cached
  builds and imported proof modules. Read the transitive implementation bodies
  even when the Elm interfaces have not changed. A proof cache, if introduced,
  must key on every such body and the checking configuration. Separate
  the proof interface from runtime exports. Respect private definitions,
  detect dual file extensions and propagate companion parse errors. For a
  package-local `Foo.Proofs` companion importing `Foo`, allow qualified
  references to its internals only inside proofs. Keep ordinary imports,
  computation and executable exports subject to Elm privacy.
  Cover standalone and offline verification, companions outside the Elm
  source tree, both compiler roots, project and local package options,
  package builds, JSON diagnostics and quiet program execution.
* Preserve polymorphic parameter order across modules, including builtin
  combinators. Require evidence for each record and alias. Check shadowing
  and catch-all patterns against compiled programs before using recursion
  laws. Fix the congruence of proof arguments and quantity-sensitive eta
  conversion before using dependent families to reason about the checker.
* Support the constructs exercised by the compiler, including integers,
  strings, characters, comparable keys, dictionaries, sets, derived equality,
  nested and mutual data, local recursive declarations, destructuring,
  mutual recursion and explicit termination proofs. Validate their semantics. Keep unsupported computations visible and
  outside the certified set. Use pure implementations for foundational
  operations. Keep foreign functions outside the zero-assumption profile.
  Any target conformance claim about them needs a named boundary assumption.
* Collect termination evidence before finalizing recursive groups. Recheck
  the complete group with its measure, including recursive calls in higher
  order callbacks. For the fuel-threading functions, establish that success
  returns at most the supplied fuel together with every decrease. Require
  checked unfolding equations before a theorem uses a recursive function.
* Replace name-based refinement guesses with explicit predicates and checked
  obligations for each call, with path evidence for pattern matches. Reject
  unsupported higher-order escapes and test a function named `push` that
  returns an empty queue. Verify a nontrivial imported program from its
  companion alone. Verify the compiler's own modules by the same command.
  Add `requires <predicate>` to the contract and migrate the examples, tests
  and editor together. Retain a checked interpretation for existing nonempty
  contracts. Collect contracts before checking callers throughout the supplied
  graph, including calls inside the defining module. Report that exact scope.
* Add indexed motives and hypotheses to cases and induction. Carry constructor
  result indices into each branch. Exercise actual eliminations of `Vec` and
  `Fin`. Add surface dependent elimination, higher universes, sort inference,
  level-appropriate equality and containers, and checked nested and mutual
  recursion before depending on them in the kernel specification.
* Allow computational dependent definitions and indexed operations to reach
  executable Elm through checked erasure. Demonstrate length-preserving vector
  operations and impossible empty-head calls, alongside untouched Elm imports.
  Require a representable ordinary Elm runtime type and exhaustive target
  branches. Lower an impossible branch only with a checked contradiction or
  choose a representation that cannot contain it. Reject unsupported runtime
  definitions. Never insert a crash, a debugging expression or a loop to fill
  an impossible case. Keep erased definitions distinct from the original
  checked declarations. Protect the queue, Multiverse and editor workflows.

### Proof foundations for the next two production laws

Follow [the foundations brief](../docs/formelm-proof-foundations.md).
Extend checked families to whole mutually recursive groups, then
derive joint induction including nested children. Use the existing Elm
dependency groups for functions. Infer structural or measured descent
and recheck evidence for every recursive cycle. Derive equality over the
same types. Keep the surface language unchanged wherever that suffices.
Test both ordinary Elm implementations and their companions.

Compare proof computation with a representative derivation from
[Elm Exactly, draft 0.4](https://elm-test-suite.netlify.app/standard/)
and its [pinned mechanisation](https://github.com/eco-lang/elm-test-suite/tree/740bcf6a8051a2aa939345391109b51eeab27400/definition/mechanisation/standard-elm-mech).
Keep changes to premises, conclusions and the treatment of primitive
operations visible. Measure verification and independent replay. Add
inferred universe variables with explicit level expressions only where
needed, and check substitution and instantiation in both checkers.

Two production results will exercise this work. Prove that substitution
cancels a shift for every well-scoped term at a valid cutoff within
machine bounds. Prove that the level normalizer preserves an independently
defined interpretation at every admissible assignment. Import the actual
algorithms and require each proof to reject a changed implementation.
Track these separately from the earlier index and concrete universe laws.

## 5. Establish kernel correctness against a separate specification

Represent the object language and its typing and reduction rules as data and
inductive judgments. Define valid contexts, well-formed declarations and
permitted hypotheses independently from the algorithm. Work upwards from
binding to typed substitution, evaluation, conversion, positive inductives,
recursors, quantity accounting and theorem acceptance. Prove that a successful
check in a valid environment yields a derivation and preserves validity.
Fuel exhaustion must never establish a judgment. Distinguish conformance to
the rules from consistency of the rules themselves. State precisely the
universes and effects covered by each result.

Include abstract types with no eliminators, quotient formation, introduction,
elimination and soundness, and the guarded reduction of open equality
recursors. The zero-assumption build continues to exclude quotients.
Subject reduction and injectivity for function and family types are explicit
metatheoretic obligations. Until proved, state them as hypotheses of any
conformance theorem using them. Do not introduce a global axiom to use them.

The evaluator stores closures. Specify its context depth, entry list and
value environment together, and prove the index to level conversion and
evaluation and quotation correspondence with substitution. First fix
neutral type inference to preserve fuel, errors and context. Keep reduction
bounded and failures explicit. Use named intermediate results and controlled
unfolding to avoid normalizing entire implementations in every lemma.

After defining the judgments, prove weakening and typed substitution for
whole terms including binders, lets, applications, recursors and quotients.
Use indexed contexts and terms in companions to rule out bad scopes, with a
correspondence proof to ordinary Elm for the bootstrap. Check that extending
the opaque environment preserves its invariants.

## 6. Relate the bridge, proofs and running program

Treat parsing, canonicalization, constraint solving, post-solve types,
pattern checking and the association of source locations with checked code
as trusted until validated. Reuse compiler phase results and project and
effect settings wherever possible. Define the input semantics separately for the supported Elm subset. Prove
each lifting case agrees with it, including ordered pattern matching, records,
structural recursion, implicit type arguments and substitution. Establish
that erasing proofs and zero-quantity arguments preserves observable results
and cannot expose erased data. Include the correspondence of source names
and checked declarations, so a proof of a different definition cannot pass.
Use call-by-value semantics and distinguish short-circuit operators from
strict functions. Require termination for arguments erased or unused by the
logical model.
Compare real compiled results on regression programs, including failures
when the implementation or erasure changes. Treat external effects as
explicit boundary assumptions.

## 7. Extend preservation through Eco

Give each transformation a precondition including its IR invariants and
a definition of observable results. Discharge impossible `System.Crash`
branches by those invariants. Start with a real pure pass on each path.

* JavaScript takes the erased path through `LocalOpt.Erased`, `Opt` and
  `GenerateJs`. Relate the emitted JS to the source semantics.
* Native and JVM share the typed front end through `LocalOpt.Typed`, `TOpt`,
  `PreMono`, `Monomorphize`, `MonoOpt` and `GenerateMlir`. Prove preservation
  to emitted MLIR and account for the representation invariants. C++, LLVM
  and JVM lowering require separate validation beyond the Elm proof boundary.
  Check actual target programs and retain those dependencies as trusted until
  independent translation validation covers them.

For each claim record the effective configuration after file and environment
overrides. Record the JS development or production mode, JVM or native
profile, solver or substitution monomorphizer and the enabled passes.
A different configuration has no claim until checked separately.

Keep semantic claims separate for each path. Report exactly where each
derivation ends, including runtime, foreign kernel and toolchain assumptions.

## Completion and publication

For each coherent milestone, review the diff, compile, run targeted positive
and negative checks on the candidate, record results and unresolved obligations
here, then commit and push. Maintain the standalone and build-time checks
as regressions. The end condition is a traceable derivation from the imported
source specification through each supported transformation and its emitted
program, plus independent replay of the compiler's own proofs. Publish the
exact remaining trust boundary with that result.

## Build evidence

The build now checks the current candidate against
[`obligations.json`](../compiler/proofs/obligations.json). The checked
conclusions use de Bruijn indices, so renaming a binder leaves the claim
unchanged. Review any change to this inventory with the corresponding
source proof. Do not regenerate expected statements during the build.
The four declarations in the unused `Terminal.FormElmEntry` example are
covered by `erasedVarBlockedInComp`, `dischargeRequiresExactlyOnce`,
`nonSubsingletonPropForbidsLargeElim` and `uImaxPropRight`.
The stock entry remains `Terminal.Main`.

The initial gate ran on the stock-compiled and three self-compiled JS
artifacts. The last two matched byte for byte. The 53 existing FormElm tests
and six gate regressions passed, including the weakened-statement test.
Native and JVM gates require the corresponding backend builds. Only the
frontend configuration was available for this run. The current strict flag
checks the supplied inputs. Project discovery and the representation
correspondence proofs remain separate obligations.

The next kernel pass fixed C012. Neutral inference consumes the supplied
fuel and keeps the local context when it reduces a type. Tactic search and
the kernel share open quotation. Search may still try an unnormalized term
after a failed simplification. The kernel must check the final proof.
Seven new tests include capture, exhaustion, malformed neutrals and a
property over open terms. All 60 Elm tests and the compiler, queue and
Multiverse proofs passed. This does not establish a global cost bound or
a proof of normalization.

Elm equations now reuse checked binders and types. The compiler's QTT
suite and the two companion applications have identical checked terms in
both spellings. Compiling each original and migrated application in a fresh
directory with optimization produced byte-identical JavaScript and both
workers initialized. The examples still report their effectful entry points
as uncertified. The queue also reports `demoPeek` pending cross-module
type argument handling. The editor indexes multiline signatures.
Equations of the proof language still erase like `def`. Runtime lowering
and semantic contracts remain open.

The independent [replay checker](../compiler/scripts/formelm-replay.js)
uses fresh symbols and substitution. It checks all declarations from the
empty environment, including the 48-declaration v1 prelude. Only the exact
`Empty` and `Eq` shapes support large proposition elimination. The supported
fragment has direct recursive fields. Nested recursive occurrences, quotient
terms, uncertified declarations, unknown tags and assumptions fail replay.
The checker and Node runtime are trusted in this second path. There is no
proof that its implementation is correct. Its acceptance means the core
derivation checks. It does not verify the frontend or runtime.

The inventory binds the LF-normalized compiler input text and the ordered
lifted declaration arrays to reviewed SHA-256 digests. Each proof suite also
pins its definitions and families. Theorems may change proof strategy while
retaining the exact reviewed statements. To review a core change, export with
`--certificate`, inspect the declaration slices ending at each module's
`through`, and compare the actual code with the source diff before updating
the relevant digest. The fingerprint of a slice uses compact
`JSON.stringify` without a trailing newline. A prelude change requires a
separate review of the checker profile. The independent CLI accepts
`--report=json` for checked signatures and direct dependencies. All four
JS bootstrap checks and the byte comparison passed with replay enabled.

The ordinary and recursive pattern compilers now share branch selection.
The shadowing examples from C021 already failed Elm canonicalization.
A valid catch-all bound to the whole tree lost its binding. A real optimized
Elm worker and its proof companion now cover aliases, ordered nested cases,
and a catch-all. Changing the selected leaf fails the theorem. Recursing on
the entire input fails totality. The change adds local bindings to the five
recursive definitions in the reviewed core slice. Independent replay and
all 60 Elm and 49 CLI tests passed.

The conversion pass addresses C020. Eta checks the quantity and domain
against the residual function type, including partially applied constructors.
Applications of families, constructors and stuck recursors instantiate
successive argument types when comparing proof indices. Distinct propositions
and erased data remain distinct. Positivity now examines later parameter
types. All 67 Elm and 50 CLI tests passed, including independent replay of
a proof-indexed elimination and rejection of a changed data branch.

The bridge and elaborator now use one rule for inferring type arguments
from an expected type. It uses the checked declaration and the solved
type at the call site. Imported helpers, bare functions and builtin
combinators all follow this rule. Record shape errors now enter the
report. Strict mode already reported errors lifting ordinary aliases.
The queue's `demoPeek` now certifies. Only the effectful `main` in each
application is uncertified. All 67 Elm and 52 CLI tests passed and the
reviewed compiler core slices were unchanged.

C024 was reproducible in both inference and checking. Four programs
incorrectly consumed a linear variable with a suspended contradiction.
The kernel and independent checker now discharge local obligations before
closing over the exact captured resources. Only the field and induction
hypothesis binders supplied by the recursor run on branch entry. All six
positive and negative kernel examples passed. Twelve new theorems over the
actual polymorphic usage rules cover closures, sequencing, alternatives and
discharge. The rules depend on set membership, removal, subset, overlap and
union supplied by the kernel. Those operations remain trusted. Three changed
source rules failed their intended proofs independently of fingerprint checks.
All 73 Elm tests and 58 CLI tests passed. All four JS compiler stages checked
71 theorems without assumptions and the final two compilers matched.

The kernel, bridge, elaborator and tactics use one traversal for shifts
and simultaneous substitutions. The previous tactic missed lets, eliminators
and quotients. `shiftWith`, `ctxExtend` and `resolveIndex` implement the
production index decisions. The lookup theorem holds for any index type
where zero is no greater than the index and taking the predecessor of its
successor returns that index. Sixteen new proofs include that theorem,
instantiation, shifts under binders and composition. All 87 compiler
theorems replayed. The 84 Elm tests include machine adapter properties,
partial and long contexts, simultaneous substitution, the 64 boundary and
the last portable exact successor. All 61 CLI tests passed, including
mutations that discard the shift delta, reverse the cutoff test and return
the wrong binder. Integer operations, the mapping from levels to indices
and the whole-term traversal still need correspondence proofs.

Universe operations use a single representation-polymorphic `ULevel n`.
The kernel instantiates it at `Int`, the inductive proofs at `Nat`. It no
longer builds unary naturals for any level. Eight earlier statements now
specialize the type to `ULevel Nat` and eight new statements quantify over
the representation and its operations. The CLI checked 95 theorems, all
replayed. All 88 Elm and 64 CLI tests passed, including mixed comparisons
at 999999 and three changed implementations. Surface level syntax and
universe-polymorphic equality remain separate tasks.

For positivity, the kernel now uses the proved polarity rules when
entering function domains and nested family arguments. The same traversal
handles parameter occurrences. Ten new statements cover direct uniform
recursion, invariant indices and short-circuit failure. All 105 compiler
theorems replayed. Six kernel tests exercise real declarations, including
nested fields and changed parameters. The 94 Elm and 67 CLI tests passed.
Occurrence detection and generation of the expected parameter variables
are still part of the kernel trust boundary. The independent checker
continues to reject nested recursion in certificates.

Source identifiers now include the package, module and type or value
namespace. Proof terms respect aliases and exposing lists. A same-package
`Foo.Proofs` companion importing `Foo` can refer to a private helper by
qualified name in a theorem. The exception does not apply to executable
definitions. Record alias constructors permute arguments from declaration
order to the kernel's sorted fields. The independent checker reads both
versions of certificates and checks declaration owners in v2. Renaming
every global in the v1 compiler certificates reproduced all 105 v2
statements, proof terms and definition bodies. The only additional
declaration binds the checked Peano encoding to the primitive `Nat`.
The 94 Elm and 79 CLI tests include two modules defining the same type,
constructor and functions, a changed implementation, and a record compared
with optimized JS. These tests cover the identity and privacy work in C003,
C025 and C026. The JS bootstrap passed all four checks and converged
byte for byte. Project discovery and proof-only erasure for builds follow.

Project verification (C008, C014, C015) uses the parsed import graph,
source directories and package interfaces from the build. The standalone
option preserves the offline gate for explicitly supplied compiler inputs.
The project build recompiles checked source snapshots without local caches.
A test primes the ordinary cache, edits a transitive body without changing
its timestamp or interface, observes the proof failure, updates the theorem
and runs the new optimized worker. Package exposure, external companions,
two source directories, cycles, ambiguous names and Zed are covered.
94 Elm and 94 CLI tests passed. The JS bootstrap converged byte for byte.

Direct verification of `compiler/src/FormElm/Kernel.elm` reaches the real
type checker and bridge. At this point 41 declarations in `CoreRules` and
six in `Kernel` are certified, with 118 uncertified in `Kernel`. Most
depend on machine types, dictionaries, sets, or mutual recursion. Package
interfaces provide types. A foreign function with no checked definition
cannot establish a theorem. The self-verification gate still covers the
reviewed source slices, independently of this partial measurement.

For C010, a qualified signature with a `requires` line checks the
implementation's actual type and establishes a call obligation. All
modules contribute contracts before any use is checked. The kernel checks
each proof, including proofs under branch conditions. Replay independently
checks those propositions. The compiler remains responsible for extracting
the right applications and branch facts. Both a `push` that returns an
empty queue and a `peek0` that always returns zero now fail. The queue has
eleven theorems. The two optimized workers matched the programs before
the syntax changes, byte for byte. All 94 Elm tests and 120 CLI tests
passed. All four JS stages replayed the 105 compiler theorems and the last
two matched byte for byte.

Indexed cases and induction now specialize the kernel's own motive and
minor types. Closed natural indices get equality premises and transport
where the value occurs in the goal. Omitting a branch requires a checked
contradiction. The compiler rejects a constructor that changes a uniform
type parameter and supports type indices in their place. The compiler
suite gained four statements on `Fin`, `Vec` and `LeNat`. All 109 theorems
replayed in all four JS stages. Both final artifacts matched, and 94 Elm
tests and 138 CLI tests passed. This step covers elimination in proofs.
Computational matching and executable erasure follow.

Equations now use the Elm expression parser for cases, lets, conditions
and pipelines. Recursive calls on a direct field become the corresponding
induction hypothesis. The other arguments stay fixed. The checked family
determines each free index's domain. Replacing explicit binders in two
compiler definitions and six proofs kept the entire certificate identical.
The ten new theorems include lookup on the actual generic context helper
with entries from an indexed vector and positions from a bounded index.
This still needs a correspondence result for machine integers. All 119
theorems replayed in each JS stage. The two final artifacts matched,
94 Elm and 158 CLI tests passed. Equations are checked in the core here.
The next step is to expose computational definitions to ordinary callers.

Computational equations with an ordinary representation now survive
erasure. The projection reads quantities and recursive fields from the
checked terms. The compiler compares each constructor field type against
its indexed declaration, then parses, solves and checks coverage on the
actual target module. Mixed modules use the canonicalizer's reference
graph. A pass with deferred callers cannot publish output. Projections
are excluded from lifting to avoid proving the emitted program in place
of the source. A declaration without an Elm representation remains
available in the logic. The evidence report identifies those declarations.

An optimized worker mapped over a vector and sent its elements to a port.
The exported Elm file produced the same values without the companion.
Another worker covered ordinary helpers, a linear definition, an ordinary
caller, a second checked definition and its consumer. Changing the helper
invalidated both the theorem and the build. The two original examples
still produced identical JS. All 94 Elm and 164 CLI tests passed. The
four JS stages replayed 119 compiler theorems and the final two matched
byte for byte. Reconstructing erased indices at ordinary calls, eliminating
unreachable cases in computations and proving projection correctness are
separate obligations.

Elm callers of indexed operations can recover an index from the types
of their checked arguments. The ordinary solved function type supplies
uniform types. The kernel checks the proposed complete application. A
named intermediate can also retain its inferred result index when the
erased signature agrees with Elm. The documented list of two booleans
now verifies strictly. An imported Elm helper changed to return its input
invalidates the theorem in the consumer. All 94 Elm and 166 CLI tests
passed, with the compiler's 119 statements unchanged.

C004 now includes computations whose fixed natural index forces a
constructor. The value recursor computes its result type by the length.
A proof can also specialize its predicate to the value, bringing other
variables that depend on the index into the corresponding branch.
A checked equation that takes a nonempty vector erases to a function
on the pair of head and tail. Ordinary Elm callers must supply that
pair. The checked language can use the original constructor. If the
fields cannot be recovered, the definition stays logical.

The kernel checks an application of the actual definition to a
reconstructed input, checks its normalized implementation and compares
them. Certificate v3 records the two terms, their type and which
definitions have no runtime projection. Replay checks the declaration
identity, constructor choice, projections in field order, quantities and
conversion. Versions 1 and 2 still replay with their original scope.
Two Boolean fields swapped together with a matching, wrong result still
fail replay. Parsing and printing the eventual Elm remain trusted.

Five new compiler laws cover reconstructing a nonempty context, lookup
at zero and lookup in the tail for both naturals and the production
helper. The build requires both context adapters. All 124 statements
passed each JS stage and the final stages matched. All 94 Elm and 171
CLI tests passed. A further test compiles the tutorial directly from
the syntax guide and observes its output.

### Higher universes and type-valued equations

The parser recognizes `Type n` and keeps `Type` as level zero.
Elaboration infers each parameter level, even for partially applied
families and mixed tuples. The kernel builds the requested instance
of a checked prelude family and checks its header, fields and indices.
It reserves the internal names. Only the corresponding equality
instances inherit the equality eliminator. Type-valued definitions
are checked and appear as logical definitions in the report.

Certificate v4 lets replay derive these instances from the pinned
prelude. The checker validates levels, arities and the constructed
telescope, and keeps the base family in its dependency report. Version
3 and earlier cannot use the new names. Five proofs in UniverseProofs
interpret `ULevel Nat` with a family of types, or transport a change of
representation. They use the live successor and maximum operations.
The interpretation assumes no global type of all types. This leaves
the machine representation and the general typing judgment to prove.

### Local proofs and controlled reduction

A `let` inside `by` names intermediate proofs, with an inferred type
for a direct term or a local signature for a nested proof. The kernel
checks each fact in context, then checks the entire let expression.
The certificate keeps its statement and its body. The independent
checker rejects even a tampered, unused fact.

A definition in `simp [outer, fact]` opens that definition during
normalization. All other definitions stay folded unless named. The
restricted environment is private to normalization and never changes
what the kernel can accept. Rewriting tries the original application
first. Goals and holes keep function names. Reduction failure is a
diagnostic. The `--proof-fuel` option controls tactic reductions and
finite case search, defaulting to 20000. Subcases share the search
budget. The kernel still checks each generated proof at its ordinary
limit. Fuel bounds individual reductions and quotation depth, without
claiming a bound on total work across the proof tree.

The commuting-context law in UniverseProofs uses inferred and typed
local equations, congruence, and selected unfolding. The build now
requires 130 independently replayed compiler theorems.

### Signed arithmetic and the portable range

`FormElm.Integer` implements binary arithmetic in ordinary total Elm.
`Digits` always starts with one, and `Whole` separates zero and the two
signs. Its 21 declarations have no foreign arithmetic. IntegerProofs
defines a separate natural interpretation. The proposition
`represents z x y` says that `z` denotes the difference between the
naturals `x` and `y`. The companion proves addition, subtraction,
comparison, equality and signed applications of `CoreRules.shiftWith`.
The 37 proofs include carries, borrows and movement across zero.
Changing the implementation of a carry, borrow, subtraction or strict
comparison in an isolated project causes a corresponding theorem to fail.

The elaborator can recover earlier theorem parameters from a supplied
proof. For example, `doubleBalance h` can read all three arguments from
`h : represents z x y`. It first preserves an already valid application,
then checks the fully elaborated candidate in context. Runtime functions
retain their previous argument rules.

`FormElm.Portable` converts host Int values and refuses magnitudes
above 9007199254740991. Property tests compare the model with host Elm
on both signs, including every boundary around 64 and powers of two.
The laws concern the binary code. Host conversion, exact intermediate
range and the mapping from a particular Elm arithmetic operation into
that code require separate evidence.

### Ordinary Elm integers and executable bounds

The compiler embeds the exact source of `FormElm.Integer` and checks it
under a private package identity before any user code. The build compares
all 21 embedded declarations with the ones used in IntegerProofs. Each v5
certificate carries both the old prelude and that checked program. Replay
pins their identities independently and continues to read v1 through v4.

Lifting uses the resolved Basics operators, solved integer types and exact
literal representation. Comparisons, negation, min, max, sums, differences
and ordered integer patterns lower to the signed model. Companion notation
uses decimal numbers, unary minus and the usual precedence. Existing Nat
operators continue to elaborate at Nat. A case that ignores its induction
hypothesis removes that binder by weakening, avoiding recursive computation
of every suffix when matching digits.

Elm checks intermediate ranges on lifted bodies and before runtime
projection, including unused arguments. Replay checks those ranges again
using BigInt and fresh variables. Both use local guards and let bindings.
Neither check assumes a particular input beyond the recorded interval.
The projection remains conditional on portable inputs and agreement of the
host operations with their checked models. The compiler now lifts 16 of
135 declarations in Kernel.elm, including listGet, previousIndex, levelSucc,
levelLeq and imax. The remaining declarations are visible in the evidence
report and prevent strict verification of the complete kernel.

### Collection operations and Elm notation

The v6 library loads `FormElm.Sequence` from ordinary Elm in the same
isolated package. Its 27 operations cover list traversal and folds,
Maybe, and Result. The offline interfaces obtain the signatures of these
operations from the checked source. Real projects keep the interfaces
resolved from their dependency graph. A user module or package cannot
take over the private identity. The build requires the library bodies
to match the reviewed sources and replays 197 theorems in six suites.

SequenceProofs checks 30 laws, including append associativity, reversal
twice, composition, early failure, and six connections to public Elm
spellings. Inference uses a lambda's known inputs and the parts of a
nested result determined by a constructor. An unresolved type may not
escape a temporary telescope. The kernel checks the completed application.
A type variable such as `e` can coexist with the default import Basics.e.
Rewrite matching ignores binder names while retaining binding positions,
domains, quantities, and indices.

The same companion produced identical checked declarations with standalone
and project interfaces. A generated equation and an ordinary Elm worker
ran through optimization. Three isolated changes to append, reverse and
filterMap broke their general laws.

### Text in imported programs

Version 7 checks 37 declarations from FormElm.Text. Character and string
literals go through the Elm parser, including escapes in proofs and case
patterns. The model represents strings as lists of Unicode scalars and
counts UTF-16 units for length. The executable comparison assumes valid
Unicode input. Isolated surrogates are rejected. Split requires a literal
separator that denotes one character. The general separator and slicing
at arbitrary UTF-16 offsets remain outside the model.

TextProofs reuses IntegerProofs and SequenceProofs. The gate checks the
dependencies again in the combined environment, with the same statement
and body checks. The single-constructor `destruct` tactic now uses the
same motive as `cases`. Proofs can name the letters without accessing a
private constructor. Version 6 certificates still replay.

All 110 Elm and 244 CLI tests passed. The 24 new statements bring the
seven suites to 221 theorems with zero assumptions. Optimized workers
ran both ordinary Elm and erased equations, including the U+FFFF boundary.
Tests build that expected value from its code point because the stock
test compiler misread its escape. Changing the separator broke the imported
claim. The evidence report now certifies 33 of 135 Kernel declarations
directly. Termination, mutual inductives and maps still limit that count.

### Local functions, patterns and structural equality

Local functions use the enclosing scope. The canonical type traversal
supplies their free type variables. Only fresh ones are generalized, and
each use recovers the arguments from the solved Elm type. The local
binding's level identifies its scheme. A single recursive helper uses
the same structural recursion check as a top-level function. Tuple and
record bindings use the ordered case compiler.

For a closed data type, Boolean equality compares constructors and fields
and follows the left value's induction hypotheses. Unknown fields, opaque
types, functions and nested recursive occurrences without a hypothesis
are rejected. `List.member` uses that comparison with the checked list
traversal. An expected Boolean in an equation selects a test. A claim
still denotes equality in Prop. The projection recovers Elm operators
only from their exact checked expansions.

All 110 Elm and 253 CLI tests passed. These include four invalid recursive
calls, optimized workers, repeated instantiation of a captured local
function, and a case that must keep its own branches. No existing source
or lifted body fingerprint changed. The direct reports now cover six of
eight Levels declarations and 34 of 135 Kernel declarations.

### Counting, arithmetic and universe names

Format v8 adds a checked library for list positions, inclusive ranges,
multiplication, decimal parsing and ASCII digits. The kernel checks
`CountProofs` against the ordinary Elm implementations. The build also
checks all eight declarations of `FormElm.Levels` directly, with laws
in `LevelNameProofs` for names outside the reserved namespace and tests
of canonical level names. Limiting decimal components to six characters
before parsing preserves canonical levels from 0 to 999999 and the Eq
level -1. Executable decimal parsing requires an input length at most
15 to bound intermediate values. The replay checker calculates its own
product and length bounds and rejects removing either guard.

Reduction now shares a forced argument's head in an applied case.
The default budget is 500000. A higher requested proof budget also
applies during conversion. A smaller tactic budget leaves routine
declaration checks at the default. A test exercises both outcomes on
the same decimal proof. The ordinary Elm and optimized worker tests
also cover negative ranges, multiplication and invalid signs.

The JS bootstrap reached a byte-identical fixed point. Nine suites
check 272 theorems with no assumptions. The ordinary source report
covers 36 of 139 Kernel declarations. Remaining obstacles include
maps, nested inductives and recursion across mutually dependent code.

### Mutually inductive declarations

Use Eco's strongly connected components for local type dependencies.
Canonical owners distinguish an imported type from a local type of
the same name. The graph follows expanded aliases and dependencies erased
from an indexed family. Check all headers in the preceding environment,
then check fields, universe bounds, uniform applications and constructor
indices with the entire family in scope. Publish all constructors at once.
Recompute positive parameter positions to a fixed point across the
component. A negative use hidden in one member must still prevent a
later type from using its neighbours as positive containers.

Version 9 records each member's group. Independent replay checks its
boundaries, derives positivity from the fields and refuses premature
references, non-uniform parameters and untrusted variance claims. The
older direct-field profile remains available for previous certificates.
Cases and inductions on direct fields continue to work. Joint induction
hypotheses and mutually recursive values are separate obligations.

The two families in the guide and their indexed example run in the
project tests. Deliberately changing a field, index, constructor or group
invalidates replay. The direct Kernel report now covers 43 of 145
declarations, including Value, Neutral and Closure. All 121 Elm and
281 CLI tests passed and the JS bootstrap reached a fixed point.
All earlier body fingerprints and reviewed claims stayed unchanged.

### Production syntax and binding boundary

The [term module](../compiler/src/FormElm/Kernel/Term.elm) owns the
de Bruijn syntax, lookup, traversal, shifts and simultaneous substitution.
The checker, elaborator, tactics, bridge and tests all use those same
definitions. Consumers of the compiler's internal Elm API now import term
constructors and operations from `FormElm.Kernel.Term`. No public Elm or
FormElm program syntax changed. This extraction keeps strict verification
at module granularity. No private helper is omitted from the checks.

This is a dependency refactor. The index laws remain checked. A proof of
the traversal over entire terms still requires the termination argument
for `mapVariables` and bounds for each intermediate index. All 121 Elm
and 281 command-line tests passed against the extracted implementation.

### Production binding operations and recursive calls

Strict verification now covers all thirteen declarations in
[Kernel.Term](../compiler/src/FormElm/Kernel/Term.elm). The single
replacement branch compares the index with the retained depth directly.
A shift outside the exact integer range returns an invalid index, which
lookup rejects. The range checker and replay both track bounds on a sum
from guards such as `i <= 9007199254740991 - delta`.

When the direct recursor is insufficient, the kernel checks top-level
function signatures in the original environment, checks all bodies
against opaque signatures and follows constructor fields around every
call cycle. It also follows checked higher-order traversals, including
the partial applications passed to `mapChildren` and `List.map`.
Only a successful group becomes transparent. Version 10 replay derives
the calls, checks every idempotent cycle for a strict decrease and
recomputes which arguments must expose constructors before unfolding.
The termination checker itself and source translation remain trusted.

[BindingProofs](../compiler/proofs/BindingProofs.felm) adds fifteen
claims including shift equations for all three binder forms and every
recursor field. Removing the depth increment, skipping recursor branches
or leaving an outer variable unchanged fails the corresponding proof
without consulting fingerprints. The whole-term inverse still needs
integer cancellation and induction through the nested lists.

The build checks 287 theorems in ten suites with zero assumptions. The
128 Elm and 302 command-line tests passed. Queue and Multiverse still
check 11 and 19 theorems respectively. The JavaScript bootstrap reached
a byte-for-byte fixed point.

### Cancellation at a variable

[IndexProofs](../compiler/proofs/IndexProofs.felm) proves 24 laws about
the very binary integers used by `Int` in lifted code. Qualifying a
constructor with `Int.` reaches the checked representation in a proof
unless an explicit import already owns that qualifier. The proofs cover
binary carries and borrows, reversing a difference, stepping across a
comparison and undoing a unit increment. Executable code still has to
satisfy the separate intermediate range check.

Seven more [binding claims](../compiler/proofs/BindingProofs.felm) use
those results. For all cutoffs and replacements, `cancelVar` proves the
requested equation on `Var i` when `0 <= i <= 9007199254740991 - 1`.
In the retained case, `i < d` keeps the variable under the binder. In
the shifted case the proof establishes `d < i + 1` before undoing the
shift. Replacing the inclusive overflow check with a strict inequality
breaks `stepIndex`. Replay compares identical syntax with its actual
local binder identities before trying expensive reductions.

The build checks 318 theorems in eleven suites with no assumptions.
All 128 Elm and 305 CLI tests passed. The final two JavaScript bootstrap
stages produced identical files.

### Whole-term cancellation

[BindingProofs.cancel](../compiler/proofs/BindingProofs.felm) and
`cancelList` prove the first production law by joint induction on
`CanWeaken` and `CanWeakenList`. Each variable must be in the range
0 through 9007199254740990. This stronger domain includes open terms.
No premise is needed on the replacement or cutoff in the mathematical
integer model. As usual the executable inputs have to fit in the exact
range. The depth increment saturates at the largest exact cutoff. A
valid context cannot bind a representable variable above that cutoff.

The constructors cover the twelve cases of `Kernel.Term`, including all
three binding positions, all fields of a recursor and the four quotient
syntax forms. Traversing quotient syntax uses no quotient principle.
The induction infers the other motive from an adjacent signature and
inserts checked calls on smaller fields. Both checkers validate the
signatures before assuming them locally, check each proof, and reconstruct
the call cycles before registration. Version 11 keeps joint proofs opaque.

Testing removes the increment under a binder. The unchanged `cancel`
script fails in the product case and the separate binder equations fail
too. These equations are important because using the same wrong cutoff
in both traversals could preserve an inverse law. Tests also check every
constructor against the predicate, supply a witness at the largest valid
index in a recursor, and reject negative and overflowing indices. The
derived rule for joint induction, the rest of the kernel, translation
and machine bounds still need their own soundness proofs.

All 128 Elm and 312 CLI tests passed. The build checked and independently
replayed 320 theorems in eleven suites with zero assumptions. Queue and
Multiverse checked and the last two bootstrap stages matched byte for byte.

### Symbolic universes

[NormalizationProofs](../compiler/proofs/NormalizationProofs.felm) imports
the [production normalizer](../compiler/src/FormElm/Universe.elm). Its
structural interpreter assigns a natural number to each variable. An
independent reader takes the maximum of the constant and the offset of
each present variable added to its assignment. For every expression and
assignment, `normalization` proves that the two agree. The binary digits
encode one plus an offset. The proof uses the arithmetic laws in
IntegerProofs, including carry, borrow and comparison.

`readSuccessor` and `readProduct` cover the sort operations, including
impredicative Prop. `instantiate` relates simultaneous substitution to
changing the assignment, including variables in the arguments themselves.
`order` proves a successful comparison is valid under every assignment.
`interpretedType` and `interpretedList` use the result for a family
`Nat -> Type u`. They exercise a compiler declaration at an arbitrary
universe, including congruence through the list type constructor.

Signatures bind their own level variables. Checked type parameters may
be inferred when omitted, subject to constraints from imported Elm code
and fixed indexed families. For a theorem the proposition determines
the levels before any proof runs. Concrete levels, constants and
intermediate successors must fit below 1000000. A declaration records
the extra room needed by each variable, including earlier declarations
it uses. This arithmetic, the kernel's scope check, the elaborator's
inference and the conversion from host integers remain trusted. The
arithmetic theorems themselves quantify over unbounded naturals.

Version 12 of the [certificate](../compiler/scripts/formelm-replay.js)
keeps closed levels numeric. A dotted level gives the constant followed
by variable offsets, with `_` denoting absence. The plain global name
denotes its all-zero instance. The checker rebuilds the abstract proof
and separately checks the instances in use by instantiating the raw
syntax and decoding it with fresh local variables. It rejects missing
binders, noncanonical levels and ill-typed instances. The indexed and
mutual declaration checkers still require closed levels for user-defined
families and recursive blocks. The checked primitive families and their
constructors and recursors can use abstract levels.

The earlier 320 statements are unchanged. BindingProofs now imports the
kernel term type with the new symbolic sort case. Tests compare inferred
and explicit declarations, their certificates and erasures, and execute
mixed programs. Independent changes to shifting offsets, taking the
maximum, choosing a parameter, computing a successor or product,
substitution and a comparison break the corresponding proofs.

The build checked 358 theorems across twelve suites and replayed every
certificate with zero assumptions. All 136 Elm and 334 CLI tests passed.
Queue and Multiverse verified, and the final two JavaScript bootstrap
stages produced identical output.

### Context lookup and shadowing

The production [context](../compiler/src/FormElm/Kernel/Context.elm)
holds names, quantities and semantic types alongside the values used by
closures. A variable in a term counts outward from the newest binder. A
free variable in a value keeps a level counted from the oldest binder.
`reverseIndex` converts in both directions after checking the bounds.
Inference, level diagnostics and quotation now share that operation.

[ContextProofs](../compiler/proofs/ContextProofs.felm) defines binding
independently by prepending an entry and either its definition or a
fresh neutral. It proves that `extendCtx` implements this operation when
the depth has room for a successor. [LookupProofs](../compiler/proofs/LookupProofs.felm)
defines `Aligned` by empty and extended contexts. Its `At` relation follows
binders, with no list indexing or subtraction in the rules. Every
successful entry lookup in an aligned context derives `At`. Conversely a
derivation recovers the entry, its value and both index conversions.
Adding a binder, including one with the same name, preserves the old
value at the next index. This establishes layout and reference identity.
Whether an entry has a valid type and its definition has that type
remain separate obligations.

The bridge expands imported record aliases before comparing retained
fields. Signature inference learns type parameters from checked aliases.
Implicit arguments recovered from a result now respect the head of an
application. The fields of an expanded record cannot stand in for the
arguments of the function that built it. The compiler checks the short
form `levelFor : At ctx i level entry -> reverseIndex ctx.depth i == level`
and nested uses of such evidence.

Changing the chosen level, dropping a let value or an environment slot,
changing the reflection formula or skipping the predecessor in lookup
breaks the corresponding proof. The previous 358 claims remain intact.
The build verified and independently replayed 399 theorems in 14 suites
with no assumptions. All 136 Elm and 340 CLI tests passed. Queue and
Multiverse verified and the JavaScript bootstrap matched byte for byte.

### The variable case of the independent rules

[VariableProofs](../compiler/proofs/VariableProofs.felm) defines three
typing rules for a variable. Proof use accepts any quantity without
consuming resources. Computational use accepts an unrestricted variable
with no consumption or a linear variable with exactly one use. The rules
use `At` and the quantity on the entry. They do not call the checker.
`inferSound` proves that each successful variable inference in an aligned
context derives one of these rules. `inferComplete` proves the converse.
The resource representation is a type parameter. The rules and proof work
for any empty value and singleton function. The caller uses Elm's `Set`.
Laws of that implementation and combining usages are separate obligations.

The [production variable cases](../compiler/src/FormElm/Kernel/Variable.elm)
also handle evaluation, neutral inference and quotation. Their three
success theorems start with an aligned context. They characterize the
results by derivations and account for returned fuel. Nonpositive fuel
returns `OutOfFuel`. For a parameter, evaluating and quoting recover the
original variable, and neutral inference recovers its type. A let evaluates
to the stored value instead. The index coverage proof includes negative
and out-of-range inputs. These results assume the alignment invariant,
including its depth bounds. Establishing that invariant at every call site
and typing all stored values remain part of the kernel theorem.

Mutations permitting erased computational use, assigning the wrong
linear level, returning different fuel, ignoring index reflection in
inference or quotation and accepting zero fuel all break the checked claims.
The build independently replayed all 425 claims across 15 suites without
assumptions. Queue and Multiverse and all 136 Elm and 347 CLI tests passed.
The final two JavaScript bootstrap stages matched byte for byte.

### Weakening and substitution preserve scope

[ScopeProofs](../compiler/proofs/ScopeProofs.felm) defines `Scoped limit d term`
independently of the traversal. An index must be between zero and `d - 1`
with `d <= limit`. A binder requires space for another entry. The joint
proof for `mapVariables` and its list traversal uses a relation between
input depth, output depth and cutoff. A client supplies proofs that each
variable maps into scope and that entering a binder preserves the relation.
This covers all twelve term constructors, including every list of a
recursor and all quotient syntax. No quotient principle enters the proof.

Write `M` for 9007199254740991. [DepthProofs](../compiler/proofs/DepthProofs.felm)
relates natural depths to the binary integer model. [CapacityProofs](../compiler/proofs/CapacityProofs.felm)
lifts scope to a larger limit and derives the cancellation premise for
any term scoped within `M`. The two clients of the traversal prove these laws.

* [Weakening](../compiler/proofs/WeakeningProofs.felm) by a nonnegative
  amount takes a term scoped at depth `d` with limit `M - amount` to
  depth `d + amount`. This holds for any cutoff.
* [Substitution](../compiler/proofs/SubstitutionProofs.felm) removes the
  variable under `cutoff` local binders. For nonnegative `base`, `budget`
  and `cutoff` with `base + budget + 1 <= M`, scope the replacement at
  `base` with limit `M - budget` and the body at `base + cutoff + 1` with
  limit `base + budget + 1`. The result is scoped at `base + cutoff`.
  `betaScope` specializes this to substitution at index zero.

The statements concern the kernel's actual `shiftAbove` and `substitute`.
Well-scoped output alone cannot rule out pointing to the wrong entry.
Typed substitution and agreement of the closure environments remain open.

The proof scripts can indent arguments below an existing tactic. Rewriting
can now find definitions beneath a binder without matching a local variable
outside its scope. A focused test checks all three substitution branches
at 2200 steps. Changes to binder depth, recursor indices, quotient fields,
the cutoff comparison, index movement or the lift of the replacement break
the relevant proofs. The 20 suites account for 480 independently replayed
theorems and no declared assumptions. All 136 Elm and 357 CLI tests passed.
Queue and Multiverse checked and the last two JavaScript bootstrap stages
matched byte for byte.

### Composing traversals of the kernel syntax

The production `mapVariables` now uses [`walk`](../compiler/src/FormElm/Kernel/Term.elm).
Its state is a cutoff, its variable rule is the supplied replacement
function and its binder rule is `depthUnder`. The previous scope,
cancellation and variable theorems keep their statements.

[FusionProofs](../compiler/proofs/FusionProofs.felm) proves two laws for
arbitrary states. Two walks agree with one when they agree on variables
in related states and the relation survives entering a binder. A walk
that fixes every index in an invariant set of states preserves the term.
Both proofs use joint induction on the actual `Term`, `RecApp` and
`List Term`. They do not assume scope or an index bound.

A joint proof can now name the changing parameters once in its equation.
Both local induction hypotheses and global theorems can recover arguments
determined by evidence. The explicit and inferred proofs of traversal
composition have identical checked declarations. Record aliases keep
their source field order, including the corresponding hypotheses. The
kernel and replay check the underlying recursor and every recursive call.

During weak head reduction the kernel now carries pending arguments through
a wrapper, a case result or a transparent alias. A newly exposed recursive
function still requires an actual constructor in each guarded position.
The argument being inspected has its own spine. Tests check both a complete
application and a blocked one. Swapping the function and argument of an
application or returning the wrong variable breaks both traversal laws.
The 21 suites check and replay 490 theorems without assumptions.
All 136 Elm and 364 CLI tests passed. Queue and Multiverse verified and
the final two JavaScript bootstrap stages matched byte for byte.

### Substitution as a simultaneous replacement

[ParallelProofs](../compiler/proofs/ParallelProofs.felm) gives a mathematical
meaning to renaming and substitution using the same `walk` as the kernel.
The equations fix the newest binder and lift older replacements. The four
composition laws apply to arbitrary maps on indices or terms, plus every
constructor of the production syntax. In particular `parallelBeta` proves
that transforming a dependent result after application agrees with
transforming both the result under its binder and the argument first.

[TraversalProofs](../compiler/proofs/TraversalProofs.felm) proves agreement
from the variable rule at each in-scope index and preservation of a relation
across a binder. [RenamingProofs](../compiler/proofs/RenamingProofs.felm)
uses it to identify `shiftAbove k n` with renaming for a nonnegative shift
at a valid cutoff, provided the input fits below the machine limit minus
`n`. [InstantiationProofs](../compiler/proofs/InstantiationProofs.felm)
identifies `substitute k [ x ]` with a simultaneous substitution at any
cutoff under the same headroom bounds as `substituteScoped`. At zero,
`betaMeaning` gives the exact substitution used in the application law.
The multi-element telescope case is separate.

A change that inserts a replacement without shifting breaks
`instantiateIndex`. Using an invalid index in `walk` breaks `agree`.
Dropping the lift from the mathematical substitution breaks `extendOlder`.
A real Elm project checks that omitting erased arguments after a subject or
between proofs leaves the checked declarations identical. All 368 CLI
and 136 Elm tests passed. Queue and Multiverse checked, the bootstrap
stages matched byte for byte and all 548 theorems across 25 suites replayed
without assumptions.

### Typed weakening and substitution

[TypingProofs](../compiler/proofs/TypingProofs.felm) defines `Derives`
independently of the checker for the erased dependent function fragment.
A signature records named types and optional bodies. The local context lists
types from the nearest binder outwards. The rules cover variables, closed
globals, sorts, cumulative universes, products, lambdas, application and
`let`. The signature is an input. A separate judgment must establish its
validity. Quantities survive in the syntax. Resource checking, conversion,
indexed elimination and quotient principles are outside this judgment.

[MembershipProofs](../compiler/proofs/MembershipProofs.felm) proves how
a type follows its variable under a binder.
[ClosedProofs](../compiler/proofs/ClosedProofs.felm) proves that a substitution
depends only on entries in scope, so a closed global type never changes.
[SortProofs](../compiler/proofs/SortProofs.felm) gives the level premises a
meaning at every universe assignment. It connects normalized successor,
product and ordering to those premises. The conversion between machine
integers and binary normal forms still needs a production proof.

Renaming and simultaneous substitution preserve derivations by induction
on the rules. In the application and `let` cases the result type contains
a substitution. The composition laws transport that type. When entering a
lambda, the newest variable remains bound and weakening transports each
older replacement. [TypedBindingProofs](../compiler/proofs/TypedBindingProofs.felm)
then proves `weakenTyped` and `substituteTyped` for the production functions
within the bounds of the scope proofs. These results transform both the
term and its type. They do not yet show that an inference run constructs
the corresponding derivation.

In `openIdentity` the type parameter is supplied by the older of two open
variables. It has index one in the domain and two in the result under the
lambda. Replacing that two with zero breaks the proof in a real project.
All five modules give identical certificates when the closed list, function
and constructor indices are inferred or written out. The build checked and
independently replayed 581 theorems in 30 suites without assumptions.
All 372 CLI and 136 Elm tests passed, Queue and Multiverse verified and
the last two bootstrap stages produced identical JavaScript.

### Proof automation and mapped lookup

The [automation results](formelm-proof-automation.md#held-out-benchmarks)
cover local simplification, induction, signed bounds, bounded search,
joint hypotheses and checked hole edits. All nine tuning proofs now fit
in nine lines. Both unseen list laws checked with `by auto`. The new
[lookup law](../compiler/proofs/LookupMapProofs.felm) needed an explicit
step at the predecessor index and missed the elapsed-time goal.
The gate now checks 644 claims in 32 suites with no assumptions. Search
produces ordinary terms and adds no rule to either checker.

### Shared compilation and isolated replay

At `137afe43b` the 32 suite closures contained 265 module occurrences but
only 43 distinct modules. The [build gate](../compiler/scripts/verify-formelm-self.js)
now verifies one strict, ordered batch with the candidate. It checks
the source and lifted program digests, the exact transitive imports and
all reviewed statements. The independent checker replays both that batch
and each suite separately in its reviewed dependency order. Only the
pinned prelude and checked arithmetic library can be shared implicitly.
No cache survives a change of compiler or input.

The first batch took 37.3 seconds including isolated replay. The build
checked all 644 theorems with zero assumptions. All nine gate tests passed.
In one, a first suite proves a fact that a second suite can also prove.
Replacing the second proof with a reference to the first is valid in the
full declaration stream. Isolated replay rejects that unimported reference.
The preceding bootstrap reached identical JavaScript and all 428 CLI tests
passed before the gate change.

### Changing arguments during induction

The [mapped lookup proof](../compiler/proofs/LookupMapProofs.felm)
is now `by auto`. Search can strengthen the induction hypothesis, then
instantiate it at a different index. It can also recover an index from
the result of a local implication while proving its premises separately.
A bound variable of that implication cannot escape. See the
[post-benchmark check](formelm-proof-automation.md#after-the-benchmark).

Automatic arithmetic keeps open signed comparisons symbolic, and a
callback named through an Elm type alias can be applied in a law.
No syntax or trusted rule changed. The production lookup mutation and
unsupported strict inequality still failed. All 136 Elm and 183 selected
CLI tests passed. The arithmetic suite also passed with the additional
conversion regression. Queue and Multiverse verified.

### Substitution under dependent binders

The 42 suites now cover 733 claims with no declared assumptions.
[TypedTelescopeProofs](../compiler/proofs/TypedTelescopeProofs.felm)
connects the production `substitute` to simultaneous substitution of
zero, one or many terms. Each argument has the type obtained by
substituting its predecessors. The result covers both the term and
its type within the stated scope and exact integer bounds. In
`openConstant`, supplying an outer type and value together beneath a
lambda leaves them at indices three and two. The environment proofs
cover variable lookup with fuel and quotation of a fresh neutral.

[ReductionProofs](../compiler/proofs/ReductionProofs.felm) proves
preservation for root beta and let reduction and their finite sequences
in the independent dependent function rules. General conversion and
congruence remain open. [SignatureProofs](../compiler/proofs/SignatureProofs.felm)
proves that fresh, closed, typed extensions preserve earlier derivations.
Its flat signature retains witnesses for opaque theorems and gives each
name a unique declaration. Connecting it to the kernel's actual environment
and registration code remains a separate obligation.

An incorrect beta or let rewrite used to expand an open substitution until
the verifier ran out of memory. When normalizing, siblings now spend the
same finite budget in order. The original counterexample reports both
failed tactics even with a 768 MB heap. Readback without unfolding retains
the existing per-path bound. Search also inspects the head of each side
of an integer comparison, so a case split can exclude positive fuel
without forcing the remaining binary arithmetic.

### Checking dependent arguments

The production kernel calls [Telescope.check](../compiler/src/FormElm/Kernel/Telescope.elm)
for recursor parameters and indices. The first 17 claims characterize
success in both directions and cover arity, erasure, order and failure.
The next 13 connect those traces to typed substitution. Binder domains
see the prefix in reverse order. Argument terms see the caller's context.
`specializeParameters` also requires well-formed binders, scope and the
individual callback laws in `Callbacks`. Proving those laws about the
full evaluator and checker remains open.

A single `by induction evidence` proves equal lengths across different
element types. Search opens a shared definition before attempting
congruence. A computed single-constructor proof can go straight into
`destruct`. The generated recursor still goes through ordinary checking
and replay.

### Closures, recursors and quotation

The kernel now uses the imported [application](../compiler/src/FormElm/Kernel/Application.elm),
argument list, spine, recursor and quotation code from the next nine suites.
The 119 new claims bring the total to 882. They cover closure opening,
left-to-right application, threading fuel through all recursor arguments,
constructor dispatch and retention of every field of a stuck recursor.
Quotation checks the corresponding order, first failure and fuel paths.
[ApplyFuelProofs](../compiler/proofs/ApplyFuelProofs.felm) proves a mutual
induction principle with two strictly smaller callback hypotheses and
an explicit nonpositive case.

[MeaningProofs](../compiler/proofs/MeaningProofs.felm) relates values
and saved environments to syntax. In `captured`, the argument and saved
value are arbitrary. The kernel reads the saved variable, which represents
the original term after opening the lambda. Application, let, lambda and
product cases use the stated smaller evaluations. The step relation is
a parameter for additional computations. The remaining work includes
proving the full evaluator dispatch, constructor computation, readback
under binders, conversion and the connection to environment lookup.
The wrapper functions in `Kernel.elm` still require a formal connection
to the imported code.

All four JavaScript compilers checked the 53 suites. The final two
outputs were byte identical. Ninja recorded 173.407 seconds for the
stock build and gate, then 361.123, 187.745 and 145.877 seconds for
the optimized stages including proof checks, and 0.094 seconds for
the comparison. The stock build was a separate invocation. Other tests
and proofs were running on the same machine. Use the paired performance
runs for speed comparisons.

### Measuring proof cost alongside correctness

Follow the [performance plan](formelm-performance.md) while developing
the kernel. Measure the compiler, independent replay and each bootstrap
stage separately. Compare a frozen corpus with the growing inventory,
plus controlled edits in disposable projects. A missing proof, changed
claim, stale dependency or unexpected success is a failed comparison.
Timing noise alone stays advisory. Publish the instrumentation, regression
checks and first measured optimization separately. Judge proof-writing
speed on new paired exercises with attempts, replay and faults included.

### Direct recursive fields

The first batch in the [kernel integration plan](formelm-kernel-integration.md)
landed at `0f1eeb11e` with 24 [claims](../compiler/proofs/DirectProofs.felm) about the imported
[implementation](../compiler/src/FormElm/Kernel/Direct.elm). Gathering and
reapplying the arguments reconstructs the term. The head is never an
application. Matching the family and dropping a full parameter prefix
returns the indices in order. A different family or a nonglobal head fails
the match. A matching short application returns `Just []`.

`Kernel.unrollApp` aliases `Direct.unroll`. The remaining wrapper equation
is `isDirectRecArgWithParams ind ty == Direct.classify ind.name
(List.length ind.params) ty`. Inspection and differential tests check the
wiring. The proof imports the helper, so the wrapper equation itself still
needs a formal connection. The kernel uses this result when checking and constructing minor types
and counting hypotheses in `terminationView`. The recursor now uses
`Direct.classify` in `Selected.computeWith`. Registration separately calls
`checkOccurrences` and `Rules.checkRecursiveUse` to reject nested uses,
wrong arity and nonuniform parameters. Using `indices` for an accepted
declaration requires those registration facts and valid context shifts.

The existing 882 statements and their reviewed bodies are unchanged.
Reversing the arguments, inverting the family match and taking the
prefix each broke the corresponding proof independently of the inventory.
The later recursor batch uses the field classification for minor selection.

All four JavaScript stages ran the full gate. Each checked 906 claims
in 54 suites with zero assumptions and independently replayed the batch
and all 54 closures. Ninja recorded 537.853, 752.114, 438.381 and 171.056
seconds under concurrent load, plus 0.054 seconds for the byte comparison.
The final two outputs matched. All 137 Elm and 472 CLI tests passed.
Queue checked 11 claims and Multiverse checked 19 with zero assumptions.

### Evaluation and unfolding

The 143 additional statements in 11 suites cover the production
[dispatcher](../compiler/src/FormElm/Kernel/Evaluation.elm), all four
quotient syntax forms, [global lookup](../compiler/proofs/GlobalMeaningProofs.felm),
guarded unfolding and application spines. The strict profile still excludes
proofs that use quotient principles. All 906 earlier statements and their
reviewed bodies are unchanged.

`Kernel.evalWithFuel` packs the saved environment and term into a job.
`EvaluationWork.issue` instantiates the same `Evaluation.dispatch` that
defines the direct step. `Kernel.runWork` returns a finished result or
loops on [`Work.next`](../compiler/src/FormElm/Kernel/Work.elm).
[Finite runs](../compiler/proofs/WorkProgressProofs.felm) have a unique
answer. A child run can execute under any pending stack, including when
it fails. [`executes`](../compiler/proofs/EvaluationWorkProofs.felm)
derives the direct step equation from the graph of those runs. Termination
and correspondence of the host loop with that graph remain obligations.
[`stepSound`](../compiler/proofs/EvaluationProofs.felm) requires correct
global lookup, evaluation and recursor reduction at smaller budgets.
The [recursor batch](#recursors-readback-and-conversion) connects both
recursive paths to the meaning of saved values and minor selection.

`whnfNeutralWith` uses `GlobalHead.head` for globals and
`ApplicationHead.spine` for applications. [`fromSpine`](../compiler/proofs/SpineHeadProofs.felm)
recovers the direct equation from delegation at every budget.
The global proof distinguishes a missing, opaque or blocked definition
from a failed guard, failed body and failed resumption. It assumes the
specified behavior of the callbacks supplied by the kernel.

The Elm bridge now follows function aliases for each supplied parameter
and rejects missing binders. With `type alias Check = Bool -> Bool` and
`ignore : Bool -> (Bool -> Bool) -> Check`, the definition `ignore _ f x = x`
previously lost its last lambda. A false source claim then replayed against
the wrong translation. [Regression tests](../compiler/tests/FormElm/Bridge.test.js)
check the optimized Elm result, the translated lambdas and rejection of the
false law. Recheck affected source with the fixed compiler. The 27 reviewed
Elm sources produced byte-identical certificates across the bridge fix.

All ten evaluator mutations failed at the named theorems independently of
the inventory. Optimized Elm agreed with the preceding kernel on 118,440
evaluations and 2,800 head reductions including errors and fuel. Seven
depth probes reached 32,768 levels each. These checks exercise the wiring
outside the formal boundary.

All four bootstrap compilers checked 1,049 theorems in 65 suites with
zero assumptions. Independent replay accepted all 66 certificates at each
stage. The full certificate was 65,310,429 bytes. The final two compilers
matched byte for byte (10,901,298 bytes).
All 140 Elm and 489 CLI tests passed, including the focused README and
alias checks. Queue and Multiverse checked 11 and 19 claims respectively.

### Recursors, readback and conversion

The evaluator at `d9995660e` supplies the first 1,049 statements. The
[inventory](../compiler/proofs/obligations.json) adds 798 statements in
58 suites. Every earlier theorem name remains. Of the earlier statements,
1,031 retain their exact types. The 18 in `WorkProofs`, `WorkProgressProofs`
and `EvaluationWorkProofs` now carry the output type of the shared stack.
Evaluation still returns a value and its remaining fuel.

**Recursion.** `Kernel.evalRec` resolves constructor metadata and starts
[RecursorWork.begin](../compiler/src/FormElm/Kernel/RecursorWork.elm).
The evaluator and recursor share `Work.next`. Both the direct equation
and the stacked implementation use `Recursor.dispatch`. The
[dispatch proof](../compiler/proofs/RecursorWorkProofs.felm) covers
branch selection, argument order, skipped hypotheses and failure.
A [four-step trace](../compiler/proofs/DispatchExampleProofs.felm)
runs a child and resumes its parent with one unit of fuel left.

Given finite executions for both callbacks,
[the two step equations](../compiler/proofs/ExecutionWorkProofs.felm)
follow. With a reading of the saved values,
[`savedResult`](../compiler/proofs/DispatchModelProofs.felm) relates a
successful evaluation to simultaneous substitution in the source term.
The empty environment needs no saved-value premise. The syntax relation
uses the supplied metadata. Registration must still validate that metadata
and connect the resulting computation to typing.

**Readback.** [Meaning](../compiler/proofs/MeaningProofs.felm) now includes
quotient types, representatives and suspended lifts and equalities.
Strict checking still excludes quotient principles.
[Evaluation and readback](../compiler/proofs/EvaluationReadbackProofs.felm)
compose for the bounded `Executor` and `Reader` with globals preserved
and enough room for fresh levels. The result follows the syntax relation
and returns the original readback budget. These are reference implementations.
The production reader retains its existing recursion and shares the list
and recursor operations. Connecting that traversal to the reference
reader remains open.

**Conversion.** `Kernel.convert` and `convertNoIrrel` now enter
[ConversionLoop](../compiler/src/FormElm/Kernel/ConversionLoop.elm).
`ConversionPlan.issue` and `ConversionWork.next` handle requests, including
retry after a neutral mismatch. The [loop proof](../compiler/proofs/ConversionPlanProofs.felm)
relates finite executions to the direct comparison equation in both
directions. [Successful comparison](../compiler/proofs/ConversionDispatchProofs.felm)
requires correct services and closure of the specified equality under
the head, binder, spine and neutral rules. Kernel callbacks now use
`GlobalType`, `NeutralType`, `BinderConversion.argument`, `Irrelevance`,
`RecursorHead` and `QuotientHead`. The host loops, service premises and
their connection to typed equality remain outside the proof.

**Checking.** The elaborator can infer an erased prefix from evidence
when a theorem is partially applied. It contracts applied motives while
matching that evidence. The kernel checks the resulting term. Independent
replay now shares unchanged subterms during substitution and compares
transparent, unguarded application aliases before expanding functions.
This lets replay compare the bounded executor to its defining application
without expanding every iteration. Opaque and guarded definitions keep
their previous restrictions.

An optimized differential check against `d9995660e` found no mismatch
in 368,640 typed and untyped comparisons, 118,440 evaluations or 2,800
head reductions. With the default budget, a chain of 124,998 recursive
constructors left four units. One more constructor returned `OutOfFuel`.

All four bootstrap stages checked 1,847 theorems in 123 suites with zero
assumptions. Each independently replayed the full 2,929 declarations
and every suite in isolation. The final two compilers matched byte for
byte (10,944,008 bytes). All 140 Elm and 495 CLI tests passed. Dropping
either continuation or opening a binder at the wrong depth broke the
corresponding proof without a fingerprint check. Queue and Multiverse
checked 11 and 19 claims respectively.

### Production loops and registration

At `b2ca5229e` the inventory reached 2,216 statements in 163 suites over
65 Elm sources. The 369 additions preserve every earlier statement. In the
preceding batch, specializing the extra answer type to `Value` recovers
the two previous work laws and eleven progress laws. Five evaluation
statements merely make that specialization explicit. All 798 additions
from that batch remain in the inventory.

**Execution.** The kernel uses the same [driver](../compiler/src/FormElm/Kernel/Driver.elm)
as the [finite-run proof](../compiler/proofs/WorkLoopProofs.felm).
Each level admits one transition and two smaller walks. At the physical
limit an unfinished computation fails. A successful result therefore
gives a finite trace. [ExecutionLoopProofs](../compiler/proofs/ExecutionLoopProofs.felm)
bounds the fuel returned by evaluation and recursor calls by induction
on the available layers. The induction does not require a trace for
the callbacks it is bounding.

**Readback.** [ProductionReadbackProofs.underSaved](../compiler/proofs/ProductionReadbackProofs.felm)
connects successful evaluation and quotation to computation after parallel
substitution. It needs the saved environment to represent that substitution
and the context to fit the reader budget. It uses the supplied constructor
resolver and preserves globals. The generic stack result covers both modes.
Tests against the previous optimized kernel matched 118,440 evaluations
and 2,800 head reductions. Neutral spines, lambdas and products reconstructed
at depth 8,192 in both modes. The checks also varied the budget around
the first success with a sibling following a binder.

**Conversion.** An unrestricted exposure service can refill a depleted
budget and make comparison retry indefinitely. [ProductionConversionProofs](../compiler/proofs/ProductionConversionProofs.felm)
establishes all five budget laws for the assembled services and finite
plans for ordinary and typed comparison. Its success results still require
safe service observations and closure of the chosen equality rules.
The independent checker compares a transparent unguarded wrapper with
its application by substituting each supplied parameter and checking
every remaining argument. Opaque wrappers and changes to any argument
are rejection cases. This avoids normalizing the driver on an open state.

**Checking.** [CheckingTypingProofs.registrationTyping](../compiler/proofs/CheckingTypingProofs.felm)
uses the three successful calls of the production proposition check.
It derives the original claim and proof given service wiring, context
alignment, inference at the queried terms and the stated formation,
exposure, evaluation, comparison and opening laws. The independent
judgment admits conversion under binders, unfolding of visible bodies
and the specified natural recursor. Its beta, alias and `leNatZero`
examples use small signatures. The general recursor and all inference
cases remain open.

**Registration.** [Registration.register](../compiler/src/FormElm/Kernel/Registration.elm)
is the record update used by `Kernel.checkTheorem`.
[ValidStateProofs.preserve](../compiler/proofs/ValidStateProofs.felm)
requires local scope and typing, the expected value's meaning, namespace
and storage laws. It preserves validity for that exact update, including
prior entries and the original syntax. One history view fixes both the
definition decoder and raw lookup across a [mixed trace](../compiler/proofs/MixedHistoryProofs.felm).
The checked base, initialization, concrete dictionary, set, universe and
constructor metadata laws still require proofs. This result does not
establish unconditional acceptance soundness, logical consistency, Elm
source correspondence or backend preservation.

### Scope, scheme bounds and reuse of a stored theorem

At `2c1a8b3f1` the inventory contains 2,301 statements in 175 suites over 69 Elm sources.
The 85 additions preserve the previous 2,216 statement types. The changes
to the existing indexed rules are typed zeta and the zero and successor
equations for a natural recursor with its specified branch binders.

[TheoremCheck.check](../compiler/src/FormElm/Kernel/TheoremCheck.elm)
is the implementation called by `Kernel.checkTheorem`. It preserves a
failed registration's diagnostic. A success also checks the scope of both
original terms. [BoundedCheckingProofs](../compiler/proofs/BoundedCheckingProofs.felm)
obtains room for each lambda from that syntax. An aligned context at the
depth limit need not support another binder. An open local fact still
uses its supplied context.

[TheoremSoundnessProofs.preserve](../compiler/proofs/TheoremSoundnessProofs.felm)
uses the production sort, evaluation and checking calls in the original
environment. It derives typing and validity of the actual returned state
given a valid input, table laws, context alignment, the remaining semantic
laws and inference at the queried terms. The namespace miss and validity
give the missing old bound needed when a declaration leaves the bounds
unchanged. At positive arity [the write](../compiler/proofs/SchemeWriteProofs.felm)
collects offsets from both the claim and proof.

[TheoremReuseProofs.preserve](../compiler/proofs/TheoremReuseProofs.felm)
needs no inference or conversion hypothesis. It covers an earlier theorem
read by its unspecialized name with no bound entry and used at its exact
statement. Its original typing survives signature inclusion. A bare
polymorphic reference instead [selects zero levels](../compiler/proofs/SchemeReadProofs.felm).
The raw declaration still contains its symbolic type.

[Typed zeta](../compiler/proofs/LetTypingExampleProofs.felm) checks the value,
the original scope and the body after capture-free substitution. The
[predecessor example](../compiler/proofs/PredNatExampleProofs.felm) checks
the body of `predNat` and both branches of `leNatPredLe` in a small signature.

### Theorem storage and locally checked instances

The reviewed inventory adds 122 statements for a total of 2,423 in 190
suites over 72 Elm sources. It retains every statement type from
`2c1a8b3f1`. The new source entries are `Primitive`, `NameTable` and
`TheoremStore`. Removing `asTerm` from the lifted `GlobalType` leaves the
prior program. The indexed rules add `FamilyScope`, `ByProofArgument`
and `TheoremWrite` while preserving the earlier constructors.

`Kernel.checkTheorem` unwraps the environment, calls
[TheoremStore.check](../compiler/src/FormElm/Kernel/TheoremStore.elm)
and wraps the returned state. This connects the production namespace and
bound collector to `TheoremCheck.check`. [TheoremStoreProofs.tables](../compiler/proofs/TheoremStoreProofs.felm)
proves the seven update and decoding laws for the statement, level bounds,
quotient mark and theorem event. The [table proof](../compiler/proofs/NameTableProofs.felm)
allows arbitrary bucket routes. It covers collisions and prefix paths.
The certificate reads the original declaration directly. Proof search still
enumerates one latest entry per key in lexical order.

[StoreSoundnessProofs.preserve](../compiler/proofs/StoreSoundnessProofs.felm)
derives typing of both original terms and preserves validity of the exact
post-state given validity, alignment, the bounded service laws and inference
at the queries made by the checker. Its `reuse` result discharges the checking
premises for a previous monomorphic theorem at its stored statement. It
requires the same bare key, absence of a bound and the successful lookup.
The [history](../compiler/proofs/InstanceHistoryProofs.felm) records a new raw
binding after the independent judgment checks the proof against the old
signature. The [readback proof](../compiler/proofs/InstanceReadbackProofs.felm)
retains the earlier declaration and its original typing through later writes.

[EqualityRegistrationProofs](../compiler/proofs/EqualityRegistrationProofs.felm)
permits a local pair of checked `Eq` and `Refl` instances at one positive level.
The level, raw owners, canonical spelling, distinct keys and freshness are
checked together. Neither key enters the raw signature. A second declaration
can reuse the first by name. [GlobalUseProofs](../compiler/proofs/GlobalUseProofs.felm)
also traces a different goal through the original global lookup, evaluation
and comparison. Its two semantic premises hold for the
[beta wrapper](../compiler/proofs/GlobalUseExampleProofs.felm).

The new [proof argument rule](../compiler/proofs/ProofTransportProofs.felm)
checks both arguments against the same proposition in the same context,
with a formed family, two formed instances and room for substitution.
It leaves context-free equality unchanged. [Variable inference](../compiler/proofs/VariableTypingProofs.felm)
uses the actual context lookup and a one-binder weakening law.

The universal result remains open. A single checked pair cannot cover
proofs at multiple levels or general polymorphic references. The remaining
work includes general inference, typed comparison and readback, the host
implementations of the service laws, and the checked initial history with
its actual inductive, constructor and definition metadata. No result here
establishes logical consistency, correspondence with Elm source or
preservation by a backend.

## Review decisions

The first read-only review covered the frozen plan at `de9e5ab9` with
baseline ID `ac0e8fffac5353a1c35b1a1ab814601a63d5ec66`. It identified six
high and four medium issues. Sections 1 and 2 now front-load replay and
candidate publication (C005, C009). Sections 3 to 5 separate algebraic rules
from their machine representation and order the language prerequisites
before typed weakening (C001, C002, C007). Section 4 adds identity, executable
erasure, transitive body invalidation and refinement migration (C003, C004,
C008, C010). Section 7 separates the two real compilation paths (C006).
The review inspected code and configuration. It did not run the build or
audit foreign lowering internals. Each decision needs executable evidence.

The second pass found five high and two medium issues. Sections 4 to 6
now cover closure semantics and the neutral inference bug (C011, C012),
compiler data and language prerequisites, proof visibility and project
modes (C013 to C015), controlled reduction and frontend trust (C016,
C017). It inspected the implementation and tests without executing them.

The third pass raised five high and one medium issue. The inventory, replay
and independent dependency report address evidence identity (C018).
The plan now brings cross-module instantiation, conversion and binder
hygiene forward (C019 to C021) and makes foreign assumptions and strict
evaluation explicit (C022, C023). These findings need individual regression
tests on the implementation.

The fourth pass identified three high issues. A suspended impossible
computation must not discharge the enclosing closure's obligations (C024).
Section 4 separates the type and value namespaces and specifies a narrow
proof-only scope for private helpers (C025, C026). The baseline ID above
is a digest of the frozen input, separate from the repository revision.

The fifth pass found two high issues and one medium issue. Sections 4,
5 and 7 address C027 to C029. Five independent read-only runs of AGY
Gemini 4 Neon at `xhigh`, the CLI's maximum effort, reached the five-pass
limit. They found 10, 7, 6, 3 and 3 distinct issues respectively, with
21 high and 8 medium overall. The fifth pass still had findings. None of the
reviewers changed code, compiled the repo or checked foreign lowering
internals. The implementation and test results above are separate work.

<details>
<summary>All 29 review findings, with original plan line numbers</summary>

### Pass 1

* **C001**, high, line 50. Move proofs about typed substitution after the definition of typing. Start with the index operations the bridge can lift.
* **C002**, high, line 61. Define motives that depend on the indices and hypotheses for recursive fields before proving properties of `Vec` and `Fin`.
* **C003**, high, line 39. Carry module and package identity through the kernel. Two imports can expose unrelated declarations with the same name.
* **C004**, high, line 88. Validate the erased signature and exhaustiveness of every indexed operation. An erased empty vector can otherwise reach `head`.
* **C005**, high, line 105. Check ordered declarations and the actual prelude independently at every build. The proof bodies used to disappear.
* **C006**, high, line 131. Separate the erased JS chain and typed MLIR chain. Neither covers the other or the foreign lowering.
* **C007**, medium, line 57. Bound exact integer claims to inputs and intermediates representable on each backend. JS and 64-bit machine addition differ outside the shared range.
* **C008**, medium, line 77. Recheck imported bodies on cache hits. An unchanged interface can hide a changed result.
* **C009**, medium, line 43. Gate every candidate binary, including later bootstrap stages. The old entry wrapper cannot establish which compiler did the checking.
* **C010**, medium, line 83. Require a precise predicate and collect contracts before walking callers. A function called `push` can return an empty queue.

### Pass 2

* **C011**, high, line 97. Relate levels to indices, closures to substitutions and evaluation to quotation. A syntactic weakening lemma covers only part of this.
* **C012**, high, line 99. Preserve the original context and budget in neutral inference. Dropping either can let an open equality reduce incorrectly.
* **C013**, high, line 79. Inventory the actual compiler language. Text, composite equality, containers, destructuring and mutually defined data need their own semantics.
* **C014**, high, line 76. Give modules a separate proof interface. Ambiguous extensions, imported proof syntax and parser errors must have a single interpretation.
* **C015**, high, line 73. Respect source roots, package options and output modes in both the standalone CLI and build. Compiler projects have two different roots.
* **C016**, medium, line 69. Provide controlled reduction and reusable lemmas. Full normalization of a nested goal can consume the budget before a proof step.
* **C017**, medium, line 121. State frontend trust. A theorem on canonical code assumes that parsing, solving and effects gave it the meaning that ships.

### Pass 3

* **C018**, high, line 36. Bind the reviewed type, body, dependencies and assumptions to each claim. A tautology with the same name used to pass.
* **C019**, high, line 40. Infer omitted type arguments across module boundaries. Report failed shape registration. The queue example exposed a missing instantiation.
* **C020**, high, line 99. Compare both domains and quantities during eta. Compare proof indices with their dependent types. Inspect later parameter types for negative occurrences.
* **C021**, high, line 122. Keep recursive case selection and bindings consistent with ordinary Elm. A valid catch-all failed, while Elm itself rejected the proposed shadowing counterexample.
* **C022**, high, line 81. Make foreign assumptions explicit. A proof about a pure helper alone says nothing about kernel-backed data structures or effects.
* **C023**, medium, line 123. Distinguish short circuiting from strict application. Erasing an unused argument requires knowing that evaluating it terminates.

### Pass 4

* **C024**, high, line 99. Prevent a delayed contradiction from excusing a missing linear use. Preserve immediate field binders of recursor branches.
* **C025**, high, line 79. Give types and values distinct identities. Elm permits a constructor with the same name as its type, including a record alias constructor.
* **C026**, high, line 98. Make private helpers available only to the intended local proofs. An ordinary public import cannot name an opaque constructor.

### Pass 5

* **C027**, high, line 80. Allow companion termination evidence before deciding a recursive group. Threaded fuel needs a bound on the value returned by each callback.
* **C028**, high, line 100. Include opaque families, quotient rules and guarded open equality in the specification. Record the metatheory needed when a reduced type exposes a binder.
* **C029**, medium, line 130. Identify the exact active JS mode, engine and pass configuration. Enabling another optimization can invalidate a composition theorem.

</details>

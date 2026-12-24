<p align="center">
  <img src="assets/formelm-logo.svg" alt="" width="108" height="108">
</p>
<h1 align="center">FormElm</h1>
<p align="center"><strong>Write Elm. Prove what it does.</strong></p>
<p align="center">
  <a href="docs/formelm-syntax-todo.md">Language guide</a> ·
  <a href="examples/formelm">Examples</a> ·
  <a href="compiler/proofs">Compiler proofs</a> ·
  <a href="zed-formelm">Zed</a>
</p>

Keep your implementation in `.elm`. Import it from a `.felm` companion
and prove a property of the actual code. Your app keeps its Elm imports
and tools. Proofs disappear before execution.

## Push, then pop

**`src/Stack.elm`** is ordinary Elm.

```elm
module Stack exposing (pop, push)


push : a -> List a -> List a
push x xs =
    x :: xs


pop : List a -> Maybe ( a, List a )
pop xs =
    case xs of
        [] ->
            Nothing

        x :: rest ->
            Just ( x, rest )
```

**`src/Stack/Proofs.felm`** states one law for every element and every stack.

```elm
module Stack.Proofs exposing (..)

import Stack exposing (pop, push)


theorem roundTrip : (x : a) -> (xs : List a) -> pop (push x xs) == Just ( x, xs )
roundTrip x xs =
    by refl


theorem appendEmpty : (xs : List a) -> xs ++ [] == xs
appendEmpty xs =
    by auto
```

`refl` works because both sides compute to the same value. Change `pop`
to return `Just ( x, [] )` and the proof fails.

[`auto`](docs/formelm-syntax-todo.md#automatic-proofs) finds the induction
on `xs`. The empty case computes directly. For a nonempty list, FormElm
uses the same law on the tail. You can also write `by induction xs` or
give the [cases](docs/formelm-syntax-todo.md#induction) yourself.
See [what it solved](plans/formelm-proof-automation.md#held-out-benchmarks) on new proofs.

Stuck on a step? Write `by ?next`. The [CLI and Zed](docs/formelm-syntax-todo.md#inspect-a-goal)
show the goal, what you know and a checked replacement when one works.
The file fails until you fill the hole.

## Try it

From the repository root, build the JavaScript front end and check the
[compiler's universe rules](compiler/proofs/UniverseProofs.felm). You'll
need Node.js, CMake and Ninja.

```sh
cmake -S . -B build -G Ninja -DECO_FRONTEND_ONLY=ON
cmake --build build --target guida
node compiler/bin/index.js verify compiler/proofs/UniverseProofs.felm --strict --certificate=proof.json
node compiler/scripts/formelm-replay.js proof.json
```

For the stack example, save both files in an Elm project and pass the
companion's path to `verify`. FormElm follows local imports. `--strict`
rejects uncertified declarations and quotient assumptions. Use
`--report=evidence` to see what was checked.

## Put a guarantee in the type

```elm
type Vec a : Nat -> Type
    = VNil : Vec a Zero
    | VCons : (0 n : Nat) -> a -> Vec a n -> Vec a (Succ n)


head : Vec a (Succ n) -> a
head xs =
    case xs of
        VCons x _ ->
            x


theorem first : (x : a) -> head (VCons x VNil) == x
first x =
    by refl
```

The length rules out the empty case. FormElm infers `n` and erases it
at runtime. A `1` marks a value that must be used exactly once. Companions
can run code and import each other. An ordinary Elm module can use the
[exported code](docs/formelm-syntax-todo.md#leave-out-an-impossible-case),
where `head` takes a pair, and never needs to import a companion.

[Types](docs/formelm-syntax-todo.md#mutually-recursive-types) and
[functions](docs/formelm-syntax-todo.md#mutually-recursive-functions)
can refer to one another, even through a list. FormElm checks that every
recursive cycle gets smaller.

Explore the [verified queue](examples/formelm/verified-queue-app/src/VerifiedQueue.felm)
for preconditions and induction, or [Multiverse](examples/formelm/multiverse-verified/src/VerifiedMultiverse.felm)
for access policies and state transitions.

## Can FormElm verify itself?

The [first goal](plans/formelm-proof-priorities.md) is to prove that every
theorem the kernel accepts follows from independent typing rules.

The [binding proof](compiler/proofs/BindingProofs.felm) imports the kernel's
own functions. Make space for a variable, then substitute it away.
You get the original term back.

```elm
theorem cancel :
    (term : Term)
    -> CanWeaken term
    -> (cutoff : Int)
    -> (replacement : Term)
    -> substitute cutoff [ replacement ] (shiftAbove cutoff 1 term) == term
```

`CanWeaken` means every variable index is nonnegative and has room to
grow by one. [Joint induction](docs/formelm-syntax-todo.md#joint-induction)
covers binders, recursor records and their lists of subterms.
In the [scope proofs](compiler/proofs/ScopeProofs.felm), two lines of
`by induction scope` cover all 14 cases for terms and lists.

Supply a type `a`, then a value `x : a`. Inside `\y -> x`, the new name
`y` can never capture `x`. [Typed substitution](compiler/proofs/TypedTelescopeProofs.felm)
and [closure application](compiler/proofs/MeaningProofs.felm) explain
why. The [argument checker](compiler/proofs/TelescopeSoundnessProofs.felm)
uses earlier values to determine later types. The proofs state what
checking and evaluating each smaller expression must guarantee.

Take `f (g x)`. The evaluator saves the call to `f` while it computes
`g x`. If that fails, it drops the pending call. The [stack proof](compiler/proofs/WorkLoopProofs.felm)
recovers a finite run from a successful production call. The
[evaluator proof](compiler/proofs/ExecutionSoundProofs.felm) covers both
terms and recursive calls under explicit rules for globals and reduction.

For a recursive field `Vec a n`, the [kernel](compiler/proofs/DirectProofs.felm)
drops the parameter `a` and keeps the index `n`. If a case expression
is waiting for its input, the evaluator [keeps every branch](compiler/proofs/RecursorProofs.felm).
[Readback](compiler/proofs/ProductionReadbackProofs.felm) gives each binder a
fresh variable. When it preserves globals, it restores the caller's fuel.
The [conversion stack](compiler/proofs/ProductionConversionProofs.felm)
can retry after unfolding a definition. Its callbacks cannot refill the
budget. The meaning of a successful comparison still depends on their
semantic rules.

The independent [typing rules](compiler/proofs/ConversionTypingProofs.felm)
can derive an [unreduced claim](compiler/proofs/ConversionTypingExampleProofs.felm).
[Registration](compiler/proofs/TheoremSoundnessProofs.felm) keeps the original
claim and earlier declarations under explicit inference, conversion and
storage laws. When a proof names an [earlier monomorphic theorem](compiler/proofs/TheoremReuseProofs.felm)
at its exact statement, the history supplies the typing evidence directly.

The [universe proof](compiler/proofs/NormalizationProofs.felm) shows
that simplifying a level preserves its meaning for every assignment
of the variables. FormElm [infers the levels](docs/formelm-syntax-todo.md#leave-universe-levels-implicit)
so `keep : (1 x : a) -> a` works on both `True` and `Bool`.

The build checks **2423 theorems in 190 suites** and independently replays
the batch and each suite with no declared assumptions. The kernel now uses
the [proved table operations](compiler/proofs/TheoremStoreProofs.felm)
to register a theorem. General acceptance soundness and preservation
through compilation remain open.
Explore the [reviewed statements](compiler/proofs/obligations.json),
[trust boundary](plans/formelm-self-verification.md) and
[cost of checking proofs](plans/formelm-performance.md).

Built on Rupert Smith's [Eco](https://github.com/eco-lang/eco-compiler),
Guida and Evan Czaplicki's Elm compiler. See [Eco's architecture](THEORY.md)
and [build targets](docs/build-targets.md).

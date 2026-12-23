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
- [x] Explore stronger signatures for imported Elm functions in companion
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
keep : (1 x : a) -> a
keep value =
    value


theorem keepsTrue : keep True == True =
    by refl


theorem keepsValue : (b : Bool) -> keep b == b
keepsValue b =
    Refl Bool b
```

Here `a` occupies a type position. FormElm inserts `(0 a : Type)` at
the front of the signature. You can still write that binder yourself.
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

## Borrow a signature

Keep the module name on an imported contract. It distinguishes the contract
from a new definition, even when you also expose the function unqualified.

```elm
import Queue exposing (Nat(..), Queue, peek0, pop)


Queue.peek0 : (q : Queue Nat) -> Nat
    requires pop q /= Nothing


firstOrZero q =
    case pop q of
        Nothing ->
            Zero

        Just _ ->
            peek0 q


theorem peekWhenPresent :
    (q : Queue Nat)
    -> (x : Nat)
    -> (rest : Queue Nat)
    -> pop q == Just ( x, rest )
    -> peek0 q == x
peekWhenPresent q x rest found =
    by
        rewrite found
        refl
```

The signature must match a certified definition. Use a proposition or a
`Bool` on the indented `requires` line. The slash in `/=` is Elm's familiar
inequality. Inside a proposition it means that equality leads to a
contradiction. An unqualified, bodyless Elm annotation would hide a
missing equation. A type alone cannot say which argument needs a check.
This is why `requires` has a meaning only on a contract line and remains
a legal value name in Elm. Keep `refine peek0` for local contracts.
The original form without a predicate checks nonemptiness of a list or
a product of two lists of the same type.

The branch in `firstOrZero` establishes the precondition. A proof about
`peek0` can also describe its total behaviour outside that precondition.
An unsaturated use such as `List.map peek0` cannot carry evidence for each
element. Write a function that handles the empty case first.

The check covers the union of the supplied modules and their local imports.
A different client that is absent from that graph is outside the check.
A certificate records the predicate, each application and its path facts.
Replay checks the proof under those hypotheses. Extracting those facts from
the original program still depends on the compiler.

## Mutually recursive types

Write each declaration once. FormElm follows references through aliases,
records and containers to find the types that depend on one another.

```elm
type Expr
    = Literal Bool
    | Block (List Statement)


type Statement
    = Return Expr
    | Branch Expr (List Statement)


unwrap : Statement -> Expr
unwrap stmt =
    case stmt of
        Return e ->
            e

        Branch e _ ->
            e
```

A `Block` contains statements and each statement contains an expression.
The kernel checks both headers before checking either set of constructors.
A list is safe here because its element occurs only in positive positions.
A field of type `Expr -> Bool` in `Statement` would put `Expr` in a
function's input and invalidate the whole group. Hiding the input behind
an alias has the same result. Recursive references must preserve the
type parameters in their original order.

The same rule applies to indexed families. Here the number of elements
determines which constructors are possible.

```elm
type Even a : Nat -> Type
    = EmptyEven : Even a Zero
    | MoreEven : (0 n : Nat) -> a -> Odd a n -> Even a (Succ n)


type Odd a : Nat -> Type
    = MoreOdd : (0 n : Nat) -> a -> Even a n -> Odd a (Succ n)


theorem onlyEvenEmpty : (xs : Even a Zero) -> xs == EmptyEven
onlyEvenEmpty xs =
    by
        cases xs
        case EmptyEven -> refl
```

## Mutually recursive functions

Use ordinary top-level Elm functions. Each trip around a cycle has to
make progress. Here each call consumes one element.

```elm
evenLength : List a -> Bool
evenLength items =
    case items of
        [] ->
            True

        _ :: rest ->
            oddLength rest


oddLength : List a -> Bool
oddLength items =
    case items of
        [] ->
            False

        _ :: rest ->
            evenLength rest
```

One function can pass its input unchanged if the other always makes it
smaller. FormElm follows constructor fields, including lists traversed
by `List.map`. A call on the original list in both branches would fail.
The kernel and the independent checker each reconstruct these calls.
Neither needs a new declaration or a termination annotation.

## Automatic proofs

Start with `by auto`. It tries local facts, computation and smaller
rewrites first. It can apply constructors and earlier theorems, prove
integer bounds, use a contradiction or induct on a variable blocking a
recursive call.

```elm
theorem keepEverything : (xs : List a) -> filter (always True) xs == xs
keepEverything xs =
    by auto
```

Here the recursive call to `filter` needs to know whether `xs` is empty.
FormElm splits the list and uses the induction hypothesis on its tail.
The [compiler proof](../compiler/proofs/SequenceProofs.felm) imports the
implementation. A change that drops the first matching element breaks
the proof.

A recursive call can change another argument too. In
[`lookupMapped`](../compiler/proofs/LookupMapProofs.felm), looking up
an entry in the tail uses the previous index. FormElm can let the
index vary in the induction hypothesis and split on a shared
`Maybe` result. You can still write `generalize index as i` and
choose the cases yourself.

Each success produces a term that the kernel checks. A failed search
leaves the claim open. Try naming the induction variable, writing a
single step before `auto`, or choosing a tactic such as
[`omega`](#integer-arithmetic) directly.

## Induction

Start with the value you want to take apart. This is the complete
[`appendEmpty` proof](../compiler/proofs/SequenceProofs.felm).

```elm
theorem appendEmpty : (xs : List a) -> append xs [] == xs
appendEmpty xs =
    by induction xs
```

The empty list reduces to itself. In the other branch, the two lists
have the same head. The induction hypothesis equates their tails.
You can still write both cases yourself.

```elm
appendEmpty xs =
    by
        induction xs
        case Nil -> refl
        case Cons x rest ih ->
            cong (Cons x)
            exact ih
```

If FormElm gets stuck, it shows the first unsolved case, what you know
there, and a case split you can edit. Once you supply a case, cover every
possible constructor. A missing case needs a proof that it is impossible.

## Joint induction

A recursive field can contain a list of smaller values. For instance,
`Trees.elm` can copy every leaf of a tree.

```elm
type Tree a
    = Leaf a
    | Node (List (Tree a))


copy : Tree a -> Tree a
copy tree =
    case tree of
        Leaf x ->
            Leaf x

        Node children ->
            Node (List.map copy children)
```

In a companion, import `Trees exposing (..)` and put the two inductions
next to each other. The two signatures describe what to prove for a
tree and what to prove for a list of trees.

```elm
theorem copyTree : (tree : Tree a) -> copy tree == tree
copyTree tree =
    by induction tree


theorem copyChildren : (trees : List (Tree a)) -> List.map copy trees == trees
copyChildren trees =
    by induction trees
```

FormElm pairs each recursive field with the right hypothesis. The kernel
and the replayer both check that the calls go to smaller values. You can
still spell out either proof when a case needs more information.

```elm
theorem copyTree : (tree : Tree a) -> copy tree == tree
copyTree tree =
    by
        induction tree
        case Leaf x -> refl
        case Node children ih ->
            cong Node
            exact ih


theorem copyChildren : (trees : List (Tree a)) -> List.map copy trees == trees
copyChildren trees =
    by
        induction trees
        case Nil -> refl
        case Cons tree rest first others ->
            simp [ first, others ]
```

Name the fields first, then the hypotheses in field order. The `Node`
case gets `ih` for the whole list. In `Cons`, `first` proves the property
for the first tree and `others` proves it for the remaining list. Put any
arguments that vary in recursive calls after the induction subject.
Name them once in the theorem equation or introduce them in each branch.
Ordinary `cases` only supplies fields.

A record alias can be an induction subject too. Use its constructor and
name the fields in Elm declaration order. The [composition proof](../compiler/proofs/FusionProofs.felm)
uses `case RecApp` to reach the lists inside a recursor. In `fuse t law`,
`law` determines the types and states of the traversals. Each branch
inherits it. Under a binder, `body (atBinder law)` uses the same hypothesis
with the new states.

The [scope proofs](../compiler/proofs/ScopeProofs.felm) use this same
one-line induction on two indexed families. The recursor case needs five
hypotheses, including three for lists. FormElm infers their arguments
from the goal and uses the earlier `under` lemma when crossing a binder.

## Work with indices

```elm
type Vec a : Nat -> Type
    = VNil : Vec a Zero
    | VCons : (0 n : Nat) -> a -> Vec a n -> Vec a (Succ n)


singleton : a -> Vec a (Succ Zero)
singleton x =
    VCons x VNil


theorem onlyEmpty : (xs : Vec a Zero) -> xs == VNil
onlyEmpty xs =
    by
        cases xs
        case VNil -> refl


map : (a -> b) -> Vec a n -> Vec b n
map f xs =
    case xs of
        VNil ->
            VNil

        VCons x rest ->
            VCons (f x) (map f rest)


theorem mapIdentity :
    (xs : Vec a n)
    -> map identity xs == xs
mapIdentity xs =
    by
        induction xs
        case VNil -> refl
        case VCons x rest ih ->
            rewrite ih
            refl
```

The parameter `a` remains the same across constructors. The length after
the colon can change. For a family in which a constructor chooses the type,
use a type index, as in `type Expr : Type -> Type`. Erased arguments can
come from a constructor's fields or the expected result. Explicit arguments
still work. In `onlyEmpty` the compiler constructs a proof that the
`VCons` case would require a successor to equal zero. Omitting a reachable
branch fails. In an induction step, each recursive hypothesis has the
index of the field it describes. A hole shows that specialized goal.

Read `map` from left to right. The first `Vec` tells the compiler that
`n` is a natural number. The second promises the same length. In the
`VCons` branch, the length of `rest` is one smaller. Calling `map f xs`
there fails the termination check. Returning `VNil` fails the length
check. Recursive calls must use a direct recursive field and keep the
other runtime arguments fixed.

Use ordinary Elm layout for `case`, `if`, `let` and pipes. Constructor
patterns can leave erased fields unnamed. Use a name or `_` for each
remaining field. The compiler generalizes free type variables and indices
whose domains follow from the family declaration, including imported
families. In [`Derives sig ctx a (Sort u)`](../compiler/proofs/TypedBindingProofs.felm),
the family supplies `List Binding`, `List Term` and `Term` for the first
three arguments. The `Sort` constructor tells us that `u` is a `Level`.
A function can be an index too. In a theorem, `Bag a xs` can infer
both `a` and `xs : List a` from `type Bag a : List a -> Prop`. The
earlier arguments must already be free names. If `a` is introduced
inside the theorem, bind `xs` there too. Ordinary values and hypotheses
still need explicit binders.

## Leave out an impossible case

```elm
head : Vec a (Succ n) -> a
head xs =
    case xs of
        VCons x _ ->
            x


firstAfter : (a -> b) -> Vec a (Succ n) -> b
firstAfter f xs =
    head (map f xs)


theorem headOfCons :
    (x : a)
    -> (xs : Vec a n)
    -> head (VCons x xs) == x
headOfCons x xs =
    by refl
```

The successor in the signature rules out `VNil`. Change the signature
to `Vec a n -> a` and the compiler asks for the missing branch. A checked
equation can call `head (singleton x)` directly. After erasure, an ordinary
Elm caller supplies the first element and the rest as a pair.

```elm
head : ( a, Vec a ) -> a
head xs =
    case xs of
        ( x, _ ) ->
            x
```

This representation makes `head VNil` a type error in both languages.
The compiler can make this choice when a fixed natural index forces one
constructor and the fields have an Elm representation. It checks the
function on the reconstructed input and its simplified implementation.
The independent checker verifies the constructor, field order, argument
quantities and equality of these computations. No runtime test, exception
or extra word in the source is needed.

## Run an equation

A computational equation with an Elm representation can be used by
ordinary definitions in the same companion or by another `.felm` module.
For example, add this to the module containing `map` and `singleton`.

```elm
entries : Vec a n -> List a
entries xs =
    case xs of
        VNil ->
            []

        VCons x rest ->
            x :: entries rest


example : List Bool
example =
    entries (map not (VCons True (singleton False)))


theorem exampleWorks : example == [ False, True ] =
    by refl
```

This example verifies in strict mode. Elm's solver supplies the element
types, and FormElm recovers the length from the checked arguments. The
theorem still works if you name the intermediate vector. The exported
Elm signature of `map` is
`(a -> b) -> Vec a -> Vec b`. Use `verify Vectors.felm --erase=Vectors.elm`
to read that code or compile it with ordinary Elm tools. Put the output
outside the original source tree to keep module names unique.

The compiler checks the source equation in the kernel, projects the checked
term, then type checks the generated module and checks pattern coverage.
Use `--report=evidence` to see which definitions are available only in
proofs and why. An unsupported type remains usable in proofs. Attempting
to run such a definition fails. A theorem about a computational equation
describes the checked term. The projection and the backend still require
separate validation.

## Pass a type as a value

`Bool` has type `Type`. A list containing `Bool` and `Nat` therefore
has type `List Type`. Its elements are types. This is useful when
specifying a compiler.

```elm
choose : (option : Maybe Type) -> Type
choose option =
    case option of
        Nothing ->
            Nat

        Just a ->
            a


theorem chooseBool : choose (Just Bool) == Bool =
    by refl


theorem sameList :
    (a : Type 1)
    -> (b : Type 1)
    -> a == b
    -> List a == List b
sameList a b same =
    by
        cong List
        exact same
```

`choose` computes during verification. Its result has no ordinary Elm
representation. The named argument tells FormElm to check this equation.
For the shorter signature `Maybe Type -> Type`, use `def choose` to
distinguish the definition from Elm code with a custom type named `Type`.

`Type` is short for `Type 0`. It lives in `Type 1`, which lives in
`Type 2`, and so on. These levels are distinct. Equality, lists, `Maybe`,
`Result`, pairs and triples infer their levels from their arguments.
A tuple such as `( Bool, True )` can mix levels. Its type is
`( Type, Bool )`. No level annotations are needed on constructors,
`==`, `refl`, `rewrite` or `cong`.

## Leave universe levels implicit

A type can itself be a value. Write the same function for an element,
a type, or a type of types.

```elm
keep : (1 x : a) -> a
keep x =
    x


theorem keepValue : (x : a) -> keep x == x
keepValue x =
    by refl


theorem keepsAType : keep Bool == Bool
keepsAType =
    by refl


theorem keepsTypes : keep [ Type, Type ] == [ Type, Type ]
keepsTypes =
    by refl
```

The first signature means `keep : (0 a : Type u) -> (1 x : a) -> a`.
The compiler infers `a` and its level at each use. Neither survives in
the generated `keep : a -> a`. An imported Elm function can constrain
a parameter to level zero. FormElm settles the levels in a theorem
statement before it checks the proof.

Write a level when you need to relate two types. Here `u` and `v` are
local to the signature. Their names introduce no ordinary arguments.

```elm
theorem paired :
    (a : Type u)
    -> (b : Type v)
    -> (x : a)
    -> (y : b)
    -> keep ( x, y ) == ( x, y )
paired a b x y =
    by exact (keepValue ( x, y ))


theorem successor :
    Type ((max u v) + 1) == Type (max (u + 1) (v + 1))
successor =
    by refl
```

The pair lives in `Type (max u v)`. A type in `Type u` can be passed
to `keep` because `Type u` itself lives in `Type (u + 1)`. A function
whose result is a proposition stays in `Prop`, regardless of its domain.
A name that appears only in a body cannot introduce a new level.
As with any compound argument, use parentheses in an application.
`Refl Type a` passes two arguments and `Refl (Type u) a` does too.

The [normalization proof](../compiler/proofs/NormalizationProofs.felm)
covers arbitrary natural assignments. Source literals and concrete
specializations must fit below 1000000, including the levels needed
to check them. User-defined indexed families and mutually recursive
blocks still use fixed levels.

## Name a step in a proof

A local equation can name a proof you already have. Give it a signature
when you want a new goal for `by`. Both forms use Elm's `let` and `in`.

```elm
theorem extendTwice : (n : Nat) -> Succ ((n + Zero) + Zero) == Succ n
extendTwice n =
    by
        let
            once =
                addNatZeroRight n

            twice : (n + Zero) + Zero == n
            twice =
                by
                    rewrite once
                    exact once
        in
        cong Succ
        exact twice
```

Each fact can refer to earlier facts. They stay inside the theorem.
When an argument gets long, start it on the next line and indent it
under `exact`, `apply`, `destruct`, `cong`, `rewrite` or `rewrite <-`. The
[weakening proof](../compiler/proofs/WeakeningProofs.felm) uses this layout
to line up the evidence for each step.

Split a call directly with `cases`. Give the equation a name when
you need to use it in a branch. The [evaluator proof](../compiler/proofs/EvaluationWorkProofs.felm)
keeps the original call and its answer together.

```elm
cases evaluate fuel env term as outcome
case Err reason ->
    rewrite outcome
    exact (Failed Job (run evaluate) fuel ( env, term ) resume reason outcome)
```

In the `Ok pair` branch, `destruct pair as value left` also updates
`outcome` to mention `Ok ( value, left )`. The equation is local to
each branch. Leave out `as outcome` to split the expression in the goal.

Use `destruct` when a proof gives you two facts at once. You can put
the call directly where a local name would go. For example, the
[telescope proof](../compiler/proofs/TelescopeSoundnessProofs.felm)
uses the result of checking the parameters to check the indices.

```elm
destruct parametersSound callbacks paramsFormed args prefix first as _ ready
destruct ready as mapping stored
```

If a proof determines all the earlier arguments of a theorem, pass
the proof alone. For example, a proof `same` of `x == y` determines
both `x` and `y` in `lift same` below.

```elm
theorem lift : (x : Nat) -> (y : Nat) -> x == y -> Succ x == Succ y
lift x y same =
    by
        cong Succ
        exact same


theorem twice : (x : Nat) -> (y : Nat) -> x == y -> Succ (Succ x) == Succ (Succ y)
twice x y same =
    lift (lift same)
```

The longer `lift x y same` still works. When the shorter spelling
already gives a valid partial application, it keeps that meaning.
Erased arguments can also come after an explicit input or between
proofs. In [`fuse term law`](../compiler/proofs/ParallelProofs.felm),
`law` determines all three traversals and their initial states.
In [`agree scope relation`](../compiler/proofs/RenamingProofs.felm),
`scope` supplies the term and `relation` supplies both traversals.
The compiler checks each inferred application before choosing it.

The kernel checks even an unused fact. Put a hole like `?step` inside
the local proof to see its goal and everything in scope on that line.

Use `simp [outer]` to open just the definition `outer`. Other function
names remain visible. Add an equality to the same list to rewrite with
it. For example, `simp [outer, once]` can expose an addition and simplify
it in the same step. Plain `simp` still reduces all transparent definitions.
As the last step, `simp` can also use local equalities, induction
hypotheses and earlier visible lemmas to make terms smaller. If another
tactic follows it, only the requested simplifications run. Give rules
that expand or reorder terms explicitly. An unknown entry or a rewrite
cycle is an error.

## Inspect a goal

Use `?` or give the hole a name. For example, put `?next` where a
tactic belongs.

```elm
theorem keep : (p : Prop) -> p -> p
keep p yes =
    by ?next
```

The goal is `p` and the local fact `yes : p` proves it. Replace `?next`
with `exact yes`. In a direct proof term the replacement is simply
`yes`. For a whole proof, FormElm can suggest `by auto`.

The verifier reparses the edit in memory and checks the project with the
same imports, strictness and budgets. If the edit leaves any error, the
goal stays open without a suggestion. A hole in executable code shows
the expected type and quantities. It leaves the implementation to you.

`verify --report=json` returns `hole`, `goal`, `facts`, `suggestion` and
the range from `line`, `column` to `endLine`, `endColumn`. Coordinates
start at one and the end is exclusive. Columns count UTF-16 code units.
Zed offers a quick fix in the saved file. Editing the buffer clears it.
The original check still fails and writes neither a certificate nor an
erased module.

## Work with Elm libraries

### Lists and results

Use pipelines, lambdas, and `++` in companion proofs. This is a checked
law from [SequenceProofs](../compiler/proofs/SequenceProofs.felm), where
`reverseTwice` proves the general case by induction over a list.

```elm
theorem elmRoundTrip :
    (xs : List a)
    -> (xs |> List.reverse |> List.reverse) == xs
elmRoundTrip xs =
    by exact (reverseTwice xs)
```

The checked library includes `List.map`, `List.filterMap`, both folds,
`List.length`, `List.range`, `List.take`, `List.drop`, `List.indexedMap`,
`Maybe.map`, `Result.andThen`, and the other operations in
[Sequence](../compiler/src/FormElm/Sequence.elm). See
[the mapping to elm/core](../compiler/src/FormElm/Interfaces.elm) for their Elm names.

A local `let` can destructure a tuple or record and define a recursive
helper. A recursive call must consume a direct subterm such as the tail
of the matched list. A helper can capture outer variables and have its
own type parameters.

Use `==`, `/=` and `List.member` to test concrete data. The checker
derives Boolean equality from the constructors and rejects comparisons
that could reach a function field. In a theorem, `==` still states a
proposition. No equality instance or new declaration is required.

### Strings and characters

Use Elm literals, patterns and `String` functions in both modules. To
reason about the letters of a string, open it once with `destruct`.

```elm
theorem elmRoundTrip :
    (s : String)
    -> (s |> String.toList |> String.fromList) == s
elmRoundTrip s =
    by
        destruct s as letters
        refl
```

`String.toList "😀"` gives one character. `String.length "😀"` counts
two UTF-16 units. The checked subset models Unicode scalar values and
supports `String.split` with a one-character literal separator.
[TextProofs](../compiler/proofs/TextProofs.felm) also covers concatenation,
reversal and decimal rendering.

For executable `String.toInt`, show that the input has at most 15 UTF-16
units. This keeps every decimal step within the exact integer range. An Elm
guard suffices, as in [Levels](../compiler/src/FormElm/Levels.elm).

```elm
parseLevel : String -> Maybe Int
parseLevel token =
    if String.length token <= 6 then
        String.toInt token

    else
        Nothing
```

[CountProofs](../compiler/proofs/CountProofs.felm) connects the checked
arithmetic to list positions, decimal parsing and multiplication.

### Integer arithmetic

Use Elm integers in ordinary implementations and companion proofs. For
example, this function can live in `Counter.elm`.

```elm
towardZero : Int -> Int
towardZero n =
    if n < 0 then
        n + 1

    else if n > 0 then
        n - 1

    else
        0
```

Import it in a companion.

```elm
module Counter.Proofs exposing (..)

import Counter exposing (towardZero)


theorem negativeStep : towardZero (-2) == -1
negativeStep =
    by refl
```

The proof model uses signed binary integers. Executable inputs, results
and intermediate sums, differences or products must fit between -9007199254740991
and 9007199254740991. Branches and local bindings can establish bounds.
For example, an unrestricted `n + 1` could overflow. Strict verification
rejects it in ordinary Elm. A dependent definition with that body
can still be used in mathematics and appears under `proofOnly` in
`--report=evidence`. The range check is conservative. It can reject a
safe program when the bounds do not follow from the comparisons it sees.

Use `omega` for sums, differences, negatives and bounds. Elm comparisons
return `Bool`, so state which branch holds. These two proofs work with
positive and negative integers.

```elm
theorem stepBack : (i : Int) -> (i + 1) - 1 == i
stepBack i =
    by omega


theorem earlier :
    (x : Int)
    -> (y : Int)
    -> (z : Int)
    -> (x <= y) == True
    -> (y < z) == True
    -> (x < z) == True
earlier x y z first second =
    by omega
```

FormElm constructs a proof using [checked arithmetic laws](../compiler/proofs/LinearProofs.felm).
If a proof needs them, they travel with the certificate. No import is
required. Search can miss a valid consequence. Use explicit steps for
a calculation it cannot find.

For a proof about the representation, `cases n` splits an `Int` into
`Int.ZeroInt`, `Int.Positive bits` and `Int.Negative bits`. Induction on
`bits` uses `Int.One`, `Int.Even` and `Int.Odd`. Only proofs see these names.
An explicit import named or aliased `Int` takes precedence.

## Check a project

```sh
eco verify src/Stack/Proofs.felm --strict --certificate=stack.json
node compiler/scripts/formelm-replay.js --report=json stack.json
```

The commands above assume a FormElm build of `eco` and the replay script
from the same checkout. You can also use `node compiler/bin/index.js`
from the repository root. FormElm resolves the project's `elm.json` from
the input. Use `--project=../app` for an external companion or
`--standalone` for explicitly supplied sources with the built-in core
interfaces. Use `--builddir`, `--kernel-package` and `--local-package` as
in `make`.

A package interface makes an import visible. Proving a law about a
function still requires its checked implementation. A `Foo.Proofs`
companion in the same package can refer to `Foo.privateHelper` in proofs.
`--strict` checks the entire local graph and rejects quotient assumptions.
Use `--report=evidence` to inspect coverage or `--report=json` for editor
diagnostics. The default reduction budget is 500000. A smaller
`--proof-fuel` limits tactics. A larger value also pays for conversion of
the generated proof. Exhaustion fails the check.

`--search-steps=512` is the default allowance for one automated proof.
All branches, failed alternatives and arithmetic paths share it. Use a
larger value for a search that runs out of steps. A goal that remains
unsolved with steps left needs another idea.

When building a companion, `make` checks the current sources and compiles
that snapshot. Ordinary Elm builds keep their incremental cache.
`--erase=out/Vectors.elm` exports the executable code of a companion.

## Acceptance checks

- [x] Leave ordinary `.elm` syntax, tooling and runtime behaviour unchanged.
  Existing `.felm` files must keep working, including indexed GADTs, dependent
  types, linearity, erasure, refinements, tactics and proof holes.
- [x] Compare old and proposed forms using the compiler proofs, queue and
  Multiverse examples. Check equivalent elaboration, proof obligations and
  erased output. Keep negative tests for dropped or duplicated linear values,
  invalid vector lengths, nontermination and calls that violate a contract.
- [x] Update diagnostics and editor support alongside any accepted syntax.
  Record which alternatives were rejected and why.

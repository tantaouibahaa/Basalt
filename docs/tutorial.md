# A Basalt tutorial

This tutorial shows how to write a proof in Basalt, check it, export it and
have it checked again by Basalt's two independent kernels. It assumes no
knowledge of Lean 4; if you know Lean, most of it will be familiar.

CI checks every Lean file and command output below
(`tactic/tests/tutorial.rs`). A `...` in an output stands for text that is
left out.

## 1. Installing

You need a stable Rust toolchain (Basalt uses edition 2024). Install the
three command-line tools:

```sh
cargo install --git https://github.com/tantaouibahaa/Basalt --tag v1.0.0 basalt-tactic basalt-export basalt-checker2
```

- `basalt` elaborates `.lean` files, runs their tactics and checks every
  declaration with the kernel;
- `basalt-replay` checks an exported proof file again with the same
  kernel, from scratch;
- `checker2`, a second kernel written independently from the export
  format's specification, checks the same file.

From a clone, `cargo install --path tactic` (and `--path export`,
`--path checker2`) does the same. `basalt` carries its own copy of the
standard library, so it works from any directory.

## 2. A first file

Save this as `first.lean`:

```lean first.lean
-- A fact about numerals, proved by computation.
theorem two_plus_two : 2 + 2 = 4 := rfl

-- A proof written as a term: the pair of the two halves, swapped.
theorem and_swap (p q : Prop) (h : p ∧ q) : q ∧ p :=
  ⟨h.2, h.1⟩

-- The same statement, proved with tactics.
theorem and_swap' (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  exact ⟨h.2, h.1⟩

#check and_swap
```

A `theorem` has a name, a statement after the colon and a proof after
`:=`. The proof is either a term (`rfl`, "both sides compute to the same
value"; `⟨h.2, h.1⟩`, a pair built from the two components of `h`) or a
tactic script after `by`, which builds the term step by step. `#check`
prints the type of a declaration.

## 3. Running `basalt`

```console
$ basalt first.lean
first.lean:13:1: info: and_swap : ∀ (p q : Prop), p ∧ q → q ∧ p
```

`basalt` prints errors and the output of commands like `#check` as
`file:line:column: message`, and exits with status 0 only if every
declaration was accepted. Nothing else is printed when all is well.

When a proof is wrong, you get an error at the place where it fails. Here
`decide` evaluates the proposition and finds it false:

```lean wrong.lean error
theorem wrong : 2 + 2 = 5 := by decide
```

```console
$ basalt wrong.lean
wrong.lean:1:33: decide failed: the proposition
  2 + 2 = 5
is false
```

An unfinished tactic proof reports the goals that are left, with their
hypotheses above the `⊢`:

```lean unfinished.lean error
theorem both (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
```

```console
$ basalt unfinished.lean
unfinished.lean:2:3: unsolved goals
case right
p : Prop
q : Prop
hp : p
hq : q
⊢ q
```

Tactics are not trusted: every tactic proof ends as a term, and the kernel
checks that term. A tactic with a bug can fail to find a proof, but cannot
make the kernel accept a false statement.

## 4. Exporting and checking with both kernels

`--export` writes every declaration the kernel accepted, the standard
library's Prelude included, to a file in Basalt's export format
(`EXPORT.md`). The two checkers then replay the file from an empty
environment, checking each declaration again:

```console
$ basalt first.lean --export first.export
first.lean:13:1: info: and_swap : ∀ (p q : Prop), p ∧ q → q ∧ p
$ basalt-replay first.export
ACCEPT
declarations: ...
axioms: 2 (0 non-standard)
  standard axiom: propext : ...
  standard axiom: Quot.sound : ...
$ checker2 first.export
ACCEPT
declarations: ...
```

`basalt-replay` uses the same kernel as `basalt` (`kernel/`); `checker2`
is a second kernel, written from `EXPORT.md` without reading the first.
Both must say `ACCEPT`, and both exit with status 0 only then. The number
of declarations counts the Prelude's too, so it is several hundred even
for a small file.

## 5. Axioms

A proof is only as good as the axioms it uses. Basalt has Lean's three:
`propext` (equivalent propositions are equal) and `Quot.sound` (for
quotient types) are declared by the Prelude, and `Classical.choice` comes
with `import Classical`. The kernel adds no axioms of its own.

`basalt-replay` lists every axiom in an export, and says whether it is one
of the three standard ones. `#print axioms` tells you which axioms one
declaration depends on:

```lean axioms.lean
theorem add_zero' (n : Nat) : n + 0 = n := rfl

theorem fun_ext_example (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g :=
  funext h

#print axioms add_zero'
#print axioms fun_ext_example
```

```console
$ basalt axioms.lean
axioms.lean:6:1: info: 'add_zero'' does not depend on any axioms
axioms.lean:7:1: info: 'fun_ext_example' depends on axioms: [Quot.sound]
```

(`funext` is a theorem in Basalt, as in Lean, proved from `Quot.sound`.)

You can declare your own axioms, but they are reported as non-standard,
and `basalt-replay --strict` rejects any export that has one:

```lean my_axiom.lean nonstandard-axiom
axiom one_eq_two : 1 = 2

theorem oops : 1 = 2 := one_eq_two

#print axioms oops
```

```console
$ basalt my_axiom.lean --export my_axiom.export
my_axiom.lean:5:1: info: 'oops' depends on axioms: [one_eq_two]
$ basalt-replay my_axiom.export
ACCEPT
declarations: ...
axioms: 3 (1 non-standard)
...
  NON-STANDARD axiom: one_eq_two : Eq.{1} Nat 1 2
$ basalt-replay --strict my_axiom.export
REJECT line ... `one_eq_two` NonStandardAxiom: non-standard axiom `one_eq_two` (strict mode)
axioms: 3 (1 non-standard)
...
$ checker2 my_axiom.export
ACCEPT
declarations: ...
non-standard axiom: one_eq_two : (Eq.{1} Nat 1 2)
```

When you check someone else's proof, read this report first: a theorem
that depends on a non-standard axiom proves only "if this axiom holds,
then ...".

## 6. Structures, inductive types and recursion

A `structure` is a type with named fields; `⟨…⟩` builds one, and `p.x`
reads a field. An `inductive` type lists its constructors. Functions over
them are defined by pattern matching, and may call themselves on smaller
arguments (structural recursion):

```lean trees.lean
structure Point where
  x : Nat
  y : Nat

def Point.add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩

theorem Point.add_x (p q : Point) : (p.add q).x = p.x + q.x := rfl

inductive Tree where
  | leaf : Tree
  | node : Tree → Nat → Tree → Tree

def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

def Tree.mirror : Tree → Tree
  | .leaf => .leaf
  | .node l v r => .node r.mirror v l.mirror

#eval (Tree.node .leaf 3 (.node .leaf 4 .leaf)).size

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

example : fib 10 = 55 := by decide
```

```console
$ basalt trees.lean
trees.lean:21:1: info: 2
```

`Tree.size` can be written `t.size` for `t : Tree`, as in Lean, and
`.leaf` is short for `Tree.leaf` where the expected type is known.
`example` is a theorem without a name.

When the argument does not get structurally smaller, give a measure with
`termination_by` and prove it decreases with `decreasing_by` (well-founded
recursion):

```lean log2.lean
def log2 (n : Nat) : Nat :=
  if n < 2 then 0 else 1 + log2 (n / 2)
termination_by n
decreasing_by omega

#eval log2 (2 ^ 60)

example : log2 8 = 3 := by simp [log2]
```

```console
$ basalt log2.lean
log2.lean:6:1: info: 60
```

`#eval` evaluates by reduction, like `#reduce`; there is no compiler. A
function defined by well-founded recursion is evaluated through its
unfolding equation (`log2.eq_def`, generated with the definition), not
through the proof of termination. `#eval` builds no proof term, so its
results are not checked by the kernels. In proofs such a function does not
reduce by evaluation (`decide` and `rfl` do not compute `log2 8`); unfold
it with its equation instead (`simp [log2]`, `rw [log2.eq_def]`).

## 7. Tactics

A tactic proof works on *goals*: a list of hypotheses and a statement to
prove. Some of the tactics you will use most:

- `intro h` moves an assumption (or a `∀` variable) into the hypotheses.
- `exact e` closes the goal with the term `e`.
- `constructor` splits a goal like `p ∧ q` into its parts; `left` and
  `right` pick a side of a goal `p ∨ q`.
- `cases h` takes a hypothesis or value apart, one goal per constructor.
- `induction n` proves a goal for every `n` by induction.
- `simp` rewrites the goal with the library's simplification lemmas, and
  with the ones you give it in `[...]`.
- `omega` proves linear arithmetic facts over `Nat` and `Int`.
- `rw [h]` rewrites with an equation `h`.
- `decide` evaluates a decidable proposition about concrete values.

```lean tactics.lean
theorem or_swap (p q : Prop) (h : p ∨ q) : q ∨ p := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq

theorem arith (a b : Nat) (h : a < b) : 2 * a + 1 < 2 * b := by omega

theorem zero_add' (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => omega

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    simp [sum, ih]
    omega

theorem rewrite (f : Nat → Nat) (n : Nat) (h : n = 3) : f n = f 3 := by
  rw [h]

theorem positive_or_zero (n : Nat) : n = 0 ∨ 0 < n := by
  cases n with
  | zero => left; rfl
  | succ m => right; omega
```

In `induction xs with`, each case names the constructor (`nil`,
`cons`), its fields and the induction hypothesis (`ih`), as in Lean.
`simp [sum, ih]` unfolds `sum` and uses `ih` to rewrite; `omega` finishes
the arithmetic. Other tactics include `apply`, `ring`, `calc`, `obtain`
and `by_cases` (next section).

## 8. Classical logic

Without `import Classical`, Basalt's logic is constructive: `by_cases` on
a proposition needs a `Decidable` instance for it.

```lean no_classical.lean error
theorem by_cases_example (p q : Prop) (h1 : p → q) (h2 : ¬p → q) : q := by
  by_cases hp : p
  · exact h1 hp
  · exact h2 hp
```

```console
$ basalt no_classical.lean
no_classical.lean:2:3: failed to synthesize instance
  Decidable p
```

`import Classical` adds the axiom `Classical.choice` and what Lean
derives from it: the law of excluded middle `Classical.em`,
`Classical.byContradiction`, and `Classical.propDecidable`, which makes
every proposition decidable (an instance after `open Classical`). With the
module imported, `by_cases` and `by_contra` work on any proposition.
`#print axioms` shows the extra axiom:

```lean classical.lean
import Classical

theorem by_cases_example (p q : Prop) (h1 : p → q) (h2 : ¬p → q) : q := by
  by_cases hp : p
  · exact h1 hp
  · exact h2 hp

theorem dne (p : Prop) (h : ¬¬p) : p := Classical.byContradiction h

#print axioms by_cases_example
```

```console
$ basalt classical.lean --export classical.export
classical.lean:10:1: info: 'by_cases_example' depends on axioms: [propext, Classical.choice, Quot.sound]
$ basalt-replay classical.export
ACCEPT
declarations: ...
axioms: 3 (0 non-standard)
  standard axiom: propext : ...
  standard axiom: Quot.sound : ...
  standard axiom: Classical.choice : ...
```

The other library modules are imported the same way: `import NatLemmas`,
`Int`, `Fin`, `BitVec` and `UInt` (`stdlib/`).

## 9. What is not supported yet

Basalt covers much of Lean 4's core language, but not all of it:

- **No `sorry`.** There is no `sorryAx` axiom, so an unfinished proof is an
  error, not a warning.
- **No macros or syntax extensions.** `macro`, `syntax`, `elab` and their
  relatives are parsed but rejected; `notation` and `infix` work.
- **`#eval` evaluates by reduction** (section 6). There is no compiler, its
  results are not checked by the kernels, and `partial` and `unsafe`
  definitions are not supported.
- **Arithmetic on numerals is fast only on closed terms.** Both kernels
  compute `Nat` operations (`+`, `*`, `/`, `%`, `&&&`, `|||`, `^^^`,
  shifts, comparisons) with big integers only when the arguments contain no
  free variables, as Lean's kernel does (`DESIGN.md` §9a). With a variable
  they unfold the definitions, which for the bitwise operations takes one
  step per unit of the operands: `(x % 1 + 4095) &&& 1 = 1` is not decided
  by `decide` or `rfl`, and a term that makes a kernel compute it is
  rejected with a resource error. Prove facts about `&&&` or `|||` with a
  variable operand from lemmas (`Nat.land_mod`, `Nat.testBit_land`, ...).
  When a local occurs only where it does not matter, the `decide`, `rfl`
  and `cases` tactics close the proposition first and then evaluate it; the
  term `rfl` does not.
- **The elaborator evaluates more than the kernels.** It evaluates a `Nat`
  operation whenever the arguments reduce to numerals, as Lean's `whnf`
  does; the kernels only when they are numerals. So with
  `q b := ⟨0x40080004, b⟩`, the term
  `example (b : Bool) : Nat.ble 0x40080000 (q b).pc = true := rfl`
  elaborates but is rejected (Lean 4's kernel times out on it too). The
  `decide`, `rfl` and `cases` tactics look for a proof the kernels can
  check.
- **Evaluation depth.** The elaborator's recursion budget (20000) is larger
  than the kernel's (4000, `DESIGN.md` §7a). `decide` and `rfl` check their
  proof with the kernel's limits and fail with "checking the proof exceeds
  the kernel's resource limits" (for example on `addU 0 5000 = 5000` with a
  unary `addU`); the term `rfl` is rejected with `DeepRecursion`. Prove
  such facts by induction or from lemmas.
- **`rw` closes goals only up to reducible `rfl`**, as in Lean: after
  `rw [h]` with `h : j = 0`, `Tm.bvar (i + 0) = Tm.bvar i` stays open;
  finish with `rfl`.
- **Recursion over mutual and nested inductive types** is compiled as in
  Lean 4, through `T.below` and `T.brecOn`, so calls on any strict subterm
  are accepted. Blocks of inductive predicates and reflexive blocks have no
  `brecOn`: there every recursive call must be on an immediate field. A
  `mutual` block is split into the strongly connected components of its
  call graph, and the result types of a component must live in one
  universe. Plain `induction h` on a mutual or nested type is rejected:
  give the other motives (`induction h using T.rec (motive_2 := M)`). With
  `termination_by` or `decreasing_by`, a `mutual` block is compiled by
  well-founded recursion on `Nat` measures, all its functions at once, and
  each function needs a measure (its `termination_by`, else its first `Nat`
  argument); Lean's `GuessLex` search is not implemented.
- **Very large literals** (around `2 ^ 64`) in `omega` proofs make
  `checker2` slow.

`ROADMAP.md` says what comes after version 1.

## Where to go next

- `stdlib/` is the standard library, written in Basalt: a good source of
  examples.
- `tests/lean/` holds the language and tactic test files.
- `ptos-spec/` is the largest Basalt development: the proof that pt-os
  isolates its processes.
- `DESIGN.md` explains every kernel decision; `EXPORT.md` specifies the
  export format.

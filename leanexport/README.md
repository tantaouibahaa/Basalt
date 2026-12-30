# leanexport: Basalt proofs in Lean's export format

`basalt-leanexport FILE.export OUT.ndjson` writes a Basalt export in the
format of `lean4export` (3.1.0), so that checkers written for Lean can check
it. The one we use is [con-leche](https://github.com/leanprover/con-leche),
which has a machine-checked proof that what it accepts has a model in set
theory, so that it accepts no proof of `False`.

    tools/con-leche.sh DIR FILE.lean [-I DIR]...

builds con-leche in `DIR` at a fixed commit and runs it on a file.

## Result

con-leche accepts the Prelude and pt-os's headline theorem,
`PtOs.Life.ptos_v1_isolation`, with everything it uses: 5,747 Basalt
declarations, in its default `--verified` mode, without `--allow-axioms`.

What this says: if con-leche's set theory (ZF with ω Grothendieck universes)
is consistent, the theorem is true in a model of it. What it does not say:
that Basalt's own rules are consistent. It is evidence about these files.

What it trusts: this crate, con-leche's statement of its theorem and the
assumptions of its `OVERVIEW.md` §9, and Lean's compiler and runtime.
`tools/con-leche.sh` builds the checker, not its proofs, so it also trusts
that con-leche's proofs check at that commit.

## What is translated, and how

No statement is changed. Four things differ from Lean:

- **`Nat` operations.** Basalt's `div`, `mod`, `gcd`, shifts and bitwise
  operations are defined differently from Lean's. con-leche accepts any
  definition that comes with proofs of the equations it uses. `Certs.lean`
  has those proofs, and `basalt-leanexport --pins` puts them in con-leche's
  format. con-leche checks them itself, and its theorem (`model_exists`)
  holds for any list of pins.
- **Strings.** `String` and `Char` are written as `Basalt.String` and
  `Basalt.Char`, because con-leche expects Lean's versions under Lean's
  names. String literals are written as the constructor terms they stand for.
- **Theorems** are never unfolded by con-leche. Nothing here needs it;
  `--transparent NAME` writes a theorem as a definition if something does.
- **Constructors and recursors** are written from the kernel's environment.
  con-leche generates its own and compares.

`src/back.rs` reads each written file back with a separate parser and
compares every declaration with the original, so a mistake in the writer is
an error and not a verdict about something else. It does not compare the
recursors or the `Quot` constants.

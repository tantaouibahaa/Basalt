# Roadmap

Version 1.0.0 is released. It contains pt-os's isolation proved on one core
over the ARM64 model (`PtOs.Life.ptos_v1_isolation`, from reset through
boot, system calls, interrupts, the scheduler and the fatal-exception
handler), and a reference checker proved sound against Basalt's type theory
formalized in Basalt, extracted to Rust and run on real exports. Its
assumptions are listed in `ptos-spec/ASSUMPTIONS.md` for pt-os and in
`selfcheck/README.md` for self-verification; `CHANGELOG.md` lists what the
release contains.

## 1.1: a checker with a consistency proof

- Done: `basalt-leanexport` writes exports in `lean4export`'s format, and
  [con-leche](https://github.com/leanprover/con-leche) accepts
  `PtOs.Life.ptos_v1_isolation`. con-leche's theorem says that what it
  accepts has a model in set theory with a chain of universes. The verdict is
  about pt-os's theorem, not about Basalt's rules (`leanexport/README.md`).
- Done: `basalt-refcheck` lists the axioms a file uses, with `--strict`.
- Done: the kernel's `expr_eq` remembers the pairs it has compared.

## 1.2: the reference checker on pt-os

- `basalt-refcheck` accepts the export of the headline theorem. On a
  smaller export (about 310,000 lines, under a second for `checker2`) it
  had no verdict after 13 minutes and 7.7 GB.
- Done: substitution, comparison, inference and conversion share their
  results. That is not enough: the export of `PtOs.Layout` (199,000 lines)
  did not finish in 5 minutes. In the declaration measured, `whnf` and
  `infer` answered the same question 3 and 5 times, once per fuel level.
- Add caches to the reference checker and prove them sound.

## 1.3: evidence for the Rust translator

- Run the compiled functions of pt-os against their translations on
  generated inputs, starting with the frame allocator and the page tables,
  and check that planted translator bugs are caught.
- Prove, on the ELF's bytes, that one compiled function does what its
  translation says, then choose the next ones by cost.

## 2.0: consistency, in stages

A model of the typing rules in set theory, whose axioms are a hypothesis of
the theorems and not axioms of Basalt. Each stage is a theorem of its own.

1. Functions, universes, `let`, definitions, proof irrelevance.
2. `False`, `Eq`, `Nat` and literals: no accepted proof of `False` in this
   fragment. Version 2.0 is this stage.
3. Structures, simple inductive types, `Quot` and the three standard axioms.
4. Indexed, mutual and nested inductive types.

## Later

- pt-os on several cores, against the Armv8 memory model with broadcast TLB
  invalidation.
- The Raspberry Pi image and entry at EL2.
- The rest of pt-os's `os` crate (file system, pipes, the process table)
  and the UART handler, which are now covered by contracts.
- An invariant of the whole run saying that `TPIDR_EL1` holds this core's
  `PerCpu`, 8-aligned, removing that hypothesis from the interrupt paths,
  the scheduler and the fatal-exception handler.
- A proof that the Rust kernels implement the reference checker.
- Checking exports that Lean itself produces (both kernels report Lean's
  string-literal lines as `UNSUPPORTED` today).

## Research

- `InjWF`, and with it `ProjInstOK` and subject reduction for iota.
  Normalization covers the fragments without `Eq`'s large elimination; no
  route is known for the full theory (`selfcheck/README.md`). Neither the
  soundness of the reference checker nor the model depends on it.

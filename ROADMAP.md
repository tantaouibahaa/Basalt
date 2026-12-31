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

- Done: `basalt-refcheck` accepts the export of the headline theorem
  (57 minutes and 3.8 GB on a laptop with 16 GB), and checks it nightly.
  No typing rule changed; the reference checker unfolds in a better order,
  and its soundness proof covers the change (`selfcheck/README.md`).

## 1.3: evidence for the Rust translator

- Done for the frame allocator and the page tables: run the compiled
  functions of pt-os against their translations on generated inputs, and
  check that planted translator bugs are caught (`rust/README.md`, "Tested
  against rustc").
- Done for `try_free_frame` and `AddressSpace::unmap`: proofs, on the ELF's
  bytes, that the compiled functions do what their translations say
  (`PtOs.FrameBin`, `PtOs.UnmapBin`).

## 2.0: consistency, in stages

A model of the typing rules in set theory, whose axioms are a hypothesis of
the theorems and not axioms of Basalt. Each stage is a theorem of its own.

1. Done: functions, universes, `let`, definitions, proof irrelevance
   (`Selfcheck.Model.defs_consistent`).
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

# Roadmap

Version 1.0.0 is released. It contains pt-os's isolation proved on one core
over the ARM64 model (`PtOs.Life.ptos_v1_isolation`, from reset through
boot, system calls, interrupts, the scheduler and the fatal-exception
handler), and a reference checker proved sound against Basalt's type theory
formalized in Basalt, extracted to Rust and run on real exports. Its
assumptions are listed in `ptos-spec/ASSUMPTIONS.md` for pt-os and in
`selfcheck/README.md` for self-verification; `CHANGELOG.md` lists what the
release contains.

## After version 1

- pt-os on several cores, against the Armv8 memory model with broadcast TLB
  invalidation.
- Proving `InjWF`, and with it `ProjInstOK` and subject reduction for iota.
  Normalization covers the fragments without `Eq`'s large elimination; no
  route is known for the full theory (`selfcheck/README.md`).
- Consistency of the type theory (a model), and a proof that the Rust
  kernels implement the reference checker.
- The Raspberry Pi image and entry at EL2.
- The rest of pt-os's `os` crate (file system, pipes, the process table)
  and the UART handler, which are now covered by contracts.
- An invariant of the whole run saying that `TPIDR_EL1` holds this core's
  `PerCpu`, 8-aligned, removing that hypothesis from the interrupt paths,
  the scheduler and the fatal-exception handler.
- A functional simulation of the compiled Rust against its translation.
- An extracted checker fast enough for pt-os's export (about 310,000 lines,
  which `checker2` accepts in under a second; `basalt-refcheck` had no
  verdict after 13 minutes and 7.7 GB).
- Interoperability with Lean 4, such as checking exports Lean itself
  produces (both kernels report Lean's string-literal lines as
  `UNSUPPORTED` today).

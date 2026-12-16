# The ARM64 model (PHASE2.md 2.1/2.2)

An Armv8.0-A AArch64 model at EL0/EL1, written in Basalt's surface
language. Every declaration is kernel-checked; there are no axioms and no
`sorry`. Everything that computes is structural, so `decide`/`rfl`
evaluate it (`tactic/tests/arm64_model.rs` checks that no `Arm64.`
definition uses `WellFounded.fix`).

```
basalt -I arm64/model stdlib/Prelude.lean file.lean     # file: `import Arm64.Exec`
cargo test --release -p basalt-tactic --test arm64_model -- --nocapture
ARM64_VECTORS=all cargo test --release -p basalt-tactic --test arm64_model -- vectors --nocapture
```

| Module | Contents |
|---|---|
| `Arm64/Bits.lean` | fields, `DecodeBitMasks`, RBIT/REV/CLZ/CLS, little-endian bytes |
| `Arm64/State.lean` | `State`, `PState`, `SysRegs`, `TlbEntry`, `X[]`/`W[]`/`SP[]` access |
| `Arm64/Decode.lean` | `Instr` and the total decoder `decode : BitVec 32 → Instr` |
| `Arm64/MMU.lean` | stage-1 walk, permissions, `translate`, the TLB specification, TLBI |
| `Arm64/Exec.lean` | `exec`, exception entry/return, `step`, `stepWith`, `StepSpec` |
| `Arm64/Vector.lean` | `runVector` for `arm64/VECTORS.md` vectors, `vectorDiffs` |
| `Arm64/Examples.lean` | about 170 `decide`/`rfl` examples over every instruction class |
| `Arm64/Proofs.lean` | ADDS/SUBS flags via `BitVec.adc`, isolation, TLBI lemmas |
| `Arm64/FpExt.lean` | `XState`: the core state plus `V0`–`V31`, executing the `STP/LDP` D and Q pairs pt-os uses (`decodeFpPair`) and the SIMD&FP forms of `irq_dispatch`'s vectorized copy (`decodeSimd`: `LDR`/`STR Q` with an unsigned offset, `DUP Dd, Vn.D[i]`, `STP`/`LDP` D pre- and post-index); `xstep_conservative` (both extensions give meaning only to words the core model decodes as `UNDEFINED`) |
| `Arm64/FpVector.lean` | `runFpVector` for the `fppair`, `simdq`, `simddup`, `fppost` and `fppre` vectors (with `Q<n>` items), evaluated by `xexec`, which is `xstep` after the fetch (`xstep_of_fetch_ok`) |
| `Arm64/SymExec.lean` | symbolic execution lemmas for straight-line code on extracted words (`__pt_switch`) |
| `Arm64/SymTrap.lean` | more of them for the exception paths: code regions, translation contexts, pre/post-index pairs, `ERET`, exception entry from EL0 |

## Design

* **Registers** are `R : Fin 31 → BitVec 64`; a write is one closure
  layer, a read evaluates the chain. Register 31 is XZR or SP per operand,
  as in the Arm ARM (`rX`/`wX` vs `rXSP`/`wXSP`). 32-bit operations
  compute at width 32 and zero-extend.
* **Memory** is `BitVec 64 → BitVec 8` (physical); a multi-byte write is
  one closure layer (`writeLE`).
* **Exclusives**: a single-core local monitor holding the physical address
  of the last load-exclusive. `stepWith fail` takes the store-exclusive
  oracle: `fail = true` is the architecturally permitted spurious failure;
  `step` uses `false` (always succeeds when the monitor matches, which is
  what the recorded vectors show). Store-exclusive, `CLREX` and `ERET`
  clear the monitor. Exclusive pairs (LDXP/STXP) are not modelled.
* **Translation** is a parameter of a step (`Translator`). `step` uses
  `translate s`, a fresh walk. `AllowedTranslator s tr` (the spec) lets
  each address use a fresh walk or *any* TLB entry matching the VA under
  the current ASID or global, however stale; `tlbFill` caches a walk at
  any time; `StepSpec s r` quantifies over both oracles.
* **TLB** entries are final descriptors (level, VA, PA, effective AP,
  UXN/PXN, nG + ASID, AttrIndx). Faulting walks are never cached. TLBI
  `VMALLE1(IS)`, `ASIDE1(IS)`, `VAE1(IS)`/`VALE1(IS)`, `VAAE1(IS)`/
  `VAALE1(IS)` filter the list; last-level variants invalidate like the
  all-level ones (over-invalidation is always allowed).

## Deviations from the Arm ARM and gaps

* Only EL0 and EL1 (AArch64). HVC and SMC are UNDEFINED (no EL2/EL3);
  EL2/EL3 system registers are UNDEFINED. No AArch32, SIMD/FP, SVE,
  pointer authentication, MTE, Armv8.1+ atomics, LDTR/STTR, `DC ZVA`, `AT`.
* PSTATE.PAN, UAO, SS, DIT, SSBS are not modelled (PAN treated as 0).
* No SP alignment checking (`SCTLR_EL1.SA`/`SA0`), no FP access traps
  (`CPACR_EL1.FPEN`), no `SCTLR_EL1.UCI`/`UCT` traps for EL0 cache
  maintenance (`DC`/`IC` are no-ops at any EL). `DC CVAP` (Armv8.2) is
  UNDEFINED.
* The event register is not modelled (see `WFE` above).
* System registers store RES0/RES1 bits as written. CNTPCT_EL0 is a value
  in the state that the model never advances (the timer is an oracle);
  TVAL/ISTATUS are derived from it. GIC (`ICC_*`) registers are UNDEFINED.
* Translation: only TTBR0 (an address in the TTBR1 range faults at level
  0, as with `EPD1 = 1`, which pt-os sets); only the 4 KiB granule (other
  `TG0` values, and `T0SZ` outside 16–39, fault at level 0); no
  output-address-size checks on descriptors (48-bit PA); no hardware
  AF/dirty update; with `SCTLR_EL1.M = 0` an address beyond 48 bits is an
  address size fault. Instruction fetches from Device memory are allowed.
* Within one step every access to an address uses the same lookup, and
  page-table reads use the pre-step memory.
* An exception discards the partial effects of the instruction (e.g. the
  first half of an `STP` whose second half faults; the Arm ARM leaves
  that memory UNKNOWN).
* CONSTRAINED UNPREDICTABLE choices: load with writeback and `Rn == Rt`
  suppresses the writeback; store with writeback and `Rn == Rt` stores the
  original value; `LDP` with `Rt == Rt2` writes `Rt2` last; `STXR` with
  overlapping registers executes literally.
* An illegal exception return sets `PSTATE.IL`, keeps EL and SP, restores
  NZCV/DAIF, and the next instruction takes the Illegal Execution State
  exception.
* Hints are NOPs. `WFI` is a NOP at EL1 and traps to EL1 at EL0 when
  `SCTLR_EL1.nTWI = 0` (EC 0x01), as on the Cortex-A53; `WFE` completes as
  when the event register is set (the event register is not modelled, so
  the trap that WFE takes at EL0 with the register clear and `nTWE = 0` is
  not modelled either). Interrupts are taken only through `takeInterrupt`
  (their arrival is an oracle).

## Validation

`tactic/tests/arm64_model.rs` turns vectors from `arm64/vectors/*.vec`
into `example : runVector ⟨…⟩ = true := by decide` (50 per class, 10 per validation-bar class, by
default, all 32,000 with `ARM64_VECTORS=all`; the `fppair` class, which
checks the SIMD&FP pair extension against QEMU, and the `simdq`,
`simddup`, `fppost` and `fppre` classes, which check the second extension,
through `runFpVector`). Evaluator conventions
beyond VECTORS.md are listed in `Arm64/Vector.lean` (unspecified items are
0; after a final taken branch under translation the fetch at the target
is performed, which is how the recorded `mmu` runs observe instruction
aborts).

The validation bar of milestone 2.1 (10^5 QEMU executions per opcode) is
run by `arm64/validate` (`arm64-validate full`), which evaluates the same
`runVector` with the kernel-rule evaluator of `eval/` and cross-checks a
sample with the kernel; see `arm64/VECTORS.md` §10 for the design, the
trust argument and the results.

/-!
# The `asm!` instructions translated Rust may contain

`basalt-rust` accepts an `asm!` block only if every instruction of its
template is one of `Insn` below, with `options(nostack, preserves_flags)`
at most and only `in(reg)` operands (or, alone, `mrs {}, <reg>` with one
`out(reg)` operand, for a read-only system register whose value is a
field of the unit's `Ctx`; it appends nothing). A block appends its instructions,
in order, to the log `St.asm` of the translated code; nothing else
happens in the translation. `Insn.exec` gives each instruction its
meaning in the ARM64 model (`arm64/model/Arm64`), and the theorems below
tie that meaning to the model's own instruction semantics (`exec` of the
decoded instruction). What is assumed about each, beyond the model, is
listed in `rust/README.md` ("`asm!`").
-/

import Rust.Core
import Arm64.Proofs

namespace Rust.Arm

open Arm64

/-- The instructions the translation admits, as written in pt-os's
`asm!` templates. -/
inductive Insn where
  /-- `dsb ishst` -/
  | dsbIshst
  /-- `dsb ish` -/
  | dsbIsh
  /-- `isb` -/
  | isb
  /-- `tlbi vae1is, Xt` with `Xt = x` -/
  | tlbiVae1is (x : UInt64)
  /-- `tlbi aside1is, Xt` with `Xt = x` -/
  | tlbiAside1is (x : UInt64)
  /-- `tlbi vmalle1is` -/
  | tlbiVmalle1is
  /-- `msr ttbr0_el1, Xt` with `Xt = x` -/
  | msrTtbr0 (x : UInt64)
  /-- `dc cvau, Xt` with `Xt = x`: clean the data cache line of address `x`
  to the point of unification -/
  | dcCvau (x : UInt64)
  /-- `ic ialluis`: invalidate all instruction caches (inner shareable) -/
  | icIalluis

/-- The 64-bit value of a register operand. -/
def bv (x : UInt64) : BitVec 64 := BitVec.ofNat 64 x.toNat

/-- The effect of one instruction on the model's state, apart from the
PC. Barriers are no-ops in the sequential model (as `Arm64.exec` treats
them); the inner-shareable TLBIs are the model's `tlbi`, which folds the
`IS` variants into the local ones (single core, `ptos-spec/ASSUMPTIONS.md`
hardware assumption 2). -/
def Insn.exec : Insn → State → State
  | .dsbIshst, s => s
  | .dsbIsh, s => s
  | .isb, s => s
  | .tlbiVae1is x, s => tlbi .VAE1 (bv x) s
  | .tlbiAside1is x, s => tlbi .ASIDE1 (bv x) s
  | .tlbiVmalle1is, s => tlbi .VMALLE1 0 s
  | .msrTtbr0 x, s => { s with sys := { s.sys with TTBR0_EL1 := bv x } }
  | .dcCvau _, s => s
  | .icIalluis, s => s

/-- A sequence of instructions, oldest first. -/
def run : List Insn → State → State
  | [], s => s
  | i :: is, s => run is (i.exec s)

theorem run_append (a b : List Insn) (s : State) : run (a ++ b) s = run b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i is ih => exact ih (i.exec s)

/-! ## Agreement with the model's instruction semantics

The TLBIs: at EL1, the model's `exec` of the decoded `TLBI op, Xt`
(whatever the register `t`, if it holds the operand) is `Insn.exec`
followed by the PC advance. The encodings decode to these operations
(`Arm64.decode`: `op2` = 1 for `VAE1IS`, 2 for `ASIDE1IS`, 0 for
`VMALLE1IS`; the `IS` bit is in `CRm`, which the model does not
distinguish). -/

theorem tlbiVae1is_exec (fail : Bool) (tr : Translator) (t : Nat) (s : State) (x : UInt64)
    (hel : s.PSTATE.EL = .EL1) (hx : s.rX t = bv x) :
    Arm64.exec fail tr (.TLBI .VAE1 t) s = .ok ((Insn.tlbiVae1is x).exec s).next := by
  rw [Arm64.Proofs.exec_tlbi_el1 fail tr .VAE1 t s hel, hx]
  rfl

theorem tlbiAside1is_exec (fail : Bool) (tr : Translator) (t : Nat) (s : State) (x : UInt64)
    (hel : s.PSTATE.EL = .EL1) (hx : s.rX t = bv x) :
    Arm64.exec fail tr (.TLBI .ASIDE1 t) s = .ok ((Insn.tlbiAside1is x).exec s).next := by
  rw [Arm64.Proofs.exec_tlbi_el1 fail tr .ASIDE1 t s hel, hx]
  rfl

theorem tlbiVmalle1is_exec (fail : Bool) (tr : Translator) (s : State) (hel : s.PSTATE.EL = .EL1) :
    Arm64.exec fail tr (.TLBI .VMALLE1 31) s = .ok ((Insn.tlbiVmalle1is).exec s).next := by
  rw [Arm64.Proofs.exec_tlbi_el1 fail tr .VMALLE1 31 s hel]
  rfl

/-- `tlbi vae1is, x8` (`0xd508_8328`), `tlbi aside1is, x8`
(`0xd508_8348`) and `tlbi vmalle1is` (`0xd508_831f`) decode to these
operations (the register is any `Xt`; `x8` is a sample). -/
theorem decode_tlbi_vae1is : Arm64.decode 0xd5088328 = .TLBI .VAE1 8 := rfl
theorem decode_tlbi_aside1is : Arm64.decode 0xd5088348 = .TLBI .ASIDE1 8 := rfl
theorem decode_tlbi_vmalle1is : Arm64.decode 0xd508831f = .TLBI .VMALLE1 31 := rfl

end Rust.Arm

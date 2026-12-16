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
  /-- `msr daifset, #imm`: mask the exceptions of the 4-bit `imm` (D A I F,
  bit 3 to bit 0) -/
  | daifSet (imm : UInt64)
  /-- `msr daifclr, #imm`: unmask them -/
  | daifClr (imm : UInt64)
  /-- `msr daif, Xt` with `Xt = x`: D A I F from bits 9 to 6 of `x` -/
  | msrDaif (x : UInt64)
  /-- `msr cntp_cval_el0, Xt` with `Xt = x`: the EL1 physical timer's
  comparator -/
  | msrCntpCval (x : UInt64)
  /-- `msr cntp_ctl_el0, Xt` with `Xt = x`: its control (`ENABLE`, `IMASK`) -/
  | msrCntpCtl (x : UInt64)
  /-- `msr tpidr_el1, Xt` with `Xt = x`: the EL1 software thread ID
  register (pt-os keeps the core's `PerCpu` address there) -/
  | msrTpidr (x : UInt64)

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
  | .daifSet imm, s => s.setDAIF (s.daifBits ||| imm.toNat)
  | .daifClr imm, s => s.setDAIF (s.daifBits &&& (15 - imm.toNat))
  | .msrDaif x, s => s.setDAIF (fld (bv x) 6 4)
  | .msrCntpCval x, s => { s with sys := { s.sys with CNTP_CVAL_EL0 := bv x } }
  | .msrCntpCtl x, s => { s with sys := { s.sys with CNTP_CTL_EL0 := BitVec.ofNat 64 (fld (bv x) 0 2) } }
  | .msrTpidr x, s => { s with sys := { s.sys with TPIDR_EL1 := bv x } }

/-- A sequence of instructions, oldest first. -/
def run : List Insn → State → State
  | [], s => s
  | i :: is, s => run is (i.exec s)

theorem run_append (a b : List Insn) (s : State) : run (a ++ b) s = run b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i is ih => exact ih (i.exec s)

/-! ## `DAIF` as the translated code sees it

A unit whose `asm!` reads or writes `DAIF` has a field `St.daif`: the value
`mrs Xt, daif` reads (`daifOf`: bits 9 to 6, the rest zero). The writes
update it as `Insn.exec` updates `PSTATE`. That `St.daif` stays `daifOf`
of the machine is not proved: no isolation proof depends on `DAIF`
(`KStep.other` allows any `PSTATE` change), and the translated code only
saves and restores it. -/

/-- `DAIF` after `msr daifset, #imm` from `d`. -/
def daifSetVal (d imm : UInt64) : UInt64 := d ||| ((imm &&& 15) <<< 6)

/-- `DAIF` after `msr daifclr, #imm` from `d`. -/
def daifClrVal (d imm : UInt64) : UInt64 := d &&& ~~~((imm &&& 15) <<< 6)

/-- `DAIF` after `msr daif, x`. -/
def msrDaifVal (x : UInt64) : UInt64 := x &&& 960

/-- The value `mrs Xt, daif` reads in the model state `s` (`Arm64.sysRead`). -/
def daifOf (s : State) : UInt64 := UInt64.ofNat (s.daifBits * 2 ^ 6)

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

/-- `msr daifset, #imm` and `msr daifclr, #imm` at EL1: the model's `exec`
of the decoded instruction is `Insn.exec` followed by the PC advance. -/
theorem daifSet_exec (fail : Bool) (tr : Translator) (s : State) (imm : Nat) (hel : s.PSTATE.EL = .EL1) (h : imm < 2 ^ 64) :
    Arm64.exec fail tr (.MSR_IMM .DAIFSet imm) s = .ok ((Insn.daifSet (UInt64.ofNat imm)).exec s).next := by
  have e : Arm64.exec fail tr (.MSR_IMM .DAIFSet imm) s = (match s.PSTATE.EL with
      | .EL1 => Res.ok (s.setDAIF (s.daifBits ||| imm)).next
      | .EL0 => (match el0Access s (sreg 3 3 4 2 1) true with
        | .ok => Res.ok (s.setDAIF (s.daifBits ||| imm)).next
        | .undef => .exc .UNDEFINED
        | .trap => .exc (.SYSTRAP (sysTrapIss (sreg 3 3 4 2 1) 31 (!true))))) := rfl
  rw [e, hel]
  have hn : (UInt64.ofNat imm).toNat = imm := (UInt64.toNat_ofNat imm).trans (Nat.mod_eq_of_lt h)
  show Res.ok (s.setDAIF (s.daifBits ||| imm)).next = Res.ok (s.setDAIF (s.daifBits ||| (UInt64.ofNat imm).toNat)).next
  rw [hn]

theorem daifClr_exec (fail : Bool) (tr : Translator) (s : State) (imm : Nat) (hel : s.PSTATE.EL = .EL1) (h : imm < 2 ^ 64) :
    Arm64.exec fail tr (.MSR_IMM .DAIFClr imm) s = .ok ((Insn.daifClr (UInt64.ofNat imm)).exec s).next := by
  have e : Arm64.exec fail tr (.MSR_IMM .DAIFClr imm) s = (match s.PSTATE.EL with
      | .EL1 => Res.ok (s.setDAIF (s.daifBits &&& (15 - imm))).next
      | .EL0 => (match el0Access s (sreg 3 3 4 2 1) true with
        | .ok => Res.ok (s.setDAIF (s.daifBits &&& (15 - imm))).next
        | .undef => .exc .UNDEFINED
        | .trap => .exc (.SYSTRAP (sysTrapIss (sreg 3 3 4 2 1) 31 (!true))))) := rfl
  rw [e, hel]
  have hn : (UInt64.ofNat imm).toNat = imm := (UInt64.toNat_ofNat imm).trans (Nat.mod_eq_of_lt h)
  show Res.ok (s.setDAIF (s.daifBits &&& (15 - imm))).next = Res.ok (s.setDAIF (s.daifBits &&& (15 - (UInt64.ofNat imm).toNat))).next
  rw [hn]

/-- `msr daif, Xt` at EL1, if `Xt` holds the operand. -/
theorem msrDaif_exec (fail : Bool) (tr : Translator) (t : Nat) (s : State) (x : UInt64)
    (hel : s.PSTATE.EL = .EL1) (hx : s.rX t = bv x) :
    Arm64.exec fail tr (.MSR_REG (sreg 3 3 4 2 1) t) s = .ok ((Insn.msrDaif x).exec s).next := by
  have hw : sysWrite s (sreg 3 3 4 2 1) (s.rX t) = .some (s.setDAIF (fld (s.rX t) 6 4)) := rfl
  have e : Arm64.exec fail tr (.MSR_REG (sreg 3 3 4 2 1) t) s = (match s.PSTATE.EL with
      | .EL1 => (match sysWrite s (sreg 3 3 4 2 1) (s.rX t) with
        | .some s' => Res.ok s'.next
        | .none => .exc .UNDEFINED)
      | .EL0 => (match el0Access s (sreg 3 3 4 2 1) true with
        | .ok => (match sysWrite s (sreg 3 3 4 2 1) (s.rX t) with
          | .some s' => Res.ok s'.next
          | .none => .exc .UNDEFINED)
        | .undef => .exc .UNDEFINED
        | .trap => .exc (.SYSTRAP (sysTrapIss (sreg 3 3 4 2 1) t (!true))))) := rfl
  rw [e, hel, hw, hx]
  rfl

/-- `msr daifset, #2` (`0xd50342df`, IRQs masked) and `msr daif, x8`
(`0xd51b4228`) decode to these operations. -/
theorem decode_daifset2 : Arm64.decode 0xd50342df = .MSR_IMM .DAIFSet 2 := rfl
theorem decode_msr_daif : Arm64.decode 0xd51b4228 = .MSR_REG (sreg 3 3 4 2 1) 8 := rfl

/-- `msr cntp_cval_el0, Xt` and `msr cntp_ctl_el0, Xt` at EL1, if `Xt`
holds the operand: the model's `exec` of the decoded instruction is
`Insn.exec` followed by the PC advance. -/
theorem msrCntpCval_exec (fail : Bool) (tr : Translator) (t : Nat) (s : State) (x : UInt64)
    (hel : s.PSTATE.EL = .EL1) (hx : s.rX t = bv x) :
    Arm64.exec fail tr (.MSR_REG (sreg 3 3 14 2 2) t) s = .ok ((Insn.msrCntpCval x).exec s).next := by
  have hw : sysWrite s (sreg 3 3 14 2 2) (s.rX t) = .some { s with sys := { s.sys with CNTP_CVAL_EL0 := s.rX t } } := rfl
  have e : Arm64.exec fail tr (.MSR_REG (sreg 3 3 14 2 2) t) s = (match s.PSTATE.EL with
      | .EL1 => (match sysWrite s (sreg 3 3 14 2 2) (s.rX t) with
        | .some s' => Res.ok s'.next
        | .none => .exc .UNDEFINED)
      | .EL0 => (match el0Access s (sreg 3 3 14 2 2) true with
        | .ok => (match sysWrite s (sreg 3 3 14 2 2) (s.rX t) with
          | .some s' => Res.ok s'.next
          | .none => .exc .UNDEFINED)
        | .undef => .exc .UNDEFINED
        | .trap => .exc (.SYSTRAP (sysTrapIss (sreg 3 3 14 2 2) t (!true))))) := rfl
  rw [e, hel, hw, hx]
  rfl

theorem msrCntpCtl_exec (fail : Bool) (tr : Translator) (t : Nat) (s : State) (x : UInt64)
    (hel : s.PSTATE.EL = .EL1) (hx : s.rX t = bv x) :
    Arm64.exec fail tr (.MSR_REG (sreg 3 3 14 2 1) t) s = .ok ((Insn.msrCntpCtl x).exec s).next := by
  have hw : sysWrite s (sreg 3 3 14 2 1) (s.rX t) =
      .some { s with sys := { s.sys with CNTP_CTL_EL0 := BitVec.ofNat 64 (fld (s.rX t) 0 2) } } := rfl
  have e : Arm64.exec fail tr (.MSR_REG (sreg 3 3 14 2 1) t) s = (match s.PSTATE.EL with
      | .EL1 => (match sysWrite s (sreg 3 3 14 2 1) (s.rX t) with
        | .some s' => Res.ok s'.next
        | .none => .exc .UNDEFINED)
      | .EL0 => (match el0Access s (sreg 3 3 14 2 1) true with
        | .ok => (match sysWrite s (sreg 3 3 14 2 1) (s.rX t) with
          | .some s' => Res.ok s'.next
          | .none => .exc .UNDEFINED)
        | .undef => .exc .UNDEFINED
        | .trap => .exc (.SYSTRAP (sysTrapIss (sreg 3 3 14 2 1) t (!true))))) := rfl
  rw [e, hel, hw, hx]
  rfl

/-- `msr cntp_cval_el0, x8` (`0xd51be248`) and `msr cntp_ctl_el0, x9`
(`0xd51be229`) decode to these operations. -/
theorem decode_msr_cntp_cval : Arm64.decode 0xd51be248 = .MSR_REG (sreg 3 3 14 2 2) 8 := rfl
theorem decode_msr_cntp_ctl : Arm64.decode 0xd51be229 = .MSR_REG (sreg 3 3 14 2 1) 9 := rfl

/-- `msr tpidr_el1, Xt` at EL1, if `Xt` holds the operand. -/
theorem msrTpidr_exec (fail : Bool) (tr : Translator) (t : Nat) (s : State) (x : UInt64)
    (hel : s.PSTATE.EL = .EL1) (hx : s.rX t = bv x) :
    Arm64.exec fail tr (.MSR_REG (sreg 3 0 13 0 4) t) s = .ok ((Insn.msrTpidr x).exec s).next := by
  have hw : sysWrite s (sreg 3 0 13 0 4) (s.rX t) = .some { s with sys := { s.sys with TPIDR_EL1 := s.rX t } } := rfl
  have e : Arm64.exec fail tr (.MSR_REG (sreg 3 0 13 0 4) t) s = (match s.PSTATE.EL with
      | .EL1 => (match sysWrite s (sreg 3 0 13 0 4) (s.rX t) with
        | .some s' => Res.ok s'.next
        | .none => .exc .UNDEFINED)
      | .EL0 => (match el0Access s (sreg 3 0 13 0 4) true with
        | .ok => (match sysWrite s (sreg 3 0 13 0 4) (s.rX t) with
          | .some s' => Res.ok s'.next
          | .none => .exc .UNDEFINED)
        | .undef => .exc .UNDEFINED
        | .trap => .exc (.SYSTRAP (sysTrapIss (sreg 3 0 13 0 4) t (!true))))) := rfl
  rw [e, hel, hw, hx]
  rfl

/-- `msr tpidr_el1, x8` (`0xd518d088`) decodes to this operation. -/
theorem decode_msr_tpidr : Arm64.decode 0xd518d088 = .MSR_REG (sreg 3 0 13 0 4) 8 := rfl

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

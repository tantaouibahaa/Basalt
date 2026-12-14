/-!
# Proofs about the model

Showing the model is usable for proofs, not only for evaluation:

* `ADDS`/`SUBS` set NZCV exactly as `BitVec.adc`, so the stdlib's `adc`
  lemmas give the carry and zero flags in arithmetic terms;
* decoding and executing a concrete word on a *symbolic* state;
* isolation: a descriptor without EL0 access (AP = 00 or 10) makes every
  EL0 data access fault, whether the lookup is a fresh walk or a stale
  TLB entry; with UXN the instruction fetch faults too;
* after `TLBI ASIDE1, Xt`, no TLB entry tagged with that ASID remains, so
  every cached translation usable under that ASID is global.
-/

import Arm64.Examples

namespace Arm64.Proofs

open Arm64

/-! ## Frame lemmas -/

theorem wX_PSTATE (s : State) (n : Nat) (v : BitVec 64) : (s.wX n v).PSTATE = s.PSTATE := by
  unfold State.wX
  split <;> rfl

theorem wX_rX_self (s : State) (n : Nat) (v : BitVec 64) (h : n < 31) : (s.wX n v).rX n = v := by
  unfold State.wX State.rX
  rw [dif_pos h, dif_pos h]
  exact if_pos rfl

theorem next_PSTATE (s : State) : s.next.PSTATE = s.PSTATE := rfl

theorem setNZCV_nzcv (s : State) (f : BitVec.Nzcv) : (s.setNZCV f).nzcv = f := by
  cases f
  rfl

/-- With the instance taken from `h` (not synthesized), so that a
statement about `2 ^ 64` needs no arithmetic to check. -/
theorem eq_decide_iff {p : Prop} {inst : Decidable p} {b : Bool} (h : b = @decide p inst) : b = true ↔ p := by
  rw [h]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-! ## ADDS / SUBS and `AddWithCarry` -/

/-- `ADDS Xd, Xn|SP, #imm` is `AddWithCarry(X[n], imm, 0)`. -/
theorem exec_adds_imm (fail : Bool) (tr : Translator) (d n : Nat) (imm : BitVec 64) (s : State) :
    exec fail tr (.ADD_SUB_IMM true false true d n imm) s =
      .ok ((s.setNZCV (BitVec.adc (s.rXSP n) imm false).2).wX d (BitVec.adc (s.rXSP n) imm false).1).next := rfl

/-- `SUBS Xd, Xn|SP, #imm` (and `CMP`) is `AddWithCarry(X[n], NOT(imm), 1)`. -/
theorem exec_subs_imm (fail : Bool) (tr : Translator) (d n : Nat) (imm : BitVec 64) (s : State) :
    exec fail tr (.ADD_SUB_IMM true true true d n imm) s =
      .ok ((s.setNZCV (BitVec.adc (s.rXSP n) (~~~imm) true).2).wX d (BitVec.adc (s.rXSP n) (~~~imm) true).1).next :=
  rfl

theorem adds_imm_nzcv {fail : Bool} {tr : Translator} {d n : Nat} {imm : BitVec 64} {s s' : State}
    (h : exec fail tr (.ADD_SUB_IMM true false true d n imm) s = .ok s') :
    s'.nzcv = (BitVec.adc (s.rXSP n) imm false).2 := by
  rw [exec_adds_imm] at h
  injection h with h
  rw [← h]
  show State.nzcv ((s.setNZCV _).wX d _) = _
  unfold State.nzcv
  rw [wX_PSTATE]
  exact setNZCV_nzcv s _

theorem subs_imm_nzcv {fail : Bool} {tr : Translator} {d n : Nat} {imm : BitVec 64} {s s' : State}
    (h : exec fail tr (.ADD_SUB_IMM true true true d n imm) s = .ok s') :
    s'.nzcv = (BitVec.adc (s.rXSP n) (~~~imm) true).2 := by
  rw [exec_subs_imm] at h
  injection h with h
  rw [← h]
  show State.nzcv ((s.setNZCV _).wX d _) = _
  unfold State.nzcv
  rw [wX_PSTATE]
  exact setNZCV_nzcv s _

/-- The carry of `ADDS` is unsigned overflow (`BitVec.adc_false_c`). -/
theorem adds_imm_C {fail : Bool} {tr : Translator} {d n : Nat} {imm : BitVec 64} {s s' : State}
    (h : exec fail tr (.ADD_SUB_IMM true false true d n imm) s = .ok s') :
    s'.PSTATE.C = true ↔ 2 ^ 64 ≤ (s.rXSP n).toNat + imm.toNat := by
  have e := congrArg BitVec.Nzcv.c (adds_imm_nzcv h)
  rw [BitVec.adc_false_c] at e
  exact eq_decide_iff e

/-- The result of `ADDS` is the 64-bit sum (`BitVec.adc_false_fst`). -/
theorem adds_imm_result {fail : Bool} {tr : Translator} {d n : Nat} {imm : BitVec 64} {s s' : State}
    (h : exec fail tr (.ADD_SUB_IMM true false true d n imm) s = .ok s') (hd : d < 31) :
    s'.rX d = s.rXSP n + imm := by
  rw [exec_adds_imm] at h
  injection h with h
  rw [← h]
  show State.rX ((s.setNZCV _).wX d _) d = _
  rw [wX_rX_self _ _ _ hd]
  rfl

/-- `CMP`'s carry is "no borrow": `imm ≤ X[n]` unsigned (`BitVec.adc_sub_c`). -/
theorem subs_imm_C {fail : Bool} {tr : Translator} {d n : Nat} {imm : BitVec 64} {s s' : State}
    (h : exec fail tr (.ADD_SUB_IMM true true true d n imm) s = .ok s') :
    s'.PSTATE.C = decide (imm.toNat ≤ (s.rXSP n).toNat) := by
  have e := congrArg BitVec.Nzcv.c (subs_imm_nzcv h)
  rw [BitVec.adc_sub_c] at e
  exact e

/-- `CMP`'s zero flag is equality (`BitVec.adc_sub_z`). -/
theorem subs_imm_Z {fail : Bool} {tr : Translator} {d n : Nat} {imm : BitVec 64} {s s' : State}
    (h : exec fail tr (.ADD_SUB_IMM true true true d n imm) s = .ok s') :
    s'.PSTATE.Z = decide (s.rXSP n = imm) := by
  have e := congrArg BitVec.Nzcv.z (subs_imm_nzcv h)
  rw [BitVec.adc_sub_z] at e
  exact e

/-! ## Decode and execute on a symbolic state -/

/-! The following are `example`s rather than theorems: they evaluate the
decoder on a 32-bit word (and `step` on a concrete state), which the
kernel does with its GMP-backed `Nat` operations. `checker2` has no `Nat`
acceleration, so as named declarations they would not survive the export
round trip within its work budget. -/

/-- `adds x0, x0, #1` (0xb1000400), decoded and executed on any state
that is not in the illegal execution state. -/
example (fail : Bool) (tr : Translator) (s : State) (hIL : s.PSTATE.IL = false) :
    execWord fail tr 0xb1000400 s =
      .normal ((s.setNZCV (BitVec.adc (s.rXSP 0) 1 false).2).wX 0 (BitVec.adc (s.rXSP 0) 1 false).1).next := by
  unfold execWord
  rw [hIL]
  rfl

/-- The carry it produces, by the `adc` lemmas: the unsigned overflow of
`X0 + 1`. -/
example (s : State) (hIL : s.PSTATE.IL = false) :
    (execWord false (translate s) 0xb1000400 s).state.PSTATE.C = decide (2 ^ 64 ≤ (s.rX 0).toNat + 1) := by
  have hw : execWord false (translate s) 0xb1000400 s =
      .normal ((s.setNZCV (BitVec.adc (s.rXSP 0) 1 false).2).wX 0 (BitVec.adc (s.rXSP 0) 1 false).1).next := by
    unfold execWord
    rw [hIL]
    rfl
  rw [hw]
  have e := congrArg PState.C
    (wX_PSTATE (s.setNZCV (BitVec.adc (s.rXSP 0) 1 false).2) 0 (BitVec.adc (s.rXSP 0) 1 false).1)
  exact e.trans (BitVec.adc_false_c (s.rXSP 0) 1)

/-- `add x0, x0, #1` decoded and executed on a concrete state, by
`decide` (the full `step`: fetch, translate, decode, execute). -/
example : (step (Examples.prog 0x91000400 [(0, 41)])).state.rX 0 = 42 := by decide

/-! ## Isolation: EL0 cannot use a descriptor without EL0 access -/

/-- The core of isolation. With the MMU on, at EL0, a lookup result `e`
(a fresh walk *or any TLB entry*, stale or not) whose AP gives EL0 no
access (`AP[1] = 0`: AP = 00 or 10) makes every data access fault with a
permission fault at the entry's level. -/
theorem el0_data_access_faults (s : State) (e : TlbEntry) (acc : AccType) (va : BitVec 64)
    (hM : bit s.sys.SCTLR_EL1 0 = true) (hEL : s.PSTATE.EL = .EL0) (hAP : e.AP % 2 = 0) (hacc : acc ≠ .FETCH) :
    translateUsing s (.ok e) acc va = .fault ⟨.PERMISSION, e.level, va, acc⟩ := by
  have hp : permits e .EL0 acc (bit s.sys.SCTLR_EL1 19) = false := by
    cases acc with
    | FETCH => exact absurd rfl hacc
    | READ =>
      show (e.AP % 2 == 1) = false
      rw [hAP]
    | WRITE =>
      show ((e.AP % 2 == 1) && !(e.AP / 2 == 1)) = false
      rw [hAP]
      rfl
  unfold translateUsing
  rw [hM, hEL, hp]
  rfl

/-- With UXN set as well (pt-os maps kernel memory AP = 00, UXN), EL0
cannot fetch instructions from it either. -/
theorem el0_fetch_faults (s : State) (e : TlbEntry) (va : BitVec 64)
    (hM : bit s.sys.SCTLR_EL1 0 = true) (hEL : s.PSTATE.EL = .EL0) (hX : e.UXN = true) :
    translateUsing s (.ok e) .FETCH va = .fault ⟨.PERMISSION, e.level, va, .FETCH⟩ := by
  have hp : permits e .EL0 .FETCH (bit s.sys.SCTLR_EL1 19) = false := by
    show (!(e.UXN || _)) = false
    rw [hX]
    rfl
  unfold translateUsing
  rw [hM, hEL, hp]
  rfl

/-- A leaf descriptor with `AP[1] = 0` (AP = 00 or 10) yields an entry
without EL0 access (hierarchical APTable can only remove access). -/
theorem leafEntry_no_el0 {desc : BitVec 64} {level : Nat} {va : BitVec 64} {asid : BitVec 16}
    {a0 a1 x0 x1 : Bool} {e : TlbEntry} (h : leafEntry desc level va asid a0 a1 x0 x1 = .ok e)
    (h6 : bit desc 6 = false) : e.AP % 2 = 0 := by
  unfold leafEntry at h
  by_cases hAF : (!bit desc 10) = true
  · rw [if_pos hAF] at h
    cases h
  · rw [if_neg hAF] at h
    injection h with h
    rw [← h]
    show (2 * b2n (bit desc 7 || a1) + b2n (bit desc 6 && !a0)) % 2 = 0
    rw [h6]
    show (2 * b2n (bit desc 7 || a1) + 0) % 2 = 0
    rw [Nat.add_zero]
    exact Nat.mul_mod_right 2 _

/-- Isolation at the specification level: every lookup the architecture
allows for an EL0 data access (fresh or cached) faults, provided every
candidate entry gives EL0 no access. -/
theorem el0_isolation (s : State) (va : BitVec 64) (acc : AccType) (r : WalkResult)
    (_hr : LookupChoice s va r) (hM : bit s.sys.SCTLR_EL1 0 = true) (hEL : s.PSTATE.EL = .EL0)
    (hacc : acc ≠ .FETCH) (hno : ∀ e, r = .ok e → e.AP % 2 = 0) :
    ∃ f, translateUsing s r acc va = .fault f := by
  cases r with
  | ok e => exact ⟨_, el0_data_access_faults s e acc va hM hEL (hno e rfl) hacc⟩
  | fault ty lvl =>
    refine ⟨⟨ty, lvl, va, acc⟩, ?_⟩
    unfold translateUsing
    rw [hM]
    rfl

/-! ## TLB invalidation -/

theorem mem_filterL {α : Type} (p : α → Bool) (a : α) (l : List α) :
    Mem a (filterL p l) → p a = true ∧ Mem a l := by
  induction l with
  | nil => intro h; cases h
  | cons b l ih =>
    intro h
    unfold filterL at h
    by_cases hb : p b = true
    · rw [if_pos hb] at h
      cases h with
      | head => exact ⟨hb, Mem.head l⟩
      | tail _ h' => exact ⟨(ih h').1, Mem.tail _ (ih h').2⟩
    · rw [if_neg hb] at h
      exact ⟨(ih h).1, Mem.tail _ (ih h).2⟩

theorem bool_eq_false {b : Bool} (h : ¬b = true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

theorem bv_beq_self {w : Nat} (x : BitVec w) : (x == x) = true := decide_eq_true rfl

theorem bv_eq_of_beq {w : Nat} {x y : BitVec w} (h : (x == y) = true) : x = y := of_decide_eq_true h

/-- After `TLBI ASIDE1, Xt`, no entry tagged with the ASID of `Xt` is
left. -/
theorem tlbi_aside1_removes (s : State) (val : BitVec 64) (e : TlbEntry)
    (h : Mem e (tlbi .ASIDE1 val s).tlb) : ¬(e.nG = true ∧ e.asid = tlbiAsid s val) := by
  intro hc
  have hk := (mem_filterL _ e s.tlb h).1
  have hk' : (!(e.nG && e.asid == tlbiAsid s val)) = true := hk
  rw [hc.1, hc.2, bv_beq_self] at hk'
  cases hk'

/-- Hence any cached translation still usable under that ASID is a
global one: stale non-global translations of the address space are gone. -/
theorem tlbi_aside1_cached_global (s : State) (val va : BitVec 64) (e : TlbEntry)
    (hm : Mem e (tlbi .ASIDE1 val s).tlb) (hmatch : e.matches (tlbiAsid s val) va = true) : e.nG = false := by
  by_cases hn : e.nG = true
  · exfalso
    have h1 : ((!e.nG || e.asid == tlbiAsid s val) && e.coversVA va) = true := hmatch
    rw [hn] at h1
    by_cases hb : (e.asid == tlbiAsid s val) = true
    · exact tlbi_aside1_removes s val e hm ⟨hn, bv_eq_of_beq hb⟩
    · rw [bool_eq_false hb] at h1
      cases h1
  · exact bool_eq_false hn

/-- The instruction: at EL1, `TLBI ASIDE1` applies `tlbi` and advances. -/
theorem exec_tlbi_el1 (fail : Bool) (tr : Translator) (op : TlbiOp) (t : Nat) (s : State)
    (h : s.PSTATE.EL = .EL1) : exec fail tr (.TLBI op t) s = .ok (tlbi op (s.rX t) s).next := by
  have e : exec fail tr (.TLBI op t) s = (match s.PSTATE.EL with
      | .EL0 => (Res.exc Exception.UNDEFINED : Res State)
      | .EL1 => Res.ok (tlbi op (s.rX t) s).next) := rfl
  rw [e, h]

end Arm64.Proofs

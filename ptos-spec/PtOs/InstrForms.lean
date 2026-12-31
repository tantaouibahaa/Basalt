/-!
# Instruction forms used by the compiled Rust

What one instruction of the model does, for the forms rustc emits in the
functions proved on their bytes (`PtOs/RustCalls.lean`,
`PtOs/El0IrqBin.lean`, `PtOs/FrameBin.lean`): `exec` of the decoded
instruction as an explicit state, with memory accesses through a
translation that is the identity on the address used.
-/

import Arm64.SymTrap

namespace PtOs

open Arm64

/-! ## Loads, stores, arithmetic and branches -/

/-- `LDR Xt, [Xt, #off]` (base and destination the same register, no
writeback) loading the 8 bytes at `a`. -/
theorem exec_ldr_self (tr : Translator) (s : State) (t : Nat) (off a : BitVec 64) (ha : s.rXSP t + off = a)
    (hal : a.toNat % 8 = 0) (ht : ∃ d, tr .READ a = .ok a d) :
    exec false tr (.LDST .LOAD 3 false 64 t t (.imm off false false) false) s =
      .ok (s.wX t (BitVec.ofNat 64 (readLE s.mem a 8))).next := by
  show ((memRead tr s (s.rXSP t + off) 8 false).bind fun v =>
    Res.ok (State.next (if (t == t && t != 31) = true then s.wX t (loadExt 8 false 64 v) else s.wX t (loadExt 8 false 64 v)))) = _
  rw [ha, memRead_id tr s a _ hal ht]
  show Res.ok (State.next (if (t == t && t != 31) = true then s.wX t (loadExt 8 false 64 (readLE s.mem a 8))
    else s.wX t (loadExt 8 false 64 (readLE s.mem a 8)))) = _
  rw [loadExt_8']
  cases (t == t && t != 31) <;> rfl

/-- `LDRB Wt, [Xn, #off]` loading the byte at `a` (zero-extended). -/
theorem exec_ldrb (tr : Translator) (s : State) (t n : Nat) (off a : BitVec 64) (ha : s.rXSP n + off = a)
    (ht : ∃ d, tr .READ a = .ok a d) :
    exec false tr (.LDST .LOAD 0 false 32 t n (.imm off false false) false) s =
      .ok (s.wX t (BitVec.ofNat 64 (readLE s.mem a 1))).next := by
  show ((memRead tr s (s.rXSP n + off) 1 false).bind fun v =>
    Res.ok (State.next (if (n == t && n != 31) = true then s.wX t (loadExt 1 false 32 v) else s.wX t (loadExt 1 false 32 v)))) = _
  rw [ha, memRead_id tr s a _ (Nat.mod_one _) ht]
  have e : loadExt 1 false 32 (readLE s.mem a 1) = BitVec.ofNat 64 (readLE s.mem a 1) := by
    show BitVec.ofNat 64 (readLE s.mem a 1 % 2 ^ 8) = _
    rw [Nat.mod_eq_of_lt (readLE_lt s.mem 1 a)]
  show Res.ok (State.next (if (n == t && n != 31) = true then s.wX t (loadExt 1 false 32 (readLE s.mem a 1))
    else s.wX t (loadExt 1 false 32 (readLE s.mem a 1)))) = _
  rw [e]
  cases (n == t && n != 31) <;> rfl

/-- `CMP Xn, #imm` (`SUBS XZR, Xn, #imm`). -/
theorem exec_cmpImm (tr : Translator) (s : State) (n : Nat) (imm : BitVec 64) (hn : n < 31) :
    exec false tr (.ADD_SUB_IMM true true true 31 n imm) s =
      .ok { s.setNZCV (BitVec.adc (s.rX n) (~~~imm) true).2 with PC := s.PC + 4 } := by
  show Res.ok (State.next ((s.setNZCV (BitVec.adc (s.rXSP n) (~~~imm) true).2).wX 31 (BitVec.adc (s.rXSP n) (~~~imm) true).1)) = _
  rw [rXSP_lt s n hn]
  rfl

/-- `B.cond`, not taken. -/
theorem exec_bcond_not (tr : Translator) (s : State) (c : Nat) (off : BitVec 64) (h : condHolds c s = false) :
    exec false tr (.B_COND c off) s = .ok s.next := by
  show Res.ok (if condHolds c s then { s with PC := s.PC + off } else s.next) = _
  rw [h]
  rfl

/-- `B.cond`, taken. -/
theorem exec_bcond_taken (tr : Translator) (s : State) (c : Nat) (off : BitVec 64) (h : condHolds c s = true) :
    exec false tr (.B_COND c off) s = .ok { s with PC := s.PC + off } := by
  show Res.ok (if condHolds c s then { s with PC := s.PC + off } else s.next) = _
  rw [h]
  rfl

theorem exec_nop (tr : Translator) (s : State) : exec false tr .NOP s = .ok s.next := rfl

/-- `ADR Xd, label`. -/
theorem exec_adr (tr : Translator) (s : State) (d : Nat) (imm : BitVec 64) :
    exec false tr (.ADR false d imm) s = .ok (s.wX d (s.PC + imm)).next := rfl

/-- `ADD Xd, Xn, Xm, LSL #amt`. -/
theorem exec_addLsl (tr : Translator) (s : State) (d n m amt : Nat) :
    exec false tr (.ADD_SUB_SHIFT true false false d n m .LSL amt) s =
      .ok (s.wX d (s.rX n + BitVec.ofNat 64 (shiftW 64 (s.rX m).toNat .LSL amt))).next := rfl

/-- `ADD Xd, Xn, #imm` (`d`, `n` not SP). -/
theorem exec_addImm (tr : Translator) (s : State) (d n : Nat) (imm : BitVec 64) (hd : d < 31) (hn : n < 31) :
    exec false tr (.ADD_SUB_IMM true false false d n imm) s = .ok (s.wX d (s.rX n + imm)).next := by
  show Res.ok (State.next (s.wXSP d (BitVec.adc (s.rXSP n) imm false).1)) = _
  rw [rXSP_lt s n hn, wXSP_lt s d _ hd]
  rfl

/-- `MOV Wd, #imm` (`MOVZ`, 32-bit). -/
theorem exec_movzW (tr : Translator) (s : State) (d : Nat) (imm : BitVec 16) :
    exec false tr (.MOVE_WIDE false .Z d imm 0) s = .ok (s.wX d (BitVec.ofNat 64 imm.toNat)).next := by
  show Res.ok (State.next (s.wX d (BitVec.ofNat 64 (imm.toNat * 2 ^ 0)))) = _
  rw [Nat.pow_zero, Nat.mul_one]

/-- `CBZ Wt, off`, taken. -/
theorem exec_cbzW_zero (tr : Translator) (s : State) (t : Nat) (off : BitVec 64)
    (hz : (trunc false (s.rX t)).toNat = 0) : exec false tr (.CBZ false false t off) s = .ok { s with PC := s.PC + off } := by
  show Res.ok (if ((trunc false (s.rX t)).toNat == 0) != false then { s with PC := s.PC + off } else s.next) = _
  rw [hz]
  rfl

/-- `CBZ Wt, off`, not taken. -/
theorem exec_cbzW_ne (tr : Translator) (s : State) (t : Nat) (off : BitVec 64)
    (hz : (trunc false (s.rX t)).toNat ≠ 0) : exec false tr (.CBZ false false t off) s = .ok s.next := by
  show Res.ok (if ((trunc false (s.rX t)).toNat == 0) != false then { s with PC := s.PC + off } else s.next) = _
  have e : ((trunc false (s.rX t)).toNat == 0) = false := by
    cases h : ((trunc false (s.rX t)).toNat == 0)
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true _ _ h) hz
  rw [e]
  rfl

/-- `cmp x, #k; b.hi`: the branch is taken exactly when `x > k`. -/
theorem hi_cmpV (x k : BitVec 64) :
    ((BitVec.adc x (~~~k) true).2.c && !(BitVec.adc x (~~~k) true).2.z) = decide (k.toNat < x.toNat) := by
  rw [BitVec.adc_sub_c, BitVec.adc_sub_z]
  by_cases h : k.toNat < x.toNat
  · have h1 : x ≠ k := by
      intro e
      rw [e] at h
      exact Nat.lt_irrefl _ h
    rw [decide_eq_true (Nat.le_of_lt h), decide_eq_false h1, decide_eq_true h]
    rfl
  · rw [decide_eq_false h]
    by_cases h2 : k.toNat ≤ x.toNat
    · have e : x = k := by
        apply BitVec.eq_of_toNat_eq
        omega
      rw [decide_eq_true h2, decide_eq_true e]
      rfl
    · rw [decide_eq_false h2]
      rfl

/-- The same with `k` a literal. -/
theorem hi_cmp (x : BitVec 64) (k : Nat) (hk : k < 2 ^ 64) :
    ((BitVec.adc x (~~~(BitVec.ofNat 64 k)) true).2.c && !(BitVec.adc x (~~~(BitVec.ofNat 64 k)) true).2.z) =
      decide (k < x.toNat) := by
  have hk' : (BitVec.ofNat 64 k).toNat = k := toNat_ofNat_lt hk
  rw [BitVec.adc_sub_c, BitVec.adc_sub_z]
  by_cases h : k < x.toNat
  · have h1 : x ≠ BitVec.ofNat 64 k := by
      intro e
      rw [e, hk'] at h
      exact Nat.lt_irrefl k h
    have h2 : (BitVec.ofNat 64 k).toNat ≤ x.toNat := by rw [hk']; exact Nat.le_of_lt h
    rw [decide_eq_true h2, decide_eq_false h1, decide_eq_true h]
    rfl
  · rw [decide_eq_false h]
    by_cases h2 : (BitVec.ofNat 64 k).toNat ≤ x.toNat
    · have e : x = BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq
        rw [hk'] at h2 ⊢
        omega
      rw [decide_eq_true h2, decide_eq_true e]
      rfl
    · rw [decide_eq_false h2]
      rfl

/-! ## Stack, `DAIF`, exclusives -/

theorem wX_pstate (s : State) (n : Nat) (v : BitVec 64) : (s.wX n v).PSTATE = s.PSTATE := by
  unfold State.wX
  by_cases h : n < 31
  · rw [dif_pos h]
  · rw [dif_neg h]

theorem beq_self_bv {w : Nat} (x : BitVec w) : (x == x) = true := decide_eq_true rfl

/-- `STR Xt, [SP, #off]!` (pre-index) at EL1h. -/
theorem exec_strPre (tr : Translator) (s : State) (t : Nat) (off a : BitVec 64) (hEL : s.PSTATE.EL = .EL1)
    (hSP : s.PSTATE.SPSel = true) (ha : s.SP_EL1 + off = a) (hal : a.toNat % 8 = 0)
    (ht : ∃ d, tr .WRITE a = .ok a d) :
    exec false tr (.LDST .STORE 3 false 64 t 31 (.imm off true false) false) s =
      .ok { s with mem := writeLE s.mem a (s.rX t).toNat 8, SP_EL1 := a, PC := s.PC + 4 } := by
  have e1 : s.rXSP 31 + off = a := by rw [rXSP_31 s hEL hSP]; exact ha
  show ((memWrite tr s (s.rXSP 31 + off) (2 ^ 3) (storeVal s t (2 ^ 3)) false).bind fun s1 =>
    Res.ok (State.next (s1.wXSP 31 (s.rXSP 31 + off)))) = _
  rw [e1, memWrite_id tr s a _ _ hal ht]
  show Res.ok (State.next (({ s with mem := writeLE s.mem a (storeVal s t 8) 8 } : State).wXSP 31 a)) = _
  rw [wXSP_31_mem s _ a hEL hSP, storeVal_8]
  rfl

/-- `LDR Xt, [SP], #off` (post-index) at EL1h. -/
theorem exec_ldrPost (tr : Translator) (s : State) (t : Nat) (off : BitVec 64) (r1 : Nat) (ht31 : t < 31)
    (hEL : s.PSTATE.EL = .EL1) (hSP : s.PSTATE.SPSel = true) (hal : s.SP_EL1.toNat % 8 = 0)
    (ht : ∃ d, tr .READ s.SP_EL1 = .ok s.SP_EL1 d) (hr1 : readLE s.mem s.SP_EL1 8 = r1) :
    exec false tr (.LDST .LOAD 3 false 64 t 31 (.imm off true true) false) s =
      .ok { s.wX t (BitVec.ofNat 64 r1) with SP_EL1 := s.SP_EL1 + off, PC := s.PC + 4 } := by
  have e1 : s.rXSP 31 = s.SP_EL1 := rXSP_31 s hEL hSP
  show ((memRead tr s (s.rXSP 31) (2 ^ 3) false).bind fun v =>
    Res.ok (State.next (if (31 == t && 31 != 31) = true then s.wX t (loadExt (2 ^ 3) false 64 v)
      else (s.wX t (loadExt (2 ^ 3) false 64 v)).wXSP 31 (s.rXSP 31 + off)))) = _
  rw [e1, memRead_id tr s _ _ hal ht]
  have hc : (31 == t && 31 != 31) = false := by cases (31 == t) <;> rfl
  rw [hc]
  show Res.ok (State.next ((s.wX t (loadExt 8 false 64 (readLE s.mem s.SP_EL1 8))).wXSP 31 (s.SP_EL1 + off))) = _
  rw [loadExt_8', hr1]
  have h1 : (s.wX t (BitVec.ofNat 64 r1)).PSTATE.EL = .EL1 := by rw [wX_pstate]; exact hEL
  have h2 : (s.wX t (BitVec.ofNat 64 r1)).PSTATE.SPSel = true := by rw [wX_pstate]; exact hSP
  rw [wXSP_31 _ _ h1 h2]
  show Res.ok { s.wX t (BitVec.ofNat 64 r1) with SP_EL1 := s.SP_EL1 + off, PC := (s.wX t (BitVec.ofNat 64 r1)).PC + 4 } = _
  rw [wX_PC]

/-- `MSR DAIFSet, #imm` at EL1. -/
theorem exec_daifSet (tr : Translator) (s : State) (imm : Nat) (hEL : s.PSTATE.EL = .EL1) :
    exec false tr (.MSR_IMM .DAIFSet imm) s = .ok { s.setDAIF (s.daifBits ||| imm) with PC := s.PC + 4 } := by
  unfold exec sysGate
  rw [hEL]
  rfl

/-- `CBZ Xt, off`, not taken. -/
theorem exec_cbzX_ne (tr : Translator) (s : State) (t : Nat) (off : BitVec 64) (hz : (s.rX t).toNat ≠ 0) :
    exec false tr (.CBZ true false t off) s = .ok s.next := by
  show Res.ok (if ((s.rX t).toNat == 0) != false then { s with PC := s.PC + off } else s.next) = _
  have e : ((s.rX t).toNat == 0) = false := by
    cases h : ((s.rX t).toNat == 0)
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true _ _ h) hz
  rw [e]
  rfl

/-- `CBZ Xt, off`, taken. -/
theorem exec_cbzX_zero (tr : Translator) (s : State) (t : Nat) (off : BitVec 64) (hz : (s.rX t).toNat = 0) :
    exec false tr (.CBZ true false t off) s = .ok { s with PC := s.PC + off } := by
  show Res.ok (if ((s.rX t).toNat == 0) != false then { s with PC := s.PC + off } else s.next) = _
  rw [hz]
  rfl

theorem alignFault_byte (s : State) (va : BitVec 64) (acc : AccType) : alignFault s va 1 true acc = .none := by
  unfold alignFault
  rw [Nat.mod_one]
  rfl

/-- `LDXRB`/`LDAXRB Wt, [Xn]` through the identity: the byte, and the
monitor armed on it. -/
theorem exec_ldxrb (tr : Translator) (s : State) (t n : Nat) (a : BitVec 64) (hn : n < 31) (ha : s.rX n = a)
    (ht : ∃ d, tr .READ a = .ok a d) :
    exec false tr (.LDXR 0 t n) s = .ok ({ s.wX t (BitVec.ofNat 64 (readLE s.mem a 1)) with excl := .some (a, 1) }).next := by
  obtain ⟨d, hd⟩ := ht
  have e : s.rXSP n = a := (rXSP_lt s n hn).trans ha
  show (match alignFault s (s.rXSP n) (2 ^ 0) true .READ with
    | .some e => .exc e
    | .none =>
      match tr .READ (s.rXSP n) with
      | .fault f => .exc (.DATA_ABORT f)
      | .ok pa _ => Res.ok ({ s.wX t (BitVec.ofNat 64 (readLE s.mem pa (2 ^ 0))) with excl := .some (pa, 2 ^ 0) }).next) = _
  rw [e, alignFault_byte s a .READ, hd]

/-- `STXRB`/`STLXRB Ws, Wt, [Xn]` through the identity, the monitor armed
on that byte: the store succeeds (`Ws = 0`) and the monitor is cleared. -/
theorem exec_stxrb (tr : Translator) (s : State) (st t n : Nat) (a : BitVec 64) (hn : n < 31) (ha : s.rX n = a)
    (hex : s.excl = .some (a, 1)) (ht : ∃ d, tr .WRITE a = .ok a d) :
    exec false tr (.STXR 0 st t n) s =
      .ok ({ ({ s with mem := writeLE s.mem a (storeVal s t 1) 1 } : State).wX st (BitVec.ofNat 64 0) with
        excl := .none }).next := by
  obtain ⟨d, hd⟩ := ht
  have e : s.rXSP n = a := (rXSP_lt s n hn).trans ha
  show (match alignFault s (s.rXSP n) (2 ^ 0) true .WRITE with
    | .some e => .exc e
    | .none =>
      match s.excl with
      | .none => Res.ok ({ s.wX st (BitVec.ofNat 64 (b2n true)) with excl := .none }).next
      | .some (mpa, _) =>
        match tr .WRITE (s.rXSP n) with
        | .fault f => .exc (.DATA_ABORT f)
        | .ok pa _ =>
          if (pa == mpa && !false) = true then
            Res.ok ({ ({ s with mem := writeLE s.mem pa (storeVal s t (2 ^ 0)) (2 ^ 0) } : State).wX st
              (BitVec.ofNat 64 (b2n false)) with excl := .none }).next
          else Res.ok ({ s.wX st (BitVec.ofNat 64 (b2n true)) with excl := .none }).next) = _
  rw [e, alignFault_byte s a .WRITE, hex, hd]
  have hb : (a == a && !false) = true := by rw [beq_self_bv]; rfl
  show (if (a == a && !false) = true then _ else _) = _
  rw [if_pos hb]
  rfl

/-- `CMP Wn, #imm` (`SUBS WZR, Wn, #imm`). -/
theorem exec_cmpW (tr : Translator) (s : State) (n : Nat) (imm : BitVec 64) (hn : n < 31) :
    exec false tr (.ADD_SUB_IMM false true true 31 n imm) s =
      .ok { s.setNZCV (addWithCarry false (trunc false (s.rX n)) (~~~imm) true).2 with PC := s.PC + 4 } := by
  show Res.ok (State.next ((s.setNZCV (addWithCarry false (trunc false (s.rXSP n)) (~~~imm) true).2).wX 31
    (addWithCarry false (trunc false (s.rXSP n)) (~~~imm) true).1)) = _
  rw [rXSP_lt s n hn]
  rfl

/-- `CSET Wd, ne` (`CSINC Wd, WZR, WZR, eq`): 1 when `Z` is clear. -/
theorem exec_csetNe (tr : Translator) (s : State) (d : Nat) :
    exec false tr (.CSEL false false true d 31 31 0) s =
      .ok (s.wX d (BitVec.ofNat 64 (if s.PSTATE.Z then 0 else 1))).next := by
  show Res.ok (State.next (s.wX d (trunc false (if condHolds 0 s then s.rX 31 else s.rX 31 + 1)))) = _
  have e : condHolds 0 s = s.PSTATE.Z := rfl
  rw [e]
  cases s.PSTATE.Z <;> rfl

/-- The 4-bit `DAIF` value `mrs Xt, DAIF` reads, back through `msr DAIF`. -/
theorem daif_back (d a i f : Bool) :
    nbit (fld (BitVec.ofNat 64 ((8 * b2n d + 4 * b2n a + 2 * b2n i + b2n f) * 2 ^ 6)) 6 4) 3 = d ∧
    nbit (fld (BitVec.ofNat 64 ((8 * b2n d + 4 * b2n a + 2 * b2n i + b2n f) * 2 ^ 6)) 6 4) 2 = a ∧
    nbit (fld (BitVec.ofNat 64 ((8 * b2n d + 4 * b2n a + 2 * b2n i + b2n f) * 2 ^ 6)) 6 4) 1 = i ∧
    nbit (fld (BitVec.ofNat 64 ((8 * b2n d + 4 * b2n a + 2 * b2n i + b2n f) * 2 ^ 6)) 6 4) 0 = f := by
  cases d <;> cases a <;> cases i <;> cases f <;> exact ⟨rfl, rfl, rfl, rfl⟩

end PtOs

/-!
# Further effects for running compiled functions

`PtOs/FrameBinSym.lean` has the effects of a leaf function. A function that calls
another also moves `SP`, saves and restores register pairs, flushes the
TLB and calls: the lemmas here. `on_start0` starts a run (`On`) at any
word of a function, so that a run can be cut at a `TLBI` or a call and
taken up again from the state after it.
-/

import PtOs.UnmapBinArith

namespace PtOs.FrameBin

open Arm64

/-- No register of `g` satisfies `q`. -/
def keysOut (q : Nat → Bool) : List (Nat × BitVec 64) → Bool
  | [] => true
  | (k, _) :: l => !q k && keysOut q l

theorem look_out (y : State) (q : Nat → Bool) (i : Nat) (hi : q i = true) :
    ∀ g, keysOut q g = true → look y g i = y.rX i := by
  intro g
  induction g with
  | nil => intro _; rfl
  | cons a l ih =>
    obtain ⟨k, v⟩ := a
    intro h
    have h' : (!q k && keysOut q l) = true := h
    have hk : i ≠ k := by
      intro e
      rw [← e, hi] at h'
      cases h'
    have hl : keysOut q l = true := by
      cases hq : q k with
      | true => rw [hq] at h'; cases h'
      | false => rw [hq] at h'; exact h'
    show (if i = k then v else look y l i) = _
    rw [if_neg hk]
    exact ih hl

section
variable {r : State} {W : Nat → Prop} {y : XState} {B : Nat} {ws : List (BitVec 32)} {p : Pt} {z : XState}

/-- A run starts at word `k` in any state whose `PC` is there. -/
theorem on_start0 (hc : CodeOk r W B ws) (hx : Ctx r W y.core) (k : Nat) (hpc : y.core.PC = BitVec.ofNat 64 (B + 4 * k))
    (hel : y.core.PSTATE.EL = .EL1) (hsp : y.core.PSTATE.SPSel = true) (hil : y.core.PSTATE.IL = false) :
    On r W y B ws ⟨k, y.core.mem, [], y.core.SP_EL1, y.core.nzcv, y.core.excl, false⟩ y :=
  ⟨hc, hx, hpc, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, hel, hsp, hil, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- An instruction whose only effect is `SP = v`. -/
theorem on_sp (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (i : Instr) (hc : coreWord w = true) (hd : decode w = i) (v : BitVec 64)
    (he : ∀ s : State, Known r W y B p s → exec false (translate s) i s = .ok { s with SP_EL1 := v, PC := s.PC + 4 }) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, sp := v } z' :=
  ⟨_, on_exec h hk w hw i hc hd _ (he z.core (on_known h)),
    ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv), on_pc h, h.mem,
      fun n => (rX_R rfl n).trans (h.x n), rfl, h.sp0, h.sys, h.tlb, h.el, h.spsel, h.il, h.fz, h.fc, h.ex, h.da, h.V⟩⟩

/-- `stp Xt, Xt2, [sp, #off]`. -/
theorem on_stpSp (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (t t2 : Nat) (off : BitVec 64) (hc : coreWord w = true)
    (hd : decode w = .LDST_PAIR .STORE 3 false t t2 31 off false false) (A : Nat) (hA : A + 16 ≤ 2 ^ 64)
    (ha : p.sp + off = BitVec.ofNat 64 A) (hal : A % 8 = 0) (hW : ∀ x, A ≤ x ∧ x < A + 16 → W x)
    (ht : IdAt r W .WRITE (BitVec.ofNat 64 A)) (ht2 : IdAt r W .WRITE (BitVec.ofNat 64 (A + 8))) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1,
      m := writeLE (writeLE p.m (BitVec.ofNat 64 A) (look y.core p.g t).toNat 8) (BitVec.ofNat 64 (A + 8))
        (look y.core p.g t2).toNat 8 } z' := by
  have he := exec_stpX (translate z.core) z.core t t2 31 off (BitVec.ofNat 64 A) (BitVec.ofNat 64 (A + 8)) _ _
    (by rw [rXSP_31 _ h.el h.spsel, h.sp]; exact ha) (ofNat_add_ofNat A 8) (by rw [toNat_ofNat_lt (by omega)]; exact hal)
    (by rw [toNat_ofNat_lt (by omega)]; omega) (ctx_tr h.ctx ht) (ctx_tr h.ctx ht2) (h.x t) (h.x t2)
  refine ⟨_, on_exec h hk w hw _ hc hd _ he, ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl
    (agree_write (agree_write (agree_refl _ (fun x => A ≤ x ∧ x < A + 16)) A _ 8 (by omega) (fun x h1 h2 => ⟨h1, by omega⟩))
      (A + 8) _ 8 (by omega) (fun x h1 h2 => ⟨by omega, by omega⟩)) hW, on_pc h, ?_,
    fun n => (rX_R rfl n).trans (h.x n), h.sp, h.sp0, h.sys, h.tlb, h.el, h.spsel, h.il, h.fz, h.fc, h.ex, h.da, h.V⟩⟩
  show writeLE (writeLE z.core.mem _ _ 8) _ _ 8 = _
  rw [h.mem]

/-- `str Xt, [sp, #off]`. -/
theorem on_strSp (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (t : Nat) (off : BitVec 64) (hc : coreWord w = true)
    (hd : decode w = .LDST .STORE 3 false 64 t 31 (.imm off false false) false) (A : Nat) (hA : A + 8 ≤ 2 ^ 64)
    (ha : p.sp + off = BitVec.ofNat 64 A) (hal : A % 8 = 0) (hW : ∀ x, A ≤ x ∧ x < A + 8 → W x)
    (ht : IdAt r W .WRITE (BitVec.ofNat 64 A)) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1,
      m := writeLE p.m (BitVec.ofNat 64 A) (look y.core p.g t).toNat 8 } z' :=
  on_st h hk w hw _ hc hd A _ 8 hA hW (fun s K => by
    rw [exec_strX (translate s) s t 31 off (BitVec.ofNat 64 A) _ (by rw [rXSP_31 _ K.el K.spsel, K.sp]; exact ha)
      (by rw [toNat_ofNat_lt (by omega)]; exact hal) (ctx_tr K.ctx ht) (K.x t)])

/-- `ldp Xt, Xt2, [sp, #off]`. -/
theorem on_ldpSp (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (t t2 : Nat) (h31 : t < 31) (h231 : t2 < 31) (off : BitVec 64) (hc : coreWord w = true)
    (hd : decode w = .LDST_PAIR .LOAD 3 false t t2 31 off false false) (A : Nat) (hA : A + 16 ≤ 2 ^ 64)
    (ha : p.sp + off = BitVec.ofNat 64 A) (hal : A % 8 = 0)
    (ht : IdAt r W .READ (BitVec.ofNat 64 A)) (ht2 : IdAt r W .READ (BitVec.ofNat 64 (A + 8))) (v1 v2 : BitVec 64)
    (hv1 : readLE p.m (BitVec.ofNat 64 A) 8 = v1.toNat) (hv2 : readLE p.m (BitVec.ofNat 64 (A + 8)) 8 = v2.toNat) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, g := (t2, v2) :: (t, v1) :: p.g } z' := by
  have he := exec_ldpX (translate z.core) z.core t t2 31 off (BitVec.ofNat 64 A) (BitVec.ofNat 64 (A + 8)) v1.toNat v2.toNat
    (by rw [rXSP_31 _ h.el h.spsel, h.sp]; exact ha) (ofNat_add_ofNat A 8) (by rw [toNat_ofNat_lt (by omega)]; exact hal)
    (by rw [toNat_ofNat_lt (by omega)]; omega) (ctx_tr h.ctx ht) (ctx_tr h.ctx ht2) (by rw [h.mem]; exact hv1)
    (by rw [h.mem]; exact hv2)
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat] at he
  refine ⟨_, on_exec h hk w hw _ hc hd _ he, ?_⟩
  have hx : ∀ n, ((z.core.wX t v1).wX t2 v2).rX n = look y.core ((t2, v2) :: (t, v1) :: p.g) n := by
    intro n
    show _ = if n = t2 then v2 else if n = t then v1 else look y.core p.g n
    by_cases e : n = t2
    · rw [if_pos e, e]
      exact rX_wX_same _ _ _ h231
    · rw [if_neg e, rX_wX_ne _ _ _ _ e]
      by_cases e1 : n = t
      · rw [if_pos e1, e1]
        exact rX_wX_same _ _ _ h31
      · rw [if_neg e1, rX_wX_ne _ _ _ _ e1]
        exact h.x n
  have e1 : z.core.wX t v1 = { z.core with R := fun j => if j = ⟨t, h31⟩ then v1 else z.core.R j } := dif_pos h31
  have e2 : (z.core.wX t v1).wX t2 v2 = { z.core.wX t v1 with R := fun j => if j = ⟨t2, h231⟩ then v2 else (z.core.wX t v1).R j } :=
    dif_pos h231
  rw [e2, e1] at hx ⊢
  exact ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv), pc_next rfl (on_pc h), h.mem,
    fun n => (rX_R rfl n).trans (hx n), h.sp, h.sp0, h.sys, h.tlb, h.el, h.spsel, h.il, h.fz, h.fc, h.ex, h.da, h.V⟩

/-- Writing a register only changes the register file. -/
theorem wX_rec (s : State) (d : Nat) (v : BitVec 64) (hd : d < 31) :
    s.wX d v = { s with R := fun j => if j = ⟨d, hd⟩ then v else s.R j } := dif_pos hd

/-- What a `TLBI` or a call changes: the state is again known, with the
TLB or `x30` and the `PC` new. -/
structure Same (y z : XState) : Prop where
  mem : z.core.mem = y.core.mem
  sp : z.core.SP_EL1 = y.core.SP_EL1
  sp0 : z.core.SP_EL0 = y.core.SP_EL0
  sys : z.core.sys = y.core.sys
  ps : z.core.PSTATE = y.core.PSTATE
  V : z.V = y.V

theorem same_ctx {y z : XState} (h : Same y z) (hy : Ctx r W y.core) : Ctx r W z.core :=
  ctx_step hy (by rw [h.sys]) (by rw [h.sys]) (by rw [h.sys]) (by rw [h.sys]) (by rw [h.ps])
    (by rw [h.mem]; exact agree_refl _ W) (fun _ hv => hv)

/-- `tlbi op, Xt`. -/
theorem st_tlbi (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (op : TlbiOp) (t : Nat) (hc : coreWord w = true) (hd : decode w = .TLBI op t) :
    ∃ z', xstep z = .normal z' ∧ Same z z' ∧ (∀ n, z'.core.rX n = z.core.rX n) ∧
      z'.core.PC = BitVec.ofNat 64 (B + 4 * (p.k + 1)) ∧ z'.core.tlb = (tlbi op (z.core.rX t) z.core).tlb :=
  ⟨_, on_exec h hk w hw _ hc hd _ (exec_tlbi (translate z.core) z.core op t h.el),
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun n => rX_R rfl n, pc_next rfl (on_pc h), rfl⟩

/-- `bl` to the address `C`. -/
theorem st_bl (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (off : BitVec 64) (hc : coreWord w = true) (hd : decode w = .B true off) (C : Nat)
    (ho : BitVec.ofNat 64 (B + 4 * p.k) + off = BitVec.ofNat 64 C) :
    ∃ z', xstep z = .normal z' ∧ Same z z' ∧ (∀ n, n ≠ 30 → z'.core.rX n = z.core.rX n) ∧
      z'.core.rX 30 = BitVec.ofNat 64 (B + 4 * (p.k + 1)) ∧ z'.core.PC = BitVec.ofNat 64 C ∧ z'.core.tlb = z.core.tlb := by
  obtain ⟨u, hu⟩ : ∃ u, u = z.core.wX 30 (z.core.PC + 4) := ⟨_, rfl⟩
  have he : exec false (translate z.core) (.B true off) z.core = .ok { u with PC := z.core.PC + off } := by
    rw [hu]
    exact exec_bl (translate z.core) z.core off
  have e := wX_rec z.core 30 (z.core.PC + 4) (by decide)
  rw [← hu] at e
  have h1 : u.mem = z.core.mem := by rw [e]
  have h2 : u.SP_EL1 = z.core.SP_EL1 := by rw [e]
  have h3 : u.SP_EL0 = z.core.SP_EL0 := by rw [e]
  have h4 : u.sys = z.core.sys := by rw [e]
  have h5 : u.PSTATE = z.core.PSTATE := by rw [e]
  have h6 : u.tlb = z.core.tlb := by rw [e]
  refine ⟨⟨{ u with PC := z.core.PC + off }, z.V⟩, on_exec h hk w hw _ hc hd _ he, ⟨h1, h2, h3, h4, h5, rfl⟩, fun n hn => ?_, ?_, ?_, h6⟩
  · refine (rX_R (s := u) rfl n).trans ?_
    rw [hu]
    exact rX_wX_ne _ _ _ _ hn
  · refine (rX_R (s := u) rfl 30).trans ?_
    rw [hu]
    exact (rX_wX_same _ _ _ (by decide)).trans (on_pc h)
  · show z.core.PC + off = _
    rw [h.pc]
    exact ho

/-- `ret`. -/
theorem st_ret (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (hc : coreWord w = true) (hd : decode w = .BRANCH_REG .RET 30) :
    ∃ z', xstep z = .normal z' ∧ Same z z' ∧ (∀ n, z'.core.rX n = z.core.rX n) ∧ z'.core.PC = z.core.rX 30 ∧
      z'.core.tlb = z.core.tlb :=
  ⟨_, on_exec h hk w hw _ hc hd _ (exec_ret (translate z.core) z.core), ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun n => rX_R rfl n, rfl, rfl⟩

end

end PtOs.FrameBin

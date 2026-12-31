/-!
# Running a compiled leaf function

`On r W y B ws p z` says what is known of `z`, a state reached from the
state `y` in which the function (words `ws`, at `B`) was called: `p : Pt`
gives the word about to run, the memory, the general registers written so
far (newest first; the others are as at the call), `SP_EL1`, the flags,
the exclusive monitor and whether `DAIF` is as at the call. `Rn n y P`
says that `n` steps from `y` complete normally in a state satisfying `P`.

There is one lemma per kind of effect (`on_wr`: a register, `on_fl`: the
flags, `on_nx`: nothing, `on_jp`: a branch, `on_st`: a store). Each takes
the word, its decoding and what `exec` does on *any* state with the known
registers and memory, so the values of a path never meet the state record
itself.
-/

import PtOs.InstrForms

namespace PtOs.FrameBin

open Arm64

abbrev Mm : Type := BitVec 64 → BitVec 8

/-- Register `n` after the writes `l` (newest first) to the state `y`. -/
def look (y : State) : List (Nat × BitVec 64) → Nat → BitVec 64
  | [], n => y.rX n
  | (k, v) :: l, n => if n = k then v else look y l n

structure Pt where
  /-- The word about to run. -/
  k : Nat
  m : Mm
  g : List (Nat × BitVec 64)
  sp : BitVec 64
  f : BitVec.Nzcv
  e : Option (BitVec 64 × Nat)
  /-- `DAIF` was changed and not restored yet. -/
  dm : Bool

structure On (r : State) (W : Nat → Prop) (y : XState) (B : Nat) (ws : List (BitVec 32)) (p : Pt) (z : XState) : Prop where
  code : CodeOk r W B ws
  ctx : Ctx r W z.core
  pc : z.core.PC = BitVec.ofNat 64 (B + 4 * p.k)
  mem : z.core.mem = p.m
  x : ∀ n, z.core.rX n = look y.core p.g n
  sp : z.core.SP_EL1 = p.sp
  sp0 : z.core.SP_EL0 = y.core.SP_EL0
  sys : z.core.sys = y.core.sys
  tlb : z.core.tlb = y.core.tlb
  el : z.core.PSTATE.EL = .EL1
  spsel : z.core.PSTATE.SPSel = true
  il : z.core.PSTATE.IL = false
  fz : z.core.PSTATE.Z = p.f.z
  fc : z.core.PSTATE.C = p.f.c
  ex : z.core.excl = p.e
  da : p.dm = false → z.core.PSTATE.D = y.core.PSTATE.D ∧ z.core.PSTATE.A = y.core.PSTATE.A ∧
    z.core.PSTATE.I = y.core.PSTATE.I ∧ z.core.PSTATE.F = y.core.PSTATE.F
  V : z.V = y.V

/-- Reading a register only looks at the register file. -/
theorem rX_R {s s' : State} (h : s'.R = s.R) (n : Nat) : s'.rX n = s.rX n := by
  unfold State.rX
  rw [h]

/-- `next` only looks at the `PC`. -/
theorem pc_next {s s' : State} (h : s'.PC = s.PC) {v : BitVec 64} (e : s.PC + 4 = v) : s'.next.PC = v := by
  show s'.PC + 4 = v
  rw [h]
  exact e

/-! ## Sequences of steps -/

def Rn (n : Nat) (y : XState) (P : XState → Prop) : Prop := ∃ z, xrun n y = .normal z ∧ P z

theorem rn_zero {y : XState} {P : XState → Prop} (h : P y) : Rn 0 y P := ⟨y, xrun_zero y, h⟩

theorem rn_step {n : Nat} {y : XState} {P Q : XState → Prop} (h : Rn n y P)
    (hs : ∀ z, P z → ∃ z', xstep z = .normal z' ∧ Q z') : Rn (n + 1) y Q := by
  obtain ⟨z, hz, hp⟩ := h
  obtain ⟨z', h1, hq⟩ := hs z hp
  refine ⟨z', ?_, hq⟩
  rw [xrun_add, hz]
  exact (xrun_succ_of_step 0 h1).trans (xrun_zero _)

section
variable {r : State} {W : Nat → Prop} {y : XState} {B : Nat} {ws : List (BitVec 32)} {p : Pt} {z : XState}

/-! ## One step -/

/-- The word at `p.k` runs as `exec` of its decoding. -/
theorem on_exec (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (i : Instr) (hc : coreWord w = true) (hd : decode w = i) (s' : State)
    (he : exec false (translate z.core) i z.core = .ok s') : xstep z = .normal ⟨s', z.V⟩ :=
  xstep_exec z w i s' (code_fetch h.code h.ctx p.k hk w hw h.pc) h.il hc hd he

theorem on_pc (h : On r W y B ws p z) : z.core.PC + 4 = BitVec.ofNat 64 (B + 4 * (p.k + 1)) :=
  pc_add4 _ B p.k (p.k + 1) rfl h.pc

/-- What `exec` may use of the state: `PC`, registers, memory, flags. -/
structure Known (r : State) (W : Nat → Prop) (y : XState) (B : Nat) (p : Pt) (s : State) : Prop where
  ctx : Ctx r W s
  pc : s.PC = BitVec.ofNat 64 (B + 4 * p.k)
  mem : s.mem = p.m
  x : ∀ n, s.rX n = look y.core p.g n
  sp : s.SP_EL1 = p.sp
  el : s.PSTATE.EL = .EL1
  spsel : s.PSTATE.SPSel = true
  fz : s.PSTATE.Z = p.f.z
  fc : s.PSTATE.C = p.f.c
  ex : s.excl = p.e

theorem on_known (h : On r W y B ws p z) : Known r W y B p z.core :=
  ⟨h.ctx, h.pc, h.mem, h.x, h.sp, h.el, h.spsel, h.fz, h.fc, h.ex⟩

/-- An instruction whose only effect is `Xd = v`. -/
theorem on_wr (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (i : Instr) (hc : coreWord w = true) (hd : decode w = i) (d : Nat) (hd31 : d < 31) (v : BitVec 64)
    (he : ∀ s : State, Known r W y B p s → exec false (translate s) i s = .ok (s.wX d v).next) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, g := (d, v) :: p.g } z' := by
  refine ⟨_, on_exec h hk w hw i hc hd _ (he z.core (on_known h)), ?_⟩
  have hx : ∀ n, (z.core.wX d v).rX n = look y.core ((d, v) :: p.g) n := by
    intro n
    show _ = if n = d then v else look y.core p.g n
    by_cases e : n = d
    · rw [if_pos e, e]
      exact rX_wX_same _ _ _ hd31
    · rw [if_neg e, rX_wX_ne _ _ _ _ e]
      exact h.x n
  have e : z.core.wX d v = { z.core with R := fun j => if j = ⟨d, hd31⟩ then v else z.core.R j } := dif_pos hd31
  rw [e] at hx ⊢
  exact ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv), pc_next rfl (on_pc h), h.mem, fun n => (rX_R rfl n).trans (hx n), h.sp, h.sp0,
    h.sys, h.tlb, h.el, h.spsel, h.il, h.fz, h.fc, h.ex, h.da, h.V⟩

/-- An instruction whose only effect is on the flags. -/
theorem on_fl (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (i : Instr) (hc : coreWord w = true) (hd : decode w = i) (f : BitVec.Nzcv)
    (he : ∀ s : State, Known r W y B p s → exec false (translate s) i s = .ok (s.setNZCV f).next) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, f := f } z' :=
  ⟨_, on_exec h hk w hw i hc hd _ (he z.core (on_known h)),
    ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv), pc_next rfl (on_pc h), h.mem, fun n => (rX_R rfl n).trans (h.x n), h.sp, h.sp0,
      h.sys, h.tlb, h.el, h.spsel, h.il, rfl, rfl, h.ex, h.da, h.V⟩⟩

/-- An instruction with no effect (`nop`, a branch not taken). -/
theorem on_nx (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (i : Instr) (hc : coreWord w = true) (hd : decode w = i)
    (he : ∀ s : State, Known r W y B p s → exec false (translate s) i s = .ok s.next) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1 } z' :=
  ⟨_, on_exec h hk w hw i hc hd _ (he z.core (on_known h)),
    ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv), on_pc h, h.mem, fun n => (rX_R rfl n).trans (h.x n), h.sp, h.sp0,
      h.sys, h.tlb, h.el, h.spsel, h.il, h.fz, h.fc, h.ex, h.da, h.V⟩⟩

/-- A taken branch to word `k'`. -/
theorem on_jp (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (i : Instr) (hc : coreWord w = true) (hd : decode w = i) (off : BitVec 64) (k' : Nat)
    (ho : BitVec.ofNat 64 (B + 4 * p.k) + off = BitVec.ofNat 64 (B + 4 * k'))
    (he : ∀ s : State, Known r W y B p s → exec false (translate s) i s = .ok { s with PC := s.PC + off }) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := k' } z' :=
  ⟨_, on_exec h hk w hw i hc hd _ (he z.core (on_known h)),
    ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv), pc_jump _ off B p.k B k' h.pc ho,
      h.mem, fun n => (rX_R rfl n).trans (h.x n), h.sp, h.sp0, h.sys, h.tlb, h.el, h.spsel, h.il, h.fz, h.fc, h.ex, h.da, h.V⟩⟩

theorem agree_wr (m : Mm) (A v n : Nat) (hA : A + n ≤ 2 ^ 64) :
    Agree (writeLE m (BitVec.ofNat 64 A) v n) m (fun x => A ≤ x ∧ x < A + n) :=
  agree_write (agree_refl _ _) A v n hA (fun _ h1 h2 => ⟨h1, h2⟩)

/-- An instruction whose only effect is a store of `n` bytes at `A`. -/
theorem on_st (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (i : Instr) (hc : coreWord w = true) (hd : decode w = i) (A v n : Nat) (hA : A + n ≤ 2 ^ 64)
    (hW : ∀ x, A ≤ x ∧ x < A + n → W x)
    (he : ∀ s : State, Known r W y B p s →
      exec false (translate s) i s = .ok { s with mem := writeLE s.mem (BitVec.ofNat 64 A) v n, PC := s.PC + 4 }) :
    ∃ z', xstep z = .normal z' ∧
      On r W y B ws { p with k := p.k + 1, m := writeLE p.m (BitVec.ofNat 64 A) v n } z' :=
  ⟨_, on_exec h hk w hw i hc hd _ (he z.core (on_known h)),
    ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl (agree_wr _ A v n hA) hW, on_pc h,
      congrArg (fun m => writeLE m (BitVec.ofNat 64 A) v n) h.mem, fun n => (rX_R rfl n).trans (h.x n), h.sp, h.sp0, h.sys, h.tlb, h.el, h.spsel, h.il,
      h.fz, h.fc, h.ex, h.da, h.V⟩⟩

/-! ## The instructions with their own effects -/

/-- `str Xt, [sp, #off]!`. -/
theorem on_push (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (t : Nat) (off : BitVec 64) (hc : coreWord w = true)
    (hd : decode w = .LDST .STORE 3 false 64 t 31 (.imm off true false) false) (A : Nat) (hA : A + 8 ≤ 2 ^ 64)
    (ha : p.sp + off = BitVec.ofNat 64 A) (hal : A % 8 = 0) (hW : ∀ x, A ≤ x ∧ x < A + 8 → W x)
    (ht : IdAt r W .WRITE (BitVec.ofNat 64 A)) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, sp := BitVec.ofNat 64 A,
      m := writeLE p.m (BitVec.ofNat 64 A) (look y.core p.g t).toNat 8 } z' :=
  ⟨_, on_exec h hk w hw _ hc hd _ (exec_strPre (translate z.core) z.core t off (BitVec.ofNat 64 A) h.el h.spsel
      (by rw [h.sp]; exact ha) (by rw [toNat_ofNat_lt (by omega)]; exact hal) (ctx_tr h.ctx ht)),
    ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl (agree_wr _ A _ 8 hA) hW, on_pc h,
      (by
        show writeLE z.core.mem (BitVec.ofNat 64 A) (z.core.rX t).toNat 8 = _
        rw [h.mem, h.x]),
      fun n => (rX_R rfl n).trans (h.x n), rfl, h.sp0, h.sys, h.tlb, h.el, h.spsel, h.il, h.fz, h.fc, h.ex, h.da, h.V⟩⟩

/-- `ldr Xt, [sp], #off`. -/
theorem on_pop (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (t : Nat) (ht31 : t < 31) (off : BitVec 64) (hc : coreWord w = true)
    (hd : decode w = .LDST .LOAD 3 false 64 t 31 (.imm off true true) false) (A : Nat) (hA : A < 2 ^ 64)
    (ha : p.sp = BitVec.ofNat 64 A) (hal : A % 8 = 0) (ht : IdAt r W .READ (BitVec.ofNat 64 A)) (v : BitVec 64)
    (hv : readLE p.m (BitVec.ofNat 64 A) 8 = v.toNat) :
    ∃ z', xstep z = .normal z' ∧
      On r W y B ws { p with k := p.k + 1, sp := BitVec.ofNat 64 A + off, g := (t, v) :: p.g } z' := by
  have hs : z.core.SP_EL1 = BitVec.ofNat 64 A := h.sp.trans ha
  have he := exec_ldrPost (translate z.core) z.core t off v.toNat ht31 h.el h.spsel
    (by rw [hs, toNat_ofNat_lt hA]; exact hal) (by rw [hs]; exact ctx_tr h.ctx ht) (by rw [hs, h.mem]; exact hv)
  rw [BitVec.ofNat_toNat] at he
  refine ⟨_, on_exec h hk w hw _ hc hd _ he, ?_⟩
  have hx : ∀ n, (z.core.wX t v).rX n = look y.core ((t, v) :: p.g) n := by
    intro n
    show (z.core.wX t v).rX n = if n = t then v else look y.core p.g n
    by_cases e : n = t
    · rw [if_pos e, e]
      exact rX_wX_same _ _ _ ht31
    · rw [if_neg e, rX_wX_ne _ _ _ _ e]
      exact h.x n
  have e : z.core.wX t v = { z.core with R := fun j => if j = ⟨t, ht31⟩ then v else z.core.R j } := dif_pos ht31
  rw [e] at hx ⊢
  exact ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv), on_pc h, h.mem, fun n => (rX_R rfl n).trans (hx n),
    congrArg (fun a => a + off) hs, h.sp0, h.sys, h.tlb, h.el, h.spsel, h.il, h.fz, h.fc, h.ex, h.da, h.V⟩

/-- The value `mrs Xt, DAIF` reads. -/
def daifV (s : State) : BitVec 64 := BitVec.ofNat 64 (s.daifBits * 2 ^ 6)

/-- `mrs Xt, DAIF` while `DAIF` is as at the call. -/
theorem on_mrsDaif (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (t : Nat) (ht31 : t < 31) (hc : coreWord w = true) (hd : decode w = .MRS t (sreg 3 3 4 2 1)) (hdm : p.dm = false) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, g := (t, daifV y.core) :: p.g } z' := by
  have ev : daifV z.core = daifV y.core := by
    obtain ⟨h1, h2, h3, h4⟩ := h.da hdm
    unfold daifV State.daifBits
    rw [h1, h2, h3, h4]
  have he : exec false (translate z.core) (.MRS t (sreg 3 3 4 2 1)) z.core = .ok (z.core.wX t (daifV y.core)).next := by
    rw [← ev]
    exact exec_mrs (translate z.core) z.core t (sreg 3 3 4 2 1) _ h.el rfl
  refine ⟨_, on_exec h hk w hw _ hc hd _ he, ?_⟩
  have hx : ∀ n, (z.core.wX t (daifV y.core)).rX n = look y.core ((t, daifV y.core) :: p.g) n := by
    intro n
    show _ = if n = t then daifV y.core else look y.core p.g n
    by_cases e : n = t
    · rw [if_pos e, e]
      exact rX_wX_same _ _ _ ht31
    · rw [if_neg e, rX_wX_ne _ _ _ _ e]
      exact h.x n
  have e : z.core.wX t (daifV y.core) = { z.core with R := fun j => if j = ⟨t, ht31⟩ then daifV y.core else z.core.R j } :=
    dif_pos ht31
  rw [e] at hx ⊢
  exact ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv), pc_next rfl (on_pc h), h.mem, fun n => (rX_R rfl n).trans (hx n), h.sp, h.sp0,
    h.sys, h.tlb, h.el, h.spsel, h.il, h.fz, h.fc, h.ex, h.da, h.V⟩

/-- `msr DAIFSet, #imm`. -/
theorem on_daifSet (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (imm : Nat) (hc : coreWord w = true) (hd : decode w = .MSR_IMM .DAIFSet imm) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, dm := true } z' :=
  ⟨_, on_exec h hk w hw _ hc hd _ (exec_daifSet (translate z.core) z.core imm h.el),
    ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv), pc_next rfl (on_pc h), h.mem, fun n => (rX_R rfl n).trans (h.x n), h.sp, h.sp0,
      h.sys, h.tlb, h.el, h.spsel, h.il, h.fz, h.fc, h.ex, fun e => (by cases e), h.V⟩⟩

/-- `msr DAIF, Xt` with the value read at the call. -/
theorem on_msrDaif (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (t : Nat) (hc : coreWord w = true) (hd : decode w = .MSR_REG (sreg 3 3 4 2 1) t)
    (hv : look y.core p.g t = daifV y.core) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, dm := false } z' := by
  have he : exec false (translate z.core) (.MSR_REG (sreg 3 3 4 2 1) t) z.core =
      .ok (z.core.setDAIF (fld (daifV y.core) 6 4)).next := by
    rw [exec_msr (translate z.core) z.core _ t (sreg 3 3 4 2 1) h.el rfl, h.x, hv]
  exact ⟨_, on_exec h hk w hw _ hc hd _ he,
    ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv), pc_next rfl (on_pc h), h.mem, fun n => (rX_R rfl n).trans (h.x n), h.sp, h.sp0,
      h.sys, h.tlb, h.el, h.spsel, h.il, h.fz, h.fc, h.ex,
      fun _ => daif_back y.core.PSTATE.D y.core.PSTATE.A y.core.PSTATE.I y.core.PSTATE.F, h.V⟩⟩

/-- `ldaxrb Wt, [Xn]`: the byte, and the monitor armed on it. -/
theorem on_ldxrb (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (t n : Nat) (ht31 : t < 31) (hn : n < 31) (hc : coreWord w = true) (hd : decode w = .LDXR 0 t n) (a : BitVec 64)
    (ha : look y.core p.g n = a) (ht : IdAt r W .READ a) (b : Nat) (hb : readLE p.m a 1 = b) :
    ∃ z', xstep z = .normal z' ∧
      On r W y B ws { p with k := p.k + 1, g := (t, BitVec.ofNat 64 b) :: p.g, e := .some (a, 1) } z' := by
  have he := exec_ldxrb (translate z.core) z.core t n a hn ((h.x n).trans ha) (ctx_tr h.ctx ht)
  rw [h.mem, hb] at he
  refine ⟨_, on_exec h hk w hw _ hc hd _ he, ?_⟩
  have hx : ∀ j, (z.core.wX t (BitVec.ofNat 64 b)).rX j = look y.core ((t, BitVec.ofNat 64 b) :: p.g) j := by
    intro j
    show (z.core.wX t (BitVec.ofNat 64 b)).rX j = if j = t then BitVec.ofNat 64 b else look y.core p.g j
    by_cases e : j = t
    · rw [if_pos e, e]
      exact rX_wX_same _ _ _ ht31
    · rw [if_neg e, rX_wX_ne _ _ _ _ e]
      exact h.x j
  have e : z.core.wX t (BitVec.ofNat 64 b) =
      { z.core with R := fun j => if j = ⟨t, ht31⟩ then BitVec.ofNat 64 b else z.core.R j } := dif_pos ht31
  rw [e] at hx ⊢
  exact ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv), pc_next rfl (on_pc h), h.mem, fun n => (rX_R rfl n).trans (hx n), h.sp, h.sp0,
    h.sys, h.tlb, h.el, h.spsel, h.il, h.fz, h.fc, rfl, h.da, h.V⟩

/-- `stxrb Ws, Wt, [Xn]` with the monitor armed: the store succeeds. -/
theorem on_stxrb (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (st t n : Nat) (hs31 : st < 31) (hn : n < 31) (hc : coreWord w = true) (hd : decode w = .STXR 0 st t n) (A : Nat)
    (hA : A + 1 ≤ 2 ^ 64) (ha : look y.core p.g n = BitVec.ofNat 64 A) (hex : p.e = .some (BitVec.ofNat 64 A, 1))
    (hW : ∀ x, A ≤ x ∧ x < A + 1 → W x) (ht : IdAt r W .WRITE (BitVec.ofNat 64 A)) (b : Nat)
    (hb : (look y.core p.g t).toNat % 2 ^ 8 = b) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, m := writeLE p.m (BitVec.ofNat 64 A) b 1,
      g := (st, BitVec.ofNat 64 0) :: p.g, e := .none } z' := by
  have he := exec_stxrb (translate z.core) z.core st t n (BitVec.ofNat 64 A) hn ((h.x n).trans ha) (h.ex.trans hex)
    (ctx_tr h.ctx ht)
  have eb : storeVal z.core t 1 = b := by
    show (z.core.rX t).toNat % 2 ^ 8 = b
    rw [h.x]
    exact hb
  rw [eb, h.mem] at he
  refine ⟨_, on_exec h hk w hw _ hc hd _ he, ?_⟩
  have hx : ∀ j, (({ z.core with mem := writeLE p.m (BitVec.ofNat 64 A) b 1 } : State).wX st (BitVec.ofNat 64 0)).rX j =
      look y.core ((st, BitVec.ofNat 64 0) :: p.g) j := by
    intro j
    show _ = if j = st then BitVec.ofNat 64 0 else look y.core p.g j
    by_cases e : j = st
    · rw [if_pos e, e]
      exact rX_wX_same _ _ _ hs31
    · rw [if_neg e, rX_wX_ne _ _ _ _ e]
      exact h.x j
  have e : ({ z.core with mem := writeLE p.m (BitVec.ofNat 64 A) b 1 } : State).wX st (BitVec.ofNat 64 0) =
      { z.core with mem := writeLE p.m (BitVec.ofNat 64 A) b 1,
        R := fun j => if j = ⟨st, hs31⟩ then BitVec.ofNat 64 0 else z.core.R j } := dif_pos hs31
  rw [e] at hx ⊢
  have hag : Agree (writeLE p.m (BitVec.ofNat 64 A) b 1) z.core.mem (fun x => A ≤ x ∧ x < A + 1) := by
    rw [h.mem]
    exact agree_wr p.m A b 1 hA
  exact ⟨h.code, ctx_step h.ctx rfl rfl rfl rfl rfl hag hW, pc_next rfl (on_pc h), rfl, fun n => (rX_R rfl n).trans (hx n), h.sp, h.sp0,
    h.sys, h.tlb, h.el, h.spsel, h.il, h.fz, h.fc, rfl, h.da, h.V⟩

/-- `STLRB Wt, [Xn]` through the identity (alignment is trivial for a byte). -/
theorem exec_stlrb (tr : Translator) (s : State) (t n : Nat) (a : BitVec 64) (hn : n < 31) (ha : s.rX n = a)
    (ht : ∃ d, tr .WRITE a = .ok a d) :
    exec false tr (.LDST .STORE 0 false 32 t n (.imm (BitVec.ofNat 64 0) false false) true) s =
      .ok { s with mem := writeLE s.mem a (storeVal s t 1) 1, PC := s.PC + 4 } := by
  obtain ⟨d, hd⟩ := ht
  have e : s.rXSP n + BitVec.ofNat 64 0 = a := by
    rw [rXSP_lt s n hn, ha]
    exact BitVec.add_zero a
  show ((memWrite tr s (s.rXSP n + BitVec.ofNat 64 0) 1 (storeVal s t 1) true).bind fun s1 => Res.ok (State.next s1)) = _
  rw [e]
  unfold memWrite
  rw [alignFault_byte s a .WRITE, Nat.mod_one, hd]
  rfl

end

end PtOs.FrameBin

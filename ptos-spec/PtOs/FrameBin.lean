/-!
# `try_free_frame` on its bytes

The compiled `mem::frame::try_free_frame` (71 words, extracted from the
pinned ELF, `PtOs/Generated/TryFreeFrame.lean`) does what its translation
(`PtOs.Frame.try_free_frame`, `PtOs/Generated/Frame.lean`) says.

`try_free_frame_bin`: called with `x0 = pa`, the lock free, `POOL` in
memory as the state `st` of the translation has it (`PoolAt`) and memory
outside `X` as `st.mem` (`RamAt`; `X` contains `POOL` and the stack slot,
and more if the caller has bytes the translation does not), under the allocator's invariant
(`PoolInv`, which `init` establishes and every call keeps), the words run
to a return to `x30` in at most 47 steps, with `w0` the encoding of the
translation's result, `POOL` and the rest of memory as in its final state,
the lock free again, and `DAIF`, `SP` and every callee-saved register as at
the call. `PtOs/FrameBinCheck.lean` has a state that meets the hypotheses.

Hypotheses about the machine (`FreePre`): the code, `POOL`, the 16 bytes
below `SP` and, if it was handed out, the frame `pa` are mapped to
themselves; `POOL`, the stack slot, the code and the frame's first word are
disjoint. The lock is free at the
call: on one core with interrupts masked while it is held, no one can hold
it. The path that waits for the lock is not covered.
The 16 bytes below `SP` hold the saved `x29` and `x30`, so `RamAt` says
nothing of them.
-/

import PtOs.FrameBinMem
import PtOs.El1Spec
import PtOs.Generated.TryFreeFrame

namespace PtOs.FrameBin

open Arm64

/-- The address of `try_free_frame` (`arm64/tests/extract.rs` checks it). -/
def tryFree : Nat := 0x4008be70

theorem tryFree_addr : tryFreeFrameAddr.toNat = tryFree := by decide

/-- The address of `POOL` in the ELF (`arm64/tests/extract.rs` checks the symbol). -/
def poolAddr : Nat := 0x4011c000

/-- The board and profile of the ELF: `virt`, a release build (overflow wraps). -/
abbrev bc : Frame.Ctx := Frame.Ctx.virt .wrap

/-- How rustc encodes `Result<(), FreeError>` in `w0`. -/
def code : Rust.Result Unit Frame.FreeError → Nat
  | .err .BadFrame => 0
  | .err .DoubleFree => 1
  | .ok _ => 2

structure FreePre (r : State) (W X : Nat → Prop) (y : XState) (S : Nat) (st : Frame.St) (pa : UInt64) : Prop where
  at0 : AtPre r W y tryFree tryFreeFrameCode 0
  sp : y.core.SP_EL1 = BitVec.ofNat 64 S
  s_ge : 16 ≤ S
  s_al : S % 16 = 0
  s_lt : S ≤ 2 ^ 64
  dj : S ≤ poolAddr ∨ poolAddr + 0x4030 ≤ S - 16
  own_w : ∀ x, Own poolAddr S x → W x
  own_rd : ∀ x, Own poolAddr S x → IdAt r W .READ (BitVec.ofNat 64 x)
  own_wr : ∀ x, Own poolAddr S x → IdAt r W .WRITE (BitVec.ofNat 64 x)
  x0 : y.core.rX 0 = pa.toBitVec
  pool : PoolAt y.core.mem poolAddr st.POOL
  own_x : ∀ x, Own poolAddr S x → X x
  ram : RamAt X y.core.mem st.mem
  inv : Frame.PoolInv bc st.POOL
  fr : Frame.HandedOut st.POOL pa.toNat → ∀ x, pa.toNat ≤ x ∧ x < pa.toNat + 8 → W x ∧ ¬Own poolAddr S x
  fr_wr : Frame.HandedOut st.POOL pa.toNat → IdAt r W .WRITE (BitVec.ofNat 64 pa.toNat)

/-- The state `z` at the return of a call made in `y`: `w0 = c`, and
only `x0`, `x8`–`x13`, the flags, the monitor and memory written. -/
structure FreeOut (y z : XState) (c : Nat) : Prop where
  pc : z.core.PC = y.core.rX 30
  x0 : z.core.rX 0 = BitVec.ofNat 64 c
  x : ∀ i, i ≠ 0 → (i < 8 ∨ 13 < i) → z.core.rX i = y.core.rX i
  sp : z.core.SP_EL1 = y.core.SP_EL1
  sp0 : z.core.SP_EL0 = y.core.SP_EL0
  sys : z.core.sys = y.core.sys
  tlb : z.core.tlb = y.core.tlb
  el : z.core.PSTATE.EL = y.core.PSTATE.EL
  spsel : z.core.PSTATE.SPSel = y.core.PSTATE.SPSel
  il : z.core.PSTATE.IL = y.core.PSTATE.IL
  daif : z.core.PSTATE.D = y.core.PSTATE.D ∧ z.core.PSTATE.A = y.core.PSTATE.A ∧ z.core.PSTATE.I = y.core.PSTATE.I ∧
    z.core.PSTATE.F = y.core.PSTATE.F
  V : z.V = y.V

/-! ## Two more instruction forms -/

theorem exec_ldrImm (tr : Translator) (s : State) (t n : Nat) (off a : BitVec 64) (ha : s.rXSP n + off = a)
    (hal : a.toNat % 8 = 0) (ht : ∃ d, tr .READ a = .ok a d) :
    exec false tr (.LDST .LOAD 3 false 64 t n (.imm off false false) false) s =
      .ok (s.wX t (BitVec.ofNat 64 (readLE s.mem a 8))).next := by
  show ((memRead tr s (s.rXSP n + off) 8 false).bind fun v =>
    Res.ok (State.next (if (n == t && n != 31) = true then s.wX t (loadExt 8 false 64 v) else s.wX t (loadExt 8 false 64 v)))) = _
  rw [ha, memRead_id tr s a _ hal ht]
  show Res.ok (State.next (if (n == t && n != 31) = true then s.wX t (loadExt 8 false 64 (readLE s.mem a 8))
    else s.wX t (loadExt 8 false 64 (readLE s.mem a 8)))) = _
  rw [loadExt_8']
  cases (n == t && n != 31) <;> rfl

theorem exec_strImm (tr : Translator) (s : State) (t n : Nat) (off a : BitVec 64) (ha : s.rXSP n + off = a)
    (hal : a.toNat % 8 = 0) (ht : ∃ d, tr .WRITE a = .ok a d) :
    exec false tr (.LDST .STORE 3 false 64 t n (.imm off false false) false) s =
      .ok { s with mem := writeLE s.mem a (s.rX t).toNat 8, PC := s.PC + 4 } := by
  show ((memWrite tr s (s.rXSP n + off) 8 (storeVal s t 8) false).bind fun s1 => Res.ok (State.next s1)) = _
  rw [ha, memWrite_id tr s a _ _ hal ht, storeVal_8]
  rfl

theorem exec_cbnzW_zero (tr : Translator) (s : State) (t : Nat) (off : BitVec 64)
    (hz : (trunc false (s.rX t)).toNat = 0) : exec false tr (.CBZ false true t off) s = .ok s.next := by
  show Res.ok (if ((trunc false (s.rX t)).toNat == 0) != true then { s with PC := s.PC + off } else s.next) = _
  rw [hz]
  rfl

theorem exec_cbnzX_zero (tr : Translator) (s : State) (t : Nat) (off : BitVec 64)
    (hz : (s.rX t).toNat = 0) : exec false tr (.CBZ true true t off) s = .ok s.next := by
  show Res.ok (if ((s.rX t).toNat == 0) != true then { s with PC := s.PC + off } else s.next) = _
  rw [hz]
  rfl

section
variable {r : State} {W : Nat → Prop} {y : XState} {B : Nat} {ws : List (BitVec 32)} {p : Pt} {z : XState}

/-- `ldr Xt, [Xn, #off]` loading `v` from `A`. -/
theorem on_ldr (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (t n : Nat) (ht31 : t < 31) (hn : n < 31) (off : BitVec 64) (hc : coreWord w = true)
    (hd : decode w = .LDST .LOAD 3 false 64 t n (.imm off false false) false) (A : Nat) (hA : A < 2 ^ 64)
    (ha : look y.core p.g n + off = BitVec.ofNat 64 A) (hal : A % 8 = 0) (ht : IdAt r W .READ (BitVec.ofNat 64 A))
    (v : UInt64) (hv : readLE p.m (BitVec.ofNat 64 A) 8 = v.toNat) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, g := (t, v.toBitVec) :: p.g } z' :=
  on_wr h hk w hw _ hc hd t ht31 v.toBitVec (fun s K => by
    rw [exec_ldrImm (translate s) s t n off (BitVec.ofNat 64 A) (by rw [rXSP_lt s n hn, K.x]; exact ha)
      (by rw [toNat_ofNat_lt hA]; exact hal) (ctx_tr K.ctx ht), K.mem, hv]
    exact congrArg (fun b => Res.ok (s.wX t b).next) (BitVec.ofNat_toNat v.toBitVec))

/-- `str Xt, [Xn, #off]` storing `v` at `A`. -/
theorem on_str (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (t n : Nat) (hn : n < 31) (off : BitVec 64) (hc : coreWord w = true)
    (hd : decode w = .LDST .STORE 3 false 64 t n (.imm off false false) false) (A : Nat) (hA : A + 8 ≤ 2 ^ 64)
    (ha : look y.core p.g n + off = BitVec.ofNat 64 A) (hal : A % 8 = 0) (hW : ∀ x, A ≤ x ∧ x < A + 8 → W x)
    (ht : IdAt r W .WRITE (BitVec.ofNat 64 A)) (v : UInt64) (hv : look y.core p.g t = v.toBitVec) :
    ∃ z', xstep z = .normal z' ∧
      On r W y B ws { p with k := p.k + 1, m := writeLE p.m (BitVec.ofNat 64 A) v.toNat 8 } z' :=
  on_st h hk w hw _ hc hd A v.toNat 8 hA hW (fun s K => by
    rw [exec_strImm (translate s) s t n off (BitVec.ofNat 64 A) (by rw [rXSP_lt s n hn, K.x]; exact ha)
      (by rw [toNat_ofNat_lt (by omega)]; exact hal) (ctx_tr K.ctx ht), (K.x t).trans hv]
    rfl)

/-- `cmp Xn, Xm`. -/
theorem on_cmp (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (n m : Nat) (hc : coreWord w = true) (hd : decode w = .ADD_SUB_SHIFT true true true 31 n m .LSL 0) (u v : BitVec 64)
    (hu : look y.core p.g n = u) (hv : look y.core p.g m = v) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, f := (BitVec.adc u (~~~v) true).2 } z' :=
  on_fl h hk w hw _ hc hd _ (fun s K => by rw [exec_cmpReg, (K.x n).trans hu, (K.x m).trans hv])

/-- `b.cond` not taken. -/
theorem on_bn (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (c : Nat) (off : BitVec 64) (hc : coreWord w = true) (hd : decode w = .B_COND c off)
    (hq : ∀ s : State, s.PSTATE.Z = p.f.z → s.PSTATE.C = p.f.c → condHolds c s = false) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1 } z' :=
  on_nx h hk w hw _ hc hd (fun s K => exec_bcond_not (translate s) s c off (hq s K.fz K.fc))

/-- `b.cond` taken. -/
theorem on_bt (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (c : Nat) (off : BitVec 64) (hc : coreWord w = true) (hd : decode w = .B_COND c off) (k' : Nat)
    (ho : BitVec.ofNat 64 (B + 4 * p.k) + off = BitVec.ofNat 64 (B + 4 * k'))
    (hq : ∀ s : State, s.PSTATE.Z = p.f.z → s.PSTATE.C = p.f.c → condHolds c s = true) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := k' } z' :=
  on_jp h hk w hw _ hc hd off k' ho (fun s K => exec_bcond_taken (translate s) s c off (hq s K.fz K.fc))

/-- `mov Wd, #imm`. -/
theorem on_movz (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (d : Nat) (hd31 : d < 31) (imm : BitVec 16) (hc : coreWord w = true) (hd : decode w = .MOVE_WIDE false .Z d imm 0) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, g := (d, BitVec.ofNat 64 imm.toNat) :: p.g } z' :=
  on_wr h hk w hw _ hc hd d hd31 _ (fun s _ => exec_movzW (translate s) s d imm)

/-- `mov Wd, wzr`. -/
theorem on_mov0 (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (d : Nat) (hd31 : d < 31) (hc : coreWord w = true)
    (hd : decode w = .LOGICAL_SHIFT false .ORR false false d 31 31 .LSL 0) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, g := (d, BitVec.ofNat 64 0) :: p.g } z' :=
  on_wr h hk w hw _ hc hd d hd31 (BitVec.ofNat 64 0) (fun _ _ => rfl)

/-- `mov Wd, Wm` of a small value. -/
theorem on_movW (h : On r W y B ws p z) (hk : p.k < ws.length) (w : BitVec 32) (hw : wordAt ws p.k = w)
    (d m : Nat) (hd31 : d < 31) (hc : coreWord w = true)
    (hd : decode w = .LOGICAL_SHIFT false .ORR false false d 31 m .LSL 0) (c : Nat) (hm : look y.core p.g m = BitVec.ofNat 64 c)
    (hcc : trunc false ((0 : BitVec 64) ||| BitVec.ofNat 64 (shiftW 32 (trunc false (BitVec.ofNat 64 c)).toNat .LSL 0)) =
      BitVec.ofNat 64 c) :
    ∃ z', xstep z = .normal z' ∧ On r W y B ws { p with k := p.k + 1, g := (d, BitVec.ofNat 64 c) :: p.g } z' :=
  on_wr h hk w hw _ hc hd d hd31 _ (fun s K => by
    show Res.ok (s.wX d (trunc false ((0 : BitVec 64) ||| BitVec.ofNat 64 (shiftW 32 (trunc false (s.rX m)).toNat .LSL 0)))).next = _
    rw [(K.x m).trans hm, hcc])

end

/-! ## Registers not written -/

/-- Every register written is `x0`, `x8`–`x13`. -/
def small : List (Nat × BitVec 64) → Bool
  | [] => true
  | (k, _) :: l => (k == 0 || (decide (8 ≤ k) && decide (k ≤ 13))) && small l

theorem and_false_ne (b : Bool) (h : (b && false) = true) : False := by cases b <;> cases h

theorem look_small (y : State) : ∀ g, small g = true → ∀ i, i ≠ 0 → (i < 8 ∨ 13 < i) → look y g i = y.rX i := by
  intro g
  induction g with
  | nil => intro _ i _ _; rfl
  | cons a l ih =>
    intro h i h0 hi
    obtain ⟨k, v⟩ := a
    have h' : ((k == 0 || (decide (8 ≤ k) && decide (k ≤ 13))) && small l) = true := h
    have hl : small l = true := by
      cases e : small l with
      | true => rfl
      | false =>
        rw [e] at h'
        exact (and_false_ne _ h').elim
    have hk : i ≠ k := by
      intro e
      have h2 : (k == 0 || (decide (8 ≤ k) && decide (k ≤ 13))) = false := by
        rw [beq_zero, decide_eq_false (show ¬k = 0 by omega)]
        by_cases h8 : 8 ≤ k
        · rw [decide_eq_true h8, decide_eq_false (show ¬k ≤ 13 by omega)]
          rfl
        · rw [decide_eq_false h8]
          rfl
      rw [h2] at h'
      cases h'
    show (if i = k then v else look y l i) = _
    rw [if_neg hk]
    exact ih hl i h0 hi

/-! ## The paths -/

theorem storeVal_zr31 (s : State) (n : Nat) : storeVal s 31 n = 0 := Nat.zero_mod _

theorem xrun_comp1 {n : Nat} {x y z : XState} (h1 : xrun n x = .normal y) (h2 : xstep y = .normal z) :
    xrun (n + 1) x = .normal z := by
  rw [xrun_add, h1]
  exact (xrun_succ_of_step 0 h2).trans (xrun_zero _)

section
variable {r : State} {W X : Nat → Prop} {y : XState} {S : Nat} {st : Frame.St} {pa : UInt64}

/-- What is known at word `k` of `try_free_frame`. -/
abbrev T (r : State) (W : Nat → Prop) (y : XState) (p : Pt) : XState → Prop := On r W y tryFree tryFreeFrameCode p

/-- Memory after the push of `x30`, and after the lock is taken. -/
def m1 (y : XState) (S : Nat) : Mm := writeLE y.core.mem (BitVec.ofNat 64 (S - 16)) (y.core.rX 30).toNat 8
def m2 (y : XState) (S : Nat) : Mm := writeLE (m1 y S) (BitVec.ofNat 64 poolAddr) 1 1

/-- The registers once the lock is held. -/
def gL (y : XState) : List (Nat × BitVec 64) :=
  [(11, BitVec.ofNat 64 0), (8, BitVec.ofNat 64 1), (8, BitVec.ofNat 64 0), (9, daifV y.core), (10, BitVec.ofNat 64 poolAddr)]

theorem pool_lt : poolAddr + 0x4030 ≤ 2 ^ 64 := by decide

theorem own_pool (S x : Nat) (h1 : poolAddr ≤ x) (h2 : x < poolAddr + 0x4030) : Own poolAddr S x := Or.inl ⟨h1, h2⟩

theorem on_start (h : FreePre r W X y S st pa) :
    T r W y ⟨0, y.core.mem, [], y.core.SP_EL1, y.core.nzcv, y.core.excl, false⟩ y :=
  ⟨h.at0.code, h.at0.ctx, h.at0.pc, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, h.at0.el, h.at0.spsel, h.at0.il, rfl, rfl,
    rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

theorem slot_eq (h : FreePre r W X y S st pa) :
    y.core.SP_EL1 + BitVec.ofNat 64 (2 ^ 64 - 16) = BitVec.ofNat 64 (S - 16) := by
  have h1 := h.s_ge
  have e : S + (2 ^ 64 - 16) = (S - 16) + 2 ^ 64 * 1 := by omega
  rw [h.sp, ofNat_add_ofNat, e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mul_mod_self_left]

/-- Words 0-9: `x30` pushed, interrupts masked, the lock taken. -/
theorem tf_head (h : FreePre r W X y S st pa) :
    Rn 10 y (T r W y ⟨10, m2 y S, gL y, BitVec.ofNat 64 (S - 16), y.core.nzcv, .none, true⟩) := by
  have hge := h.s_ge
  have hal := h.s_al
  have hlt := h.s_lt
  have hdj := h.dj
  have hown : Own poolAddr S poolAddr := own_pool S _ (Nat.le_refl _) (by omega)
  have hslot : Own poolAddr S (S - 16) := Or.inr ⟨Nat.le_refl _, by omega⟩
  have s0 := rn_zero (on_start h)
  have s1 : Rn 1 y (T r W y ⟨1, m1 y S, [], BitVec.ofNat 64 (S - 16), y.core.nzcv, y.core.excl, false⟩) :=
    rn_step s0 (fun z hz => on_push hz (by decide) 0xf81f0ffe rfl 30 (BitVec.ofNat 64 (2 ^ 64 - 16)) rfl rfl (S - 16)
      (by omega) (slot_eq h) (by omega) (fun x hx => h.own_w x (Or.inr ⟨hx.1, by omega⟩)) (h.own_wr _ hslot))
  have s2 : Rn 2 y (T r W y ⟨2, m1 y S, [], BitVec.ofNat 64 (S - 16), y.core.nzcv, y.core.excl, false⟩) :=
    rn_step s1 (fun z hz => on_nx hz (by decide) 0xd503201f rfl .NOP rfl rfl (fun s _ => rfl))
  have s3 : Rn 3 y (T r W y ⟨3, m1 y S, [(10, BitVec.ofNat 64 poolAddr)], BitVec.ofNat 64 (S - 16), y.core.nzcv,
      y.core.excl, false⟩) :=
    rn_step s2 (fun z hz => on_wr hz (by decide) 0x10480c4a rfl (.ADR false 10 (BitVec.ofNat 64 0x90188)) rfl rfl 10
      (by decide) (BitVec.ofNat 64 poolAddr) (fun s K => by
        rw [exec_adr, K.pc]
        exact congrArg (fun b => Res.ok (s.wX 10 b).next)
          (show BitVec.ofNat 64 (tryFree + 4 * 2) + BitVec.ofNat 64 0x90188 = BitVec.ofNat 64 poolAddr by decide)))
  have s4 : Rn 4 y (T r W y ⟨4, m1 y S, [(9, daifV y.core), (10, BitVec.ofNat 64 poolAddr)], BitVec.ofNat 64 (S - 16),
      y.core.nzcv, y.core.excl, false⟩) :=
    rn_step s3 (fun z hz => on_mrsDaif hz (by decide) 0xd53b4229 rfl 9 (by decide) rfl rfl rfl)
  have s5 : Rn 5 y (T r W y ⟨5, m1 y S, [(9, daifV y.core), (10, BitVec.ofNat 64 poolAddr)], BitVec.ofNat 64 (S - 16),
      y.core.nzcv, y.core.excl, true⟩) :=
    rn_step s4 (fun z hz => on_daifSet hz (by decide) 0xd50342df rfl 2 rfl rfl)
  have hlk : readLE (m1 y S) (BitVec.ofNat 64 poolAddr) 1 = 0 := by
    unfold m1
    rw [readLE_writeLE_disj _ _ _ _ poolAddr 1 (by omega) (by decide) (by omega)]
    exact h.pool.lock
  have s6 : Rn 6 y (T r W y ⟨6, m1 y S, [(8, BitVec.ofNat 64 0), (9, daifV y.core), (10, BitVec.ofNat 64 poolAddr)],
      BitVec.ofNat 64 (S - 16), y.core.nzcv, .some (BitVec.ofNat 64 poolAddr, 1), true⟩) :=
    rn_step s5 (fun z hz => on_ldxrb hz (by decide) 0x085ffd48 rfl 8 10 (by decide) (by decide) rfl rfl
      (BitVec.ofNat 64 poolAddr) rfl (h.own_rd _ hown) 0 hlk)
  have s7 : Rn 7 y (T r W y ⟨7, m1 y S, [(8, BitVec.ofNat 64 0), (9, daifV y.core), (10, BitVec.ofNat 64 poolAddr)],
      BitVec.ofNat 64 (S - 16), y.core.nzcv, .some (BitVec.ofNat 64 poolAddr, 1), true⟩) :=
    rn_step s6 (fun z hz => on_nx hz (by decide) 0x350007a8 rfl (.CBZ false true 8 (BitVec.ofNat 64 244)) rfl rfl
      (fun s K => exec_cbnzW_zero (translate s) s 8 _ (by
        have e : s.rX 8 = BitVec.ofNat 64 0 := K.x 8
        rw [e]
        rfl)))
  have s8 : Rn 8 y (T r W y ⟨8, m1 y S, [(8, BitVec.ofNat 64 1), (8, BitVec.ofNat 64 0), (9, daifV y.core),
      (10, BitVec.ofNat 64 poolAddr)], BitVec.ofNat 64 (S - 16), y.core.nzcv, .some (BitVec.ofNat 64 poolAddr, 1), true⟩) :=
    rn_step s7 (fun z hz => on_movz hz (by decide) 0x52800028 rfl 8 (by decide) 1 rfl rfl)
  have s9 : Rn 9 y (T r W y ⟨9, m2 y S, gL y, BitVec.ofNat 64 (S - 16), y.core.nzcv, .none, true⟩) :=
    rn_step s8 (fun z hz => on_stxrb hz (by decide) 0x080b7d48 rfl 11 8 10 (by decide) (by decide) rfl rfl poolAddr
      (by decide) rfl rfl (fun x hx => h.own_w x (own_pool S x hx.1 (by omega))) (h.own_wr _ hown) 1 rfl)
  exact rn_step s9 (fun z hz => on_nx hz (by decide) 0x3500076b rfl (.CBZ false true 11 (BitVec.ofNat 64 236)) rfl rfl
      (fun s K => exec_cbnzW_zero (translate s) s 11 _ (by
        have e : s.rX 11 = BitVec.ofNat 64 0 := K.x 11
        rw [e]
        rfl)))

/-- The epilogue (words 13-17 and 48-52): unlock, restore `DAIF`, return `w8`. -/
theorem tf_tail (h : FreePre r W X y S st pa) {n k0 : Nat} {m : Mm} {g : List (Nat × BitVec 64)} {f : BitVec.Nzcv} (c : Nat)
    (hr : Rn n y (T r W y ⟨k0, m, g, BitVec.ofNat 64 (S - 16), f, .none, true⟩)) (hk : k0 + 5 ≤ tryFreeFrameCode.length)
    (w0 : wordAt tryFreeFrameCode k0 = 0x089ffd5f) (w1 : wordAt tryFreeFrameCode (k0 + 1) = 0xd51b4229)
    (w2 : wordAt tryFreeFrameCode (k0 + 2) = 0x2a0803e0) (w3 : wordAt tryFreeFrameCode (k0 + 3) = 0xf84107fe)
    (w4 : wordAt tryFreeFrameCode (k0 + 4) = 0xd65f03c0) (g10 : look y.core g 10 = BitVec.ofNat 64 poolAddr)
    (g9 : look y.core g 9 = daifV y.core) (g8 : look y.core g 8 = BitVec.ofNat 64 c)
    (hcc : trunc false ((0 : BitVec 64) ||| BitVec.ofNat 64 (shiftW 32 (trunc false (BitVec.ofNat 64 c)).toNat .LSL 0)) =
      BitVec.ofNat 64 c) (hg : small g = true)
    (hs : readLE m (BitVec.ofNat 64 (S - 16)) 8 = (y.core.rX 30).toNat) :
    ∃ z, xrun (n + 5) y = .normal z ∧ FreeOut y z c ∧
      z.core.mem = writeLE m (BitVec.ofNat 64 poolAddr) 0 1 ∧ Ctx r W z.core := by
  have hge := h.s_ge
  have hal := h.s_al
  have hlt := h.s_lt
  have hdj := h.dj
  have hown : Own poolAddr S poolAddr := own_pool S _ (Nat.le_refl _) (by omega)
  have hslot : Own poolAddr S (S - 16) := Or.inr ⟨Nat.le_refl _, by omega⟩
  have s1 : Rn (n + 1) y (T r W y ⟨k0 + 1, writeLE m (BitVec.ofNat 64 poolAddr) 0 1, g, BitVec.ofNat 64 (S - 16), f, .none,
      true⟩) :=
    rn_step hr (fun z hz => on_st hz (show k0 < _ by omega) 0x089ffd5f w0
      (.LDST .STORE 0 false 32 31 10 (.imm (BitVec.ofNat 64 0) false false) true) rfl rfl poolAddr 0 1 (by decide)
      (fun x hx => h.own_w x (own_pool S x hx.1 (by omega))) (fun s K => by
        rw [exec_stlrb (translate s) s 31 10 _ (by decide) ((K.x 10).trans g10) (ctx_tr K.ctx (h.own_wr _ hown)), storeVal_zr31]))
  have s2 : Rn (n + 2) y (T r W y ⟨k0 + 2, writeLE m (BitVec.ofNat 64 poolAddr) 0 1, g, BitVec.ofNat 64 (S - 16), f, .none,
      false⟩) :=
    rn_step s1 (fun z hz => on_msrDaif hz (show k0 + 1 < _ by omega) 0xd51b4229 w1 9 rfl rfl g9)
  have s3 : Rn (n + 3) y (T r W y ⟨k0 + 3, writeLE m (BitVec.ofNat 64 poolAddr) 0 1, (0, BitVec.ofNat 64 c) :: g,
      BitVec.ofNat 64 (S - 16), f, .none, false⟩) :=
    rn_step s2 (fun z hz => on_movW hz (show k0 + 2 < _ by omega) 0x2a0803e0 w2 0 8 (by decide) rfl rfl c g8 hcc)
  have s4 : Rn (n + 4) y (T r W y ⟨k0 + 4, writeLE m (BitVec.ofNat 64 poolAddr) 0 1,
      (30, y.core.rX 30) :: (0, BitVec.ofNat 64 c) :: g, BitVec.ofNat 64 (S - 16) + BitVec.ofNat 64 16, f, .none, false⟩) :=
    rn_step s3 (fun z hz => on_pop hz (show k0 + 3 < _ by omega) 0xf84107fe w3 30 (by decide) (BitVec.ofNat 64 16) rfl rfl
      (S - 16) (by omega) rfl (by omega) (h.own_rd _ hslot) (y.core.rX 30)
      (slot_out hs (by omega) poolAddr 0 1 (by decide) (by omega)))
  obtain ⟨z, hz, hp⟩ := s4
  have hstep : xstep z = .normal ⟨{ z.core with PC := z.core.rX 30 }, z.V⟩ :=
    on_exec hp (show k0 + 4 < _ by omega) 0xd65f03c0 w4 (.BRANCH_REG .RET 30) rfl rfl _ (exec_ret (translate z.core) z.core)
  refine ⟨⟨{ z.core with PC := z.core.rX 30 }, z.V⟩, ?_, ⟨?_, (rX_R rfl 0).trans (hp.x 0), fun i h0 hi => ?_, ?_, hp.sp0, hp.sys, hp.tlb,
    hp.el.trans h.at0.el.symm, hp.spsel.trans h.at0.spsel.symm, hp.il.trans h.at0.il.symm, hp.da rfl, hp.V⟩, hp.mem,
    ctx_step hp.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)⟩
  · exact xrun_comp1 hz hstep
  · show z.core.rX 30 = _
    exact hp.x 30
  · refine (rX_R rfl i).trans ((hp.x i).trans ?_)
    show (if i = 30 then y.core.rX 30 else if i = 0 then BitVec.ofNat 64 c else look y.core g i) = _
    by_cases e : i = 30
    · rw [if_pos e, e]
    · rw [if_neg e, if_neg h0]
      exact look_small y.core g hg i h0 hi
  · refine hp.sp.trans ?_
    show BitVec.ofNat 64 (S - 16) + BitVec.ofNat 64 16 = _
    rw [ofNat_add_ofNat, Nat.sub_add_cancel hge, h.sp]

/-! ### Memory with the lock held -/

theorem slot_m2 (h : FreePre r W X y S st pa) :
    readLE (m2 y S) (BitVec.ofNat 64 (S - 16)) 8 = (y.core.rX 30).toNat := by
  have hge := h.s_ge
  have hlt := h.s_lt
  have hdj := h.dj
  refine slot_out ?_ (by omega) poolAddr 1 1 (by decide) (by omega)
  unfold m1
  rw [readLE_writeLE_same _ _ _ _ (by decide)]
  exact Nat.mod_eq_of_lt (y.core.rX 30).isLt

theorem fields_m2 (h : FreePre r W X y S st pa) : Fields (m2 y S) poolAddr st.POOL := by
  have hge := h.s_ge
  have hlt := h.s_lt
  have hdj := h.dj
  exact fields_out (fields_out h.pool.fields pool_lt (S - 16) _ 8 (by omega) (by omega)) pool_lt poolAddr 1 1 (by decide)
    (Or.inl (by omega))

theorem ram_m2 (h : FreePre r W X y S st pa) : RamAt X (m2 y S) st.mem := by
  have hge := h.s_ge
  have hlt := h.s_lt
  exact ram_own (ram_own h.ram (S - 16) _ 8 (by omega) (fun x hx => h.own_x x (Or.inr ⟨hx.1, by omega⟩))) poolAddr 1 1 (by decide)
    (fun x hx => h.own_x x (own_pool S x hx.1 (by omega)))

/-- What the call leaves, tied to the translation. -/
def Agrees (r : State) (W X : Nat → Prop) (y : XState) (S : Nat) (st : Frame.St) (pa : UInt64) : Prop :=
  ∃ n z res st', n ≤ 47 ∧ Frame.try_free_frame bc pa st = .ok (res, st') ∧ xrun n y = .normal z ∧
    FreeOut y z (code res) ∧ PoolAt z.core.mem poolAddr st'.POOL ∧ RamAt X z.core.mem st'.mem ∧
    Ctx r W z.core

/-- The end of the call, from word 13 or 48 with memory `m`. -/
theorem tf_end (h : FreePre r W X y S st pa) {n : Nat} {z : XState} {m : Mm} {res : Rust.Result Unit Frame.FreeError}
    {st' : Frame.St} (hn : n ≤ 47) (ht : Frame.try_free_frame bc pa st = .ok (res, st')) (hx : xrun n y = .normal z)
    (ho : FreeOut y z (code res)) (hm : z.core.mem = writeLE m (BitVec.ofNat 64 poolAddr) 0 1) (hc : Ctx r W z.core)
    (hf : Fields m poolAddr st'.POOL) (hram : RamAt X m st'.mem) : Agrees r W X y S st pa := by
  refine ⟨n, z, res, st', hn, ht, hx, ho, ⟨?_, ?_⟩, ?_, hc⟩
  · rw [hm, readLE_writeLE_same _ _ _ _ (by decide)]
  · rw [hm]
    exact fields_out hf pool_lt poolAddr 0 1 (by decide) (Or.inl (by omega))
  · rw [hm]
    exact ram_own hram poolAddr 0 1 (by decide) (fun x hx => h.own_x x (own_pool S x hx.1 (by omega)))

/-- An error: from word 13 with `w8 = c` and memory as when the lock was taken. -/
theorem tf_err (h : FreePre r W X y S st pa) {n : Nat} {g : List (Nat × BitVec 64)} {f : BitVec.Nzcv}
    (res : Rust.Result Unit Frame.FreeError) (hn : n ≤ 42)
    (hr : Rn n y (T r W y ⟨13, m2 y S, g, BitVec.ofNat 64 (S - 16), f, .none, true⟩))
    (g10 : look y.core g 10 = BitVec.ofNat 64 poolAddr) (g9 : look y.core g 9 = daifV y.core)
    (g8 : look y.core g 8 = BitVec.ofNat 64 (code res)) (hg : small g = true)
    (ht : Frame.try_free_frame bc pa st = .ok (res, st)) : Agrees r W X y S st pa := by
  obtain ⟨z, hz, ho, hm, hc⟩ := tf_tail h (code res) hr (by decide) rfl rfl rfl rfl rfl g10 g9 g8
    (by cases res with
        | ok u => rfl
        | err e => cases e <;> rfl) hg (slot_m2 h)
  exact tf_end h (by omega) ht hz ho hm hc (fields_m2 h) (ram_m2 h)

/-! ### Alignment and bounds -/

/-- The flags of `tst x0, #0xfff`. -/
def fA (pa : UInt64) : BitVec.Nzcv := logicFlags true (pa.toBitVec &&& BitVec.ofNat 64 4095)

/-- The flags of `cmp x0, v`. -/
def fC (pa v : UInt64) : BitVec.Nzcv := (BitVec.adc pa.toBitVec (~~~v.toBitVec) true).2

theorem fA_z (pa : UInt64) : (fA pa).z = decide (pa.toNat % 4096 = 0) := tst_page pa.toBitVec
theorem fC_c (pa v : UInt64) : (fC pa v).c = decide (v.toNat ≤ pa.toNat) := cmp_c pa.toBitVec v.toBitVec

theorem tf_11 (h : FreePre r W X y S st pa) :
    Rn 11 y (T r W y ⟨11, m2 y S, gL y, BitVec.ofNat 64 (S - 16), fA pa, .none, true⟩) :=
  rn_step (tf_head h) (fun z hz => on_fl hz (by decide) 0xf2402c1f rfl
    (.LOGICAL_IMM true .AND true 31 0 (BitVec.ofNat 64 4095)) rfl rfl (fA pa) (fun s K => by
      have e : s.rX 0 = pa.toBitVec := (K.x 0).trans h.x0
      show Res.ok (State.next (s.setNZCV (logicFlags true (s.rX 0 &&& BitVec.ofNat 64 4095)))) = _
      rw [e]
      rfl))

/-- Registers at word 23 (`cmp x0, start` done). -/
def g23 (y : XState) (st : Frame.St) : List (Nat × BitVec 64) :=
  (12, st.POOL.start.toBitVec) :: (8, BitVec.ofNat 64 0) :: (11, BitVec.ofNat 64 (poolAddr + 0x4008)) ::
    (11, BitVec.ofNat 64 (poolAddr + 0x4000)) :: gL y

/-- Words 11-22, for a multiple of 4096. -/
theorem tf_23 (h : FreePre r W X y S st pa) (ha : pa.toNat % 4096 = 0) :
    Rn 17 y (T r W y ⟨23, m2 y S, g23 y st, BitVec.ofNat 64 (S - 16), fC pa st.POOL.start, .none, true⟩) := by
  have s1 : Rn 12 y (T r W y ⟨18, m2 y S, gL y, BitVec.ofNat 64 (S - 16), fA pa, .none, true⟩) :=
    rn_step (tf_11 h) (fun z hz => on_bt hz (by decide) 0x540000e0 rfl 0 (BitVec.ofNat 64 28) rfl rfl 18 (by decide)
      (fun s e _ => by
        show s.PSTATE.Z = true
        rw [e]
        exact (fA_z pa).trans (decide_eq_true ha)))
  have s2 : Rn 13 y (T r W y ⟨19, m2 y S, (11, BitVec.ofNat 64 (poolAddr + 0x4000)) :: gL y, BitVec.ofNat 64 (S - 16),
      fA pa, .none, true⟩) :=
    rn_step s1 (fun z hz => on_wr hz (by decide) 0xb00004ab rfl (.ADR true 11 (BitVec.ofNat 64 0x95000)) rfl rfl 11
      (by decide) (BitVec.ofNat 64 (poolAddr + 0x4000)) (fun s K => by
        show Res.ok (State.next (s.wX 11 (BitVec.ofNat 64 (fld s.PC 12 52 * 4096) + BitVec.ofNat 64 0x95000))) = _
        rw [K.pc]
        exact congrArg (fun b => Res.ok (s.wX 11 b).next)
          (show BitVec.ofNat 64 (fld (BitVec.ofNat 64 (tryFree + 4 * 18)) 12 52 * 4096) + BitVec.ofNat 64 0x95000 =
            BitVec.ofNat 64 (poolAddr + 0x4000) by decide)))
  have s3 : Rn 14 y (T r W y ⟨20, m2 y S, (11, BitVec.ofNat 64 (poolAddr + 0x4008)) ::
      (11, BitVec.ofNat 64 (poolAddr + 0x4000)) :: gL y, BitVec.ofNat 64 (S - 16), fA pa, .none, true⟩) :=
    rn_step s2 (fun z hz => on_wr hz (by decide) 0x9100216b rfl (.ADD_SUB_IMM true false false 11 11 (BitVec.ofNat 64 8))
      rfl rfl 11 (by decide) (BitVec.ofNat 64 (poolAddr + 0x4008)) (fun s K => by
        have e : s.rX 11 = BitVec.ofNat 64 (poolAddr + 0x4000) := K.x 11
        rw [exec_addImm (translate s) s 11 11 _ (by decide) (by decide), e, ofNat_add_ofNat]))
  have s4 : Rn 15 y (T r W y ⟨21, m2 y S, (8, BitVec.ofNat 64 0) :: (11, BitVec.ofNat 64 (poolAddr + 0x4008)) ::
      (11, BitVec.ofNat 64 (poolAddr + 0x4000)) :: gL y, BitVec.ofNat 64 (S - 16), fA pa, .none, true⟩) :=
    rn_step s3 (fun z hz => on_mov0 hz (by decide) 0x2a1f03e8 rfl 8 (by decide) rfl rfl)
  have s5 : Rn 16 y (T r W y ⟨22, m2 y S, g23 y st, BitVec.ofNat 64 (S - 16), fA pa, .none, true⟩) :=
    rn_step s4 (fun z hz => on_ldr hz (by decide) 0xf940016c rfl 12 11 (by decide) (by decide) (BitVec.ofNat 64 0) rfl rfl
      (poolAddr + 0x4008) (by decide) (BitVec.add_zero _) (by decide) (h.own_rd _ (own_pool S _ (by omega) (by omega)))
      st.POOL.start (fields_m2 h).start)
  exact rn_step s5 (fun z hz => on_cmp hz (by decide) 0xeb0c001f rfl 0 12 rfl rfl pa.toBitVec st.POOL.start.toBitVec h.x0 rfl)

/-- Registers at word 26 (`cmp x0, bump` done). -/
def g26 (y : XState) (st : Frame.St) : List (Nat × BitVec 64) := (11, st.POOL.bump.toBitVec) :: g23 y st

/-- Words 23-25, for a frame not below `start`. -/
theorem tf_26 (h : FreePre r W X y S st pa) (ha : pa.toNat % 4096 = 0) (h1 : st.POOL.start.toNat ≤ pa.toNat) :
    Rn 20 y (T r W y ⟨26, m2 y S, g26 y st, BitVec.ofNat 64 (S - 16), fC pa st.POOL.bump, .none, true⟩) := by
  have s1 : Rn 18 y (T r W y ⟨24, m2 y S, g23 y st, BitVec.ofNat 64 (S - 16), fC pa st.POOL.start, .none, true⟩) :=
    rn_step (tf_23 h ha) (fun z hz => on_bn hz (by decide) 0x54fffec3 rfl 3 (BitVec.ofNat 64 (2 ^ 64 - 40)) rfl rfl
      (fun s _ e => by
        show (!s.PSTATE.C) = false
        rw [e]
        exact congrArg (fun b => !b) ((fC_c pa st.POOL.start).trans (decide_eq_true h1))))
  have s2 : Rn 19 y (T r W y ⟨25, m2 y S, g26 y st, BitVec.ofNat 64 (S - 16), fC pa st.POOL.start, .none, true⟩) :=
    rn_step s1 (fun z hz => on_ldr hz (by decide) 0xf940096b rfl 11 11 (by decide) (by decide) (BitVec.ofNat 64 16) rfl rfl
      (poolAddr + 0x4018) (by decide) (ofNat_add_ofNat (poolAddr + 0x4008) 16) (by decide)
      (h.own_rd _ (own_pool S _ (by omega) (by omega))) st.POOL.bump (fields_m2 h).bump)
  exact rn_step s2 (fun z hz => on_cmp hz (by decide) 0xeb0b001f rfl 0 11 rfl rfl pa.toBitVec st.POOL.bump.toBitVec h.x0 rfl)

/-- A frame not handed out: `w0 = 0` (`BadFrame`), nothing changed. -/
theorem tf_bad (h : FreePre r W X y S st pa) (hh : ¬Frame.HandedOut st.POOL pa.toNat) : Agrees r W X y S st pa := by
  have ht := Frame.try_free_frame_bad (c := bc) hh
  by_cases ha : pa.toNat % 4096 = 0
  · by_cases h1 : st.POOL.start.toNat ≤ pa.toNat
    · have h2 : st.POOL.bump.toNat ≤ pa.toNat := by
        by_cases h2 : st.POOL.bump.toNat ≤ pa.toNat
        · exact h2
        · exact absurd ⟨ha, h1, by omega⟩ hh
      have s : Rn 21 y (T r W y ⟨13, m2 y S, g26 y st, BitVec.ofNat 64 (S - 16), fC pa st.POOL.bump, .none, true⟩) :=
        rn_step (tf_26 h ha h1) (fun z hz => on_bt hz (by decide) 0x54fffe62 rfl 2 (BitVec.ofNat 64 (2 ^ 64 - 52)) rfl rfl
          13 (by decide) (fun s _ e => by
            show s.PSTATE.C = true
            rw [e]
            exact (fC_c pa st.POOL.bump).trans (decide_eq_true h2)))
      exact tf_err h (.err .BadFrame) (by decide) s rfl rfl rfl rfl ht
    · have s : Rn 18 y (T r W y ⟨13, m2 y S, g23 y st, BitVec.ofNat 64 (S - 16), fC pa st.POOL.start, .none, true⟩) :=
        rn_step (tf_23 h ha) (fun z hz => on_bt hz (by decide) 0x54fffec3 rfl 3 (BitVec.ofNat 64 (2 ^ 64 - 40)) rfl rfl
          13 (by decide) (fun s _ e => by
            show (!s.PSTATE.C) = true
            rw [e]
            exact congrArg (fun b => !b) ((fC_c pa st.POOL.start).trans (decide_eq_false h1))))
      exact tf_err h (.err .BadFrame) (by decide) s rfl rfl rfl rfl ht
  · have s1 : Rn 12 y (T r W y ⟨12, m2 y S, gL y, BitVec.ofNat 64 (S - 16), fA pa, .none, true⟩) :=
      rn_step (tf_11 h) (fun z hz => on_bn hz (by decide) 0x540000e0 rfl 0 (BitVec.ofNat 64 28) rfl rfl (fun s e _ => by
        show s.PSTATE.Z = false
        rw [e]
        exact (fA_z pa).trans (decide_eq_false ha)))
    have s2 : Rn 13 y (T r W y ⟨13, m2 y S, (8, BitVec.ofNat 64 0) :: gL y, BitVec.ofNat 64 (S - 16), fA pa, .none,
        true⟩) :=
      rn_step s1 (fun z hz => on_mov0 hz (by decide) 0x2a1f03e8 rfl 8 (by decide) rfl rfl)
    exact tf_err h (.err .BadFrame) (by decide) s2 rfl rfl rfl rfl ht

/-! ### The bitmap word -/

/-- The index of the frame's word in the bitmap, the word, and its mask. -/
def wi (pa : UInt64) : Nat := Frame.idx bc pa.toNat / 64
def uw (st : Frame.St) (pa : UInt64) : UInt64 := st.POOL.used (wi pa)

structure Ranges (pa : UInt64) : Prop where
  lo : 0x40000000 ≤ pa.toNat
  hi : pa.toNat < 0x60000000
  al : pa.toNat % 4096 = 0

theorem ranges_of (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat) : Ranges pa := by
  have hr := Frame.PoolInv.handed_inRam h.inv hh
  exact ⟨hr.2.1, hr.2.2, hr.1⟩

theorem idx_eq (pa : UInt64) : Frame.idx bc pa.toNat = (pa.toNat - 0x40000000) / 4096 := rfl

theorem wi_lt (h : Ranges pa) : wi pa < 2048 := by
  unfold wi
  rw [idx_eq]
  have := h.hi
  omega

theorem wi_div (pa : UInt64) : (pa.toNat - 0x40000000) / 2 ^ 18 = wi pa := by
  unfold wi
  rw [idx_eq, Nat.div_div_eq_div_mul]

theorem bw_wi (h : Ranges pa) : (Frame.bw bc pa).toNat = wi pa := Frame.bw_toNat bc h.lo

/-- `x0 - RAM_START`, computed as `x0 + (-RAM_START)`. -/
theorem sub_ram (h : Ranges pa) :
    pa.toBitVec + BitVec.ofNat 64 0xffffffffc0000000 = BitVec.ofNat 64 (pa.toNat - 0x40000000) := by
  have hlo := h.lo
  have e : pa.toBitVec = BitVec.ofNat 64 pa.toNat := (BitVec.ofNat_toNat pa.toBitVec).symm
  have e2 : pa.toNat + 0xffffffffc0000000 = (pa.toNat - 0x40000000) + 2 ^ 64 * 1 := by omega
  rw [e, ofNat_add_ofNat, e2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mul_mod_self_left]

/-- `1 << (x0 >> 12)` is the translation's mask. -/
theorem mask_eq (h : Ranges pa) :
    BitVec.ofNat 64 (shiftW 64 (BitVec.ofNat 64 1).toNat .LSL ((BitVec.ofNat 64 (pa.toNat / 2 ^ 12)).toNat % 64)) =
      (Frame.bm bc pa).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have hlo := h.lo
  have hhi := h.hi
  have e1 : (BitVec.ofNat 64 (pa.toNat / 2 ^ 12)).toNat % 64 = Frame.idx bc pa.toNat % 64 := by
    rw [toNat_ofNat_lt (by omega), idx_eq]
    omega
  have hb : (Frame.bm bc pa).toBitVec.toNat = 2 ^ (Frame.idx bc pa.toNat % 64) := Frame.bm_toNat bc h.lo
  have hp : 2 ^ (Frame.idx bc pa.toNat % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (Nat.mod_lt _ (by decide))
  have h1 : (BitVec.ofNat 64 1).toNat = 1 := toNat_ofNat_lt (by decide)
  rw [e1, shiftW_lsl, hb, h1, Nat.one_mul, Nat.mod_eq_of_lt hp, toNat_ofNat_lt hp]

/-- The flags of `tst` on the word and the mask. -/
def fT (st : Frame.St) (pa : UInt64) : BitVec.Nzcv := logicFlags true ((uw st pa).toBitVec &&& (Frame.bm bc pa).toBitVec)

theorem fT_z (h : Ranges pa) : (fT st pa).z = !Frame.usedBit bc st.POOL pa.toNat := by
  have e : Frame.usedBit bc st.POOL pa.toNat = decide ((uw st pa &&& Frame.bm bc pa) ≠ 0) :=
    (FrameBits.and_two_pow_ne_zero _ _ _ (Frame.bm_toNat bc h.lo)).symm
  rw [e]
  show ((uw st pa &&& Frame.bm bc pa).toNat == 0) = _
  rw [beq_zero]
  by_cases h0 : (uw st pa &&& Frame.bm bc pa) = 0
  · rw [decide_eq_false (p := (uw st pa &&& Frame.bm bc pa) ≠ 0) (fun hn => hn h0), h0]
    rfl
  · rw [decide_eq_true (p := (uw st pa &&& Frame.bm bc pa) ≠ 0) h0,
      decide_eq_false (p := (uw st pa &&& Frame.bm bc pa).toNat = 0) (fun hn => h0 (UInt64.eq_of_toNat_eq hn))]
    rfl

/-- Registers at word 36, and at word 38 (`tst` done). -/
def g36 (y : XState) (st : Frame.St) (pa : UInt64) : List (Nat × BitVec 64) :=
  (13, (Frame.bm bc pa).toBitVec) :: (8, BitVec.ofNat 64 1) :: (13, BitVec.ofNat 64 (pa.toNat / 2 ^ 12)) ::
    (11, BitVec.ofNat 64 (poolAddr + 8 * wi pa)) :: (8, BitVec.ofNat 64 (wi pa)) :: (11, BitVec.ofNat 64 0) ::
    (8, BitVec.ofNat 64 (pa.toNat - 0x40000000)) :: (8, BitVec.ofNat 64 0xffffffffc0000000) :: g26 y st
def g38 (y : XState) (st : Frame.St) (pa : UInt64) : List (Nat × BitVec 64) := (12, (uw st pa).toBitVec) :: g36 y st pa

/-- Words 26-35: the word and mask of a frame handed out. -/
theorem tf_36 (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat) :
    Rn 30 y (T r W y ⟨36, m2 y S, g36 y st pa, BitVec.ofNat 64 (S - 16), fC pa st.POOL.bump, .none, true⟩) := by
  have hr := ranges_of h hh
  have hlo := hr.lo
  have hhi := hr.hi
  have hw := wi_lt hr
  have s1 : Rn 21 y (T r W y ⟨27, m2 y S, g26 y st, BitVec.ofNat 64 (S - 16), fC pa st.POOL.bump, .none, true⟩) :=
    rn_step (tf_26 h hh.1 hh.2.1) (fun z hz => on_bn hz (by decide) 0x54fffe62 rfl 2 (BitVec.ofNat 64 (2 ^ 64 - 52)) rfl rfl
      (fun s _ e => by
        show s.PSTATE.C = false
        rw [e]
        exact (fC_c pa st.POOL.bump).trans (decide_eq_false (by have := hh.2.2; omega))))
  have s2 : Rn 22 y (T r W y ⟨28, m2 y S, (8, BitVec.ofNat 64 0xffffffffc0000000) :: g26 y st, BitVec.ofNat 64 (S - 16),
      fC pa st.POOL.bump, .none, true⟩) :=
    rn_step s1 (fun z hz => on_wr hz (by decide) 0xb26287e8 rfl
      (.LOGICAL_IMM true .ORR false 8 31 (BitVec.ofNat 64 0xffffffffc0000000)) rfl rfl 8 (by decide)
      (BitVec.ofNat 64 0xffffffffc0000000) (fun s K => by
        show Res.ok (State.next (s.wX 8 ((0 : BitVec 64) ||| BitVec.ofNat 64 0xffffffffc0000000))) = _
        exact congrArg (fun b => Res.ok (s.wX 8 b).next)
          (show (0 : BitVec 64) ||| BitVec.ofNat 64 0xffffffffc0000000 = BitVec.ofNat 64 0xffffffffc0000000 by decide)))
  have s3 : Rn 23 y (T r W y ⟨29, m2 y S, (8, BitVec.ofNat 64 (pa.toNat - 0x40000000)) ::
      (8, BitVec.ofNat 64 0xffffffffc0000000) :: g26 y st, BitVec.ofNat 64 (S - 16), fC pa st.POOL.bump, .none, true⟩) :=
    rn_step s2 (fun z hz => on_wr hz (by decide) 0x8b080008 rfl (.ADD_SUB_SHIFT true false false 8 0 8 .LSL 0) rfl rfl 8
      (by decide) (BitVec.ofNat 64 (pa.toNat - 0x40000000)) (fun s K => by
        have e0 : s.rX 0 = pa.toBitVec := (K.x 0).trans h.x0
        have e8 : s.rX 8 = BitVec.ofNat 64 0xffffffffc0000000 := K.x 8
        rw [exec_addReg, e0, e8, sub_ram hr]))
  have s4 : Rn 24 y (T r W y ⟨30, m2 y S, (11, BitVec.ofNat 64 0) :: (8, BitVec.ofNat 64 (pa.toNat - 0x40000000)) ::
      (8, BitVec.ofNat 64 0xffffffffc0000000) :: g26 y st, BitVec.ofNat 64 (S - 16), fC pa st.POOL.bump, .none, true⟩) :=
    rn_step s3 (fun z hz => on_wr hz (by decide) 0xd35dfd0b rfl
      (.BITFIELD true true false 11 8 29 63 (2 ^ 64 - 1) (2 ^ (64 - 29) - 1)) rfl rfl 11 (by decide) (BitVec.ofNat 64 0)
      (fun s K => by
        have e8 : s.rX 8 = BitVec.ofNat 64 (pa.toNat - 0x40000000) := K.x 8
        rw [exec_lsr (translate s) s 11 8 29 (by decide), e8, toNat_ofNat_lt (by omega),
          Nat.div_eq_of_lt (show pa.toNat - 0x40000000 < 2 ^ 29 by omega)]))
  have s5 : Rn 25 y (T r W y ⟨31, m2 y S, (8, BitVec.ofNat 64 (wi pa)) :: (11, BitVec.ofNat 64 0) ::
      (8, BitVec.ofNat 64 (pa.toNat - 0x40000000)) :: (8, BitVec.ofNat 64 0xffffffffc0000000) :: g26 y st,
      BitVec.ofNat 64 (S - 16), fC pa st.POOL.bump, .none, true⟩) :=
    rn_step s4 (fun z hz => on_wr hz (by decide) 0xd352fd08 rfl
      (.BITFIELD true true false 8 8 18 63 (2 ^ 64 - 1) (2 ^ (64 - 18) - 1)) rfl rfl 8 (by decide) (BitVec.ofNat 64 (wi pa))
      (fun s K => by
        have e8 : s.rX 8 = BitVec.ofNat 64 (pa.toNat - 0x40000000) := K.x 8
        rw [exec_lsr (translate s) s 8 8 18 (by decide), e8, toNat_ofNat_lt (by omega), wi_div]))
  have s6 : Rn 26 y (T r W y ⟨32, m2 y S, (8, BitVec.ofNat 64 (wi pa)) :: (11, BitVec.ofNat 64 0) ::
      (8, BitVec.ofNat 64 (pa.toNat - 0x40000000)) :: (8, BitVec.ofNat 64 0xffffffffc0000000) :: g26 y st,
      BitVec.ofNat 64 (S - 16), fC pa st.POOL.bump, .none, true⟩) :=
    rn_step s5 (fun z hz => on_nx hz (by decide) 0xb50002cb rfl (.CBZ true true 11 (BitVec.ofNat 64 88)) rfl rfl
      (fun s K => exec_cbnzX_zero (translate s) s 11 _ (by
        have e : s.rX 11 = BitVec.ofNat 64 0 := K.x 11
        rw [e]
        rfl)))
  have s7 : Rn 27 y (T r W y ⟨33, m2 y S, (11, BitVec.ofNat 64 (poolAddr + 8 * wi pa)) :: (8, BitVec.ofNat 64 (wi pa)) ::
      (11, BitVec.ofNat 64 0) :: (8, BitVec.ofNat 64 (pa.toNat - 0x40000000)) :: (8, BitVec.ofNat 64 0xffffffffc0000000) ::
      g26 y st, BitVec.ofNat 64 (S - 16), fC pa st.POOL.bump, .none, true⟩) :=
    rn_step s6 (fun z hz => on_wr hz (by decide) 0x8b080d4b rfl (.ADD_SUB_SHIFT true false false 11 10 8 .LSL 3) rfl rfl 11
      (by decide) (BitVec.ofNat 64 (poolAddr + 8 * wi pa)) (fun s K => by
        have e8 : s.rX 8 = BitVec.ofNat 64 (wi pa) := K.x 8
        have e10 : s.rX 10 = BitVec.ofNat 64 poolAddr := K.x 10
        have e3 : wi pa * 2 ^ 3 = 8 * wi pa := Nat.mul_comm _ _
        rw [exec_addLsl, e8, e10, shiftW_lsl, toNat_ofNat_lt (show wi pa < 2 ^ 64 by omega), e3,
          Nat.mod_eq_of_lt (show 8 * wi pa < 2 ^ 64 by omega), ofNat_add_ofNat]))
  have s8 : Rn 28 y (T r W y ⟨34, m2 y S, (13, BitVec.ofNat 64 (pa.toNat / 2 ^ 12)) ::
      (11, BitVec.ofNat 64 (poolAddr + 8 * wi pa)) :: (8, BitVec.ofNat 64 (wi pa)) ::
      (11, BitVec.ofNat 64 0) :: (8, BitVec.ofNat 64 (pa.toNat - 0x40000000)) :: (8, BitVec.ofNat 64 0xffffffffc0000000) ::
      g26 y st, BitVec.ofNat 64 (S - 16), fC pa st.POOL.bump, .none, true⟩) :=
    rn_step s7 (fun z hz => on_wr hz (by decide) 0xd34cfc0d rfl
      (.BITFIELD true true false 13 0 12 63 (2 ^ 64 - 1) (2 ^ (64 - 12) - 1)) rfl rfl 13 (by decide)
      (BitVec.ofNat 64 (pa.toNat / 2 ^ 12)) (fun s K => by
        have e0 : s.rX 0 = pa.toBitVec := (K.x 0).trans h.x0
        rw [exec_lsr (translate s) s 13 0 12 (by decide), e0]
        rfl))
  have s9 : Rn 29 y (T r W y ⟨35, m2 y S, (8, BitVec.ofNat 64 1) :: (13, BitVec.ofNat 64 (pa.toNat / 2 ^ 12)) ::
      (11, BitVec.ofNat 64 (poolAddr + 8 * wi pa)) :: (8, BitVec.ofNat 64 (wi pa)) ::
      (11, BitVec.ofNat 64 0) :: (8, BitVec.ofNat 64 (pa.toNat - 0x40000000)) :: (8, BitVec.ofNat 64 0xffffffffc0000000) ::
      g26 y st, BitVec.ofNat 64 (S - 16), fC pa st.POOL.bump, .none, true⟩) :=
    rn_step s8 (fun z hz => on_movz hz (by decide) 0x52800028 rfl 8 (by decide) 1 rfl rfl)
  exact rn_step s9 (fun z hz => on_wr hz (by decide) 0x9acd210d rfl (.SHIFTV true .LSL 13 8 13) rfl rfl 13 (by decide)
    (Frame.bm bc pa).toBitVec (fun s K => by
      have e8 : s.rX 8 = BitVec.ofNat 64 1 := K.x 8
      have e13 : s.rX 13 = BitVec.ofNat 64 (pa.toNat / 2 ^ 12) := K.x 13
      show Res.ok (State.next (s.wX 13 (BitVec.ofNat 64 (shiftW 64 (s.rX 8).toNat .LSL ((s.rX 13).toNat % 64))))) = _
      rw [e8, e13, mask_eq hr]))

theorem word_addr (w : Nat) : poolAddr + 8 * w + 8 = poolAddr + 8 + 8 * w := by omega

/-- The bitmap word is among the function's bytes. -/
theorem word_own (S : Nat) {w : Nat} (hw : w < 2048) (x : Nat) (h1 : poolAddr + 8 + 8 * w ≤ x)
    (h2 : x < poolAddr + 8 + 8 * w + 8) : Own poolAddr S x := own_pool S x (by omega) (by omega)

theorem word_lt64 {w : Nat} (hw : w < 2048) : poolAddr + 8 + 8 * w + 8 ≤ 2 ^ 64 := by
  have := pool_lt
  omega

theorem word_al (w : Nat) : (poolAddr + 8 + 8 * w) % 8 = 0 := by
  have : poolAddr % 8 = 0 := by decide
  omega

/-- Words 36, 37: the word loaded and tested. -/
theorem tf_38 (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat) :
    Rn 32 y (T r W y ⟨38, m2 y S, g38 y st pa, BitVec.ofNat 64 (S - 16), fT st pa, .none, true⟩) := by
  have hr := ranges_of h hh
  have hw := wi_lt hr
  have hlt := word_lt64 hw
  have s1 : Rn 31 y (T r W y ⟨37, m2 y S, g38 y st pa, BitVec.ofNat 64 (S - 16), fC pa st.POOL.bump, .none, true⟩) :=
    rn_step (tf_36 h hh) (fun z hz => on_ldr hz (by decide) 0xf940056c rfl 12 11 (by decide) (by decide) (BitVec.ofNat 64 8)
      rfl rfl (poolAddr + 8 + 8 * wi pa) (by omega) (by
        show BitVec.ofNat 64 (poolAddr + 8 * wi pa) + BitVec.ofNat 64 8 = _
        rw [ofNat_add_ofNat, word_addr]) (word_al _)
      (h.own_rd _ (word_own S hw _ (Nat.le_refl _) (by omega))) (uw st pa) ((fields_m2 h).used _ hw))
  exact rn_step s1 (fun z hz => on_fl hz (by decide) 0xea0d019f rfl (.LOGICAL_SHIFT true .AND true false 31 12 13 .LSL 0)
    rfl rfl (fT st pa) (fun s K => by
      have e12 : s.rX 12 = (uw st pa).toBitVec := K.x 12
      have e13 : s.rX 13 = (Frame.bm bc pa).toBitVec := K.x 13
      rw [exec_tstReg, e12, e13]
      rfl))

/-- A frame handed out but free: `w0 = 1` (`DoubleFree`), nothing changed. -/
theorem tf_double (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat)
    (hu : Frame.usedBit bc st.POOL pa.toNat = false) : Agrees r W X y S st pa := by
  have hr := ranges_of h hh
  have ht := Frame.try_free_frame_double (Frame.virt_ok .wrap) h.inv ⟨Frame.HandedOut.inPool h.inv hh, hu⟩ hh
  have s : Rn 33 y (T r W y ⟨13, m2 y S, g38 y st pa, BitVec.ofNat 64 (S - 16), fT st pa, .none, true⟩) :=
    rn_step (tf_38 h hh) (fun z hz => on_bt hz (by decide) 0x54fffce0 rfl 0 (BitVec.ofNat 64 (2 ^ 64 - 100)) rfl rfl 13
      (by decide) (fun s e _ => by
        show s.PSTATE.Z = true
        rw [e]
        refine (fT_z hr).trans ?_
        rw [hu]
        rfl))
  exact tf_err h (.err .DoubleFree) (by decide) s rfl rfl rfl rfl ht

/-! ### The success path -/

/-- The bitmap word with the frame's bit cleared, and the pool afterwards. -/
def nw (st : Frame.St) (pa : UInt64) : UInt64 := uw st pa &&& ~~~(Frame.bm bc pa)
def newPool (st : Frame.St) (pa : UInt64) : Frame.Pool :=
  { st.POOL with used := (fun j => if j = wi pa then nw st pa else st.POOL.used j), free_list := pa, free := st.POOL.free + 1 }

/-- What the translation returns for an allocated frame. -/
theorem free_live (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat)
    (hu : Frame.usedBit bc st.POOL pa.toNat = true) {sm : Rust.Mem}
    (hm : Rust.writeUsize st.mem pa st.POOL.free_list = .ok sm) :
    Frame.try_free_frame bc pa st = .ok (.ok (), { st with POOL := newPool st pa, mem := sm }) := by
  have hr := ranges_of h hh
  have hram := Frame.PoolInv.handed_inRam h.inv hh
  have hs : Frame.setWord bc st.POOL pa false = (fun j => if j = wi pa then nw st pa else st.POOL.used j) := by
    show (fun j => if j = (Frame.bw bc pa).toNat then st.POOL.used (Frame.bw bc pa).toNat &&& ~~~(Frame.bm bc pa)
      else st.POOL.used j) = _
    rw [bw_wi hr]
    rfl
  unfold Frame.try_free_frame
  rw [Frame.handed_out_true hh, Rust.bind_ok, if_neg (show ¬((!true) = true) from fun e => by cases e),
    Frame.is_used_eq (Frame.virt_ok .wrap) hram, Rust.bind_ok, hu,
    if_neg (show ¬((!true) = true) from fun e => by cases e),
    Frame.set_used_eq (Frame.virt_ok .wrap) _ hram false, Rust.bind_ok, hs]
  show Rust.bind (Rust.writeUsize st.mem pa st.POOL.free_list) _ = _
  rw [hm, Rust.bind_ok]
  show Rust.bind (Rust.add .wrap st.POOL.free 1) _ = _
  rw [Rust.add_wrap, Rust.bind_ok]
  rfl

def m3 (y : XState) (S : Nat) (st : Frame.St) (pa : UInt64) : Mm :=
  writeLE (m2 y S) (BitVec.ofNat 64 (poolAddr + 8 + 8 * wi pa)) (nw st pa).toNat 8
def m4 (y : XState) (S : Nat) (st : Frame.St) (pa : UInt64) : Mm :=
  writeLE (m3 y S st pa) (BitVec.ofNat 64 pa.toNat) st.POOL.free_list.toNat 8
def m5 (y : XState) (S : Nat) (st : Frame.St) (pa : UInt64) : Mm :=
  writeLE (m4 y S st pa) (BitVec.ofNat 64 (poolAddr + 0x4020)) pa.toNat 8
def m6 (y : XState) (S : Nat) (st : Frame.St) (pa : UInt64) : Mm :=
  writeLE (m5 y S st pa) (BitVec.ofNat 64 (poolAddr + 0x4028)) (st.POOL.free + 1).toNat 8

/-- The first word of the frame is not among the function's bytes. -/
theorem link_out (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat) :
    (pa.toNat + 8 ≤ poolAddr ∨ poolAddr + 0x4030 ≤ pa.toNat) ∧ (pa.toNat + 8 ≤ S - 16 ∨ S - 16 + 8 ≤ pa.toNat) := by
  have hge := h.s_ge
  have hf := h.fr hh
  have c1 : ¬(poolAddr ≤ pa.toNat ∧ pa.toNat < poolAddr + 0x4030) :=
    fun e => (hf pa.toNat ⟨Nat.le_refl _, by omega⟩).2 (Or.inl e)
  have c2 : ¬(pa.toNat ≤ poolAddr ∧ poolAddr < pa.toNat + 8) :=
    fun e => (hf poolAddr e).2 (Or.inl ⟨Nat.le_refl _, by omega⟩)
  have c3 : ¬(S - 16 ≤ pa.toNat ∧ pa.toNat < S) :=
    fun e => (hf pa.toNat ⟨Nat.le_refl _, by omega⟩).2 (Or.inr e)
  have c4 : ¬(pa.toNat ≤ S - 16 ∧ S - 16 < pa.toNat + 8) :=
    fun e => (hf (S - 16) e).2 (Or.inr ⟨Nat.le_refl _, by omega⟩)
  exact ⟨by omega, by omega⟩

theorem fields_m3 (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat) :
    Fields (m3 y S st pa) poolAddr
      { st.POOL with used := (fun j => if j = wi pa then nw st pa else st.POOL.used j) } :=
  fields_used (fields_m2 h) pool_lt (wi pa) (wi_lt (ranges_of h hh)) (nw st pa)

theorem fields_m4 (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat) :
    Fields (m4 y S st pa) poolAddr
      { st.POOL with used := (fun j => if j = wi pa then nw st pa else st.POOL.used j) } := by
  have hd := (link_out h hh).1
  have hhi := (ranges_of h hh).hi
  exact fields_out (fields_m3 h hh) pool_lt pa.toNat _ 8 (by omega) (by omega)

theorem fields_m6 (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat) :
    Fields (m6 y S st pa) poolAddr (newPool st pa) :=
  fields_free (fields_fl (fields_m4 h hh) pool_lt pa) pool_lt (st.POOL.free + 1)

theorem ram_m6 (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat) {sm : Rust.Mem}
    (hm : Rust.writeUsize st.mem pa st.POOL.free_list = .ok sm) : RamAt X (m6 y S st pa) sm := by
  have hw := wi_lt (ranges_of h hh)
  have hhi := (ranges_of h hh).hi
  have r3 : RamAt X (m3 y S st pa) st.mem :=
    ram_own (ram_m2 h) _ _ 8 (word_lt64 hw) (fun x hx => h.own_x x (word_own S hw x hx.1 hx.2))
  have r4 : RamAt X (m4 y S st pa) sm := ram_link r3 pa st.POOL.free_list (by omega) hm
  exact ram_own (ram_own r4 _ _ 8 (by decide) (fun x hx => h.own_x x (own_pool S x (by omega) (by omega)))) _ _ 8 (by decide)
    (fun x hx => h.own_x x (own_pool S x (by omega) (by omega)))

theorem slot_m6 (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat) :
    readLE (m6 y S st pa) (BitVec.ofNat 64 (S - 16)) 8 = (y.core.rX 30).toNat := by
  have hge := h.s_ge
  have hlt := h.s_lt
  have hdj := h.dj
  have hw := wi_lt (ranges_of h hh)
  have hhi := (ranges_of h hh).hi
  have hd := (link_out h hh).2
  have hp := pool_lt
  have s3 : readLE (m3 y S st pa) (BitVec.ofNat 64 (S - 16)) 8 = _ :=
    slot_out (slot_m2 h) (by omega) _ (nw st pa).toNat 8 (word_lt64 hw) (by omega)
  have s4 : readLE (m4 y S st pa) (BitVec.ofNat 64 (S - 16)) 8 = _ :=
    slot_out s3 (by omega) _ st.POOL.free_list.toNat 8 (by omega) (by omega)
  have s5 : readLE (m5 y S st pa) (BitVec.ofNat 64 (S - 16)) 8 = _ :=
    slot_out s4 (by omega) _ pa.toNat 8 (by omega) (by omega)
  exact slot_out s5 (by omega) _ (st.POOL.free + 1).toNat 8 (by omega) (by omega)

/-- Words 38-40: the bit cleared. -/
theorem tf_41 (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat)
    (hu : Frame.usedBit bc st.POOL pa.toNat = true) :
    Rn 35 y (T r W y ⟨41, m3 y S st pa, (8, (nw st pa).toBitVec) :: g38 y st pa, BitVec.ofNat 64 (S - 16), fT st pa, .none,
      true⟩) := by
  have hr := ranges_of h hh
  have hw := wi_lt hr
  have s1 : Rn 33 y (T r W y ⟨39, m2 y S, g38 y st pa, BitVec.ofNat 64 (S - 16), fT st pa, .none, true⟩) :=
    rn_step (tf_38 h hh) (fun z hz => on_bn hz (by decide) 0x54fffce0 rfl 0 (BitVec.ofNat 64 (2 ^ 64 - 100)) rfl rfl
      (fun s e _ => by
        show s.PSTATE.Z = false
        rw [e]
        refine (fT_z hr).trans ?_
        rw [hu]
        rfl))
  have s2 : Rn 34 y (T r W y ⟨40, m2 y S, (8, (nw st pa).toBitVec) :: g38 y st pa, BitVec.ofNat 64 (S - 16), fT st pa,
      .none, true⟩) :=
    rn_step s1 (fun z hz => on_wr hz (by decide) 0x8a2d0188 rfl (.LOGICAL_SHIFT true .AND false true 8 12 13 .LSL 0) rfl rfl
      8 (by decide) (nw st pa).toBitVec (fun s K => by
        have e12 : s.rX 12 = (uw st pa).toBitVec := K.x 12
        have e13 : s.rX 13 = (Frame.bm bc pa).toBitVec := K.x 13
        rw [exec_bic, e12, e13]
        rfl))
  exact rn_step s2 (fun z hz => on_str hz (by decide) 0xf9000568 rfl 8 11 (by decide) (BitVec.ofNat 64 8) rfl rfl
    (poolAddr + 8 + 8 * wi pa) (word_lt64 hw) (by
      show BitVec.ofNat 64 (poolAddr + 8 * wi pa) + BitVec.ofNat 64 8 = _
      rw [ofNat_add_ofNat, word_addr]) (word_al _) (fun x hx => h.own_w x (word_own S hw x hx.1 hx.2))
    (h.own_wr _ (word_own S hw _ (Nat.le_refl _) (by omega))) (nw st pa) rfl)

/-- Registers at word 48. -/
def g48 (y : XState) (st : Frame.St) (pa : UInt64) : List (Nat × BitVec 64) :=
  (8, BitVec.ofNat 64 2) :: (8, (st.POOL.free + 1).toBitVec) :: (8, st.POOL.free.toBitVec) ::
    (8, st.POOL.free_list.toBitVec) :: (8, (nw st pa).toBitVec) :: g38 y st pa

/-- Words 41-47: the frame linked in front of the free list, and counted. -/
theorem tf_48 (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat)
    (hu : Frame.usedBit bc st.POOL pa.toNat = true) :
    Rn 42 y (T r W y ⟨48, m6 y S st pa, g48 y st pa, BitVec.ofNat 64 (S - 16), fT st pa, .none, true⟩) := by
  have hr := ranges_of h hh
  have hhi := hr.hi
  have hal := hr.al
  have o20 : Own poolAddr S (poolAddr + 0x4020) := own_pool S _ (by omega) (by omega)
  have o28 : Own poolAddr S (poolAddr + 0x4028) := own_pool S _ (by omega) (by omega)
  have s1 : Rn 36 y (T r W y ⟨42, m3 y S st pa, (8, st.POOL.free_list.toBitVec) :: (8, (nw st pa).toBitVec) ::
      g38 y st pa, BitVec.ofNat 64 (S - 16), fT st pa, .none, true⟩) :=
    rn_step (tf_41 h hh hu) (fun z hz => on_ldr hz (by decide) 0xf9601148 rfl 8 10 (by decide) (by decide)
      (BitVec.ofNat 64 0x4020) rfl rfl (poolAddr + 0x4020) (by decide) (ofNat_add_ofNat poolAddr 0x4020) (by decide)
      (h.own_rd _ o20) st.POOL.free_list (fields_m3 h hh).free_list)
  have s2 : Rn 37 y (T r W y ⟨43, m4 y S st pa, (8, st.POOL.free_list.toBitVec) :: (8, (nw st pa).toBitVec) ::
      g38 y st pa, BitVec.ofNat 64 (S - 16), fT st pa, .none, true⟩) :=
    rn_step s1 (fun z hz => on_str hz (by decide) 0xf9000008 rfl 8 0 (by decide) (BitVec.ofNat 64 0) rfl rfl
      pa.toNat (by omega) (by
        show y.core.rX 0 + BitVec.ofNat 64 0 = _
        rw [h.x0]
        exact (BitVec.add_zero _).trans (BitVec.ofNat_toNat pa.toBitVec).symm) (by omega)
      (fun x hx => (h.fr hh x hx).1) (h.fr_wr hh) st.POOL.free_list rfl)
  have s3 : Rn 38 y (T r W y ⟨44, m4 y S st pa, (8, st.POOL.free.toBitVec) :: (8, st.POOL.free_list.toBitVec) ::
      (8, (nw st pa).toBitVec) :: g38 y st pa, BitVec.ofNat 64 (S - 16), fT st pa, .none, true⟩) :=
    rn_step s2 (fun z hz => on_ldr hz (by decide) 0xf9601548 rfl 8 10 (by decide) (by decide)
      (BitVec.ofNat 64 0x4028) rfl rfl (poolAddr + 0x4028) (by decide) (ofNat_add_ofNat poolAddr 0x4028) (by decide)
      (h.own_rd _ o28) st.POOL.free (fields_m4 h hh).free)
  have s4 : Rn 39 y (T r W y ⟨45, m5 y S st pa, (8, st.POOL.free.toBitVec) :: (8, st.POOL.free_list.toBitVec) ::
      (8, (nw st pa).toBitVec) :: g38 y st pa, BitVec.ofNat 64 (S - 16), fT st pa, .none, true⟩) :=
    rn_step s3 (fun z hz => on_str hz (by decide) 0xf9201140 rfl 0 10 (by decide) (BitVec.ofNat 64 0x4020) rfl rfl
      (poolAddr + 0x4020) (by decide) (ofNat_add_ofNat poolAddr 0x4020) (by decide)
      (fun x hx => h.own_w x (own_pool S x (by omega) (by omega))) (h.own_wr _ o20) pa h.x0)
  have s5 : Rn 40 y (T r W y ⟨46, m5 y S st pa, (8, (st.POOL.free + 1).toBitVec) :: (8, st.POOL.free.toBitVec) ::
      (8, st.POOL.free_list.toBitVec) :: (8, (nw st pa).toBitVec) :: g38 y st pa, BitVec.ofNat 64 (S - 16), fT st pa, .none,
      true⟩) :=
    rn_step s4 (fun z hz => on_wr hz (by decide) 0x91000508 rfl (.ADD_SUB_IMM true false false 8 8 (BitVec.ofNat 64 1))
      rfl rfl 8 (by decide) (st.POOL.free + 1).toBitVec (fun s K => by
        have e : s.rX 8 = st.POOL.free.toBitVec := K.x 8
        rw [exec_addImm (translate s) s 8 8 _ (by decide) (by decide), e]
        rfl))
  have s6 : Rn 41 y (T r W y ⟨47, m6 y S st pa, (8, (st.POOL.free + 1).toBitVec) :: (8, st.POOL.free.toBitVec) ::
      (8, st.POOL.free_list.toBitVec) :: (8, (nw st pa).toBitVec) :: g38 y st pa, BitVec.ofNat 64 (S - 16), fT st pa, .none,
      true⟩) :=
    rn_step s5 (fun z hz => on_str hz (by decide) 0xf9201548 rfl 8 10 (by decide) (BitVec.ofNat 64 0x4028) rfl rfl
      (poolAddr + 0x4028) (by decide) (ofNat_add_ofNat poolAddr 0x4028) (by decide)
      (fun x hx => h.own_w x (own_pool S x (by omega) (by omega))) (h.own_wr _ o28) (st.POOL.free + 1) rfl)
  exact rn_step s6 (fun z hz => on_movz hz (by decide) 0x52800048 rfl 8 (by decide) 2 rfl rfl)

/-- An allocated frame: `w0 = 2` (`Ok`), the frame freed. -/
theorem tf_live (h : FreePre r W X y S st pa) (hh : Frame.HandedOut st.POOL pa.toNat)
    (hu : Frame.usedBit bc st.POOL pa.toNat = true) : Agrees r W X y S st pa := by
  have ha := Frame.HandedOut.addr h.inv hh
  obtain ⟨sm, hm⟩ := Frame.writeUsize_some st.mem st.POOL.free_list ha.1 ha.2
  obtain ⟨z, hz, ho, hmem, hc⟩ := tf_tail h 2 (tf_48 h hh hu) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (slot_m6 h hh)
  exact tf_end h (res := .ok ()) (by decide) (free_live h hh hu hm) hz ho hmem hc (fields_m6 h hh) (ram_m6 h hh hm)

/-- **`try_free_frame`: the binary agrees with its translation.** Called
as `FreePre` says, the 71 words of the pinned ELF return to `x30` within
47 steps; `w0` encodes the result the translation returns, `POOL` holds
the pool it leaves (and is unlocked), every byte outside `X` is as in the memory it leaves, and `SP`, `DAIF`, the
system registers and every general register but `x0`, `x8`–`x13` are as at
the call. -/
theorem try_free_frame_bin (h : FreePre r W X y S st pa) :
    ∃ n z res st', n ≤ 47 ∧ Frame.try_free_frame bc pa st = .ok (res, st') ∧ xrun n y = .normal z ∧
      FreeOut y z (code res) ∧ PoolAt z.core.mem poolAddr st'.POOL ∧ RamAt X z.core.mem st'.mem ∧
      Ctx r W z.core := by
  show Agrees r W X y S st pa
  by_cases hh : Frame.HandedOut st.POOL pa.toNat
  · cases hu : Frame.usedBit bc st.POOL pa.toNat with
    | false => exact tf_double h hh hu
    | true => exact tf_live h hh hu
  · exact tf_bad h hh

end

end PtOs.FrameBin

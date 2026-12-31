/-!
# `AddressSpace::unmap` on its bytes

The compiled `arch::mmu::AddressSpace::unmap` (61 words, extracted from the
pinned ELF, `PtOs/Generated/SpaceUnmap.lean`) does what its translation
(`PtOs.Mmu.AddressSpace.unmap`, `PtOs/Generated/Mmu.lean`) says: `unmap_bin`,
through `unmap_split` (`PtOs/UnmapSplit.lean`) and, for the call it makes,
`try_free_frame_bin` (`PtOs/FrameBin.lean`).
-/

import PtOs.UnmapBinSym
import PtOs.UnmapSplit
import PtOs.Generated.SpaceUnmap

namespace PtOs.FrameBin

open Arm64 PtOs.Mmu PtOs.MmuBits

/-- The address of `AddressSpace::unmap` (`arm64/tests/extract.rs` checks it). -/
def unmapB : Nat := 0x4008bf90

theorem unmapB_addr : addressSpaceUnmapAddr.toNat = unmapB := by decide

/-- The bytes `unmap` and `try_free_frame` own: `POOL`, the 64 bytes below
`SP` and the `AddressSpace` at `Q`. -/
def UOwn (S Q x : Nat) : Prop :=
  (poolAddr ≤ x ∧ x < poolAddr + 0x4030) ∨ (S - 64 ≤ x ∧ x < S) ∨ (Q ≤ x ∧ x < Q + 24)

/-- The `AddressSpace` at `Q`, as rustc lays it out: `l1` at 0, `pages` at
8, `asid` at 16. -/
structure SelfAt (m : Mm) (Q : Nat) (self : AddressSpace) : Prop where
  l1 : readLE m (BitVec.ofNat 64 Q) 8 = self.l1.toNat
  pages : readLE m (BitVec.ofNat 64 (Q + 8)) 8 = self.pages.toNat
  asid : readLE m (BitVec.ofNat 64 (Q + 16)) 1 = self.asid.toNat

/-- The address of the L3 entry of `va` in table `t`. -/
def slotA (t va : Nat) : Nat := t * 4096 + vaK va * 8

/-- A call `self.unmap(va)` with `self` at `Q`. -/
structure UmPre (r : State) (W X : Nat → Prop) (y : XState) (S Q : Nat) (c : Mmu.Ctx) (σ : Sys) (s : State) (p : Nat)
    (P : Proc) (self : AddressSpace) (st : Mmu.St) (va : UInt64) : Prop where
  at0 : AtPre r W y unmapB addressSpaceUnmapCode 0
  try_code : CodeOk r W tryFree tryFreeFrameCode
  sp : y.core.SP_EL1 = BitVec.ofNat 64 S
  s_ge : 64 ≤ S
  s_al : S % 16 = 0
  s_lt : S ≤ 2 ^ 64
  dj : S ≤ poolAddr ∨ poolAddr + 0x4030 ≤ S - 64
  q_al : Q % 8 = 0
  q_lt : Q + 24 ≤ 2 ^ 64
  q_pool : Q + 24 ≤ poolAddr ∨ poolAddr + 0x4030 ≤ Q
  q_sp : Q + 24 ≤ S - 64 ∨ S ≤ Q
  own_x : ∀ x, UOwn S Q x → X x
  own_w : ∀ x, UOwn S Q x → W x
  own_rd : ∀ x, UOwn S Q x → IdAt r W .READ (BitVec.ofNat 64 x)
  own_wr : ∀ x, UOwn S Q x → IdAt r W .WRITE (BitVec.ofNat 64 x)
  x0 : y.core.rX 0 = BitVec.ofNat 64 Q
  x1 : y.core.rX 1 = va.toBitVec
  self_at : SelfAt y.core.mem Q self
  pool : PoolAt y.core.mem poolAddr st.POOL
  ram : RamAt X y.core.mem st.mem
  frame : c.frame = bc
  rel : Mmu.Rel c σ st s
  handle : Handle σ p P self
  tab_x : ∀ F : Nat, (σ.owner F).belongs p = true → ∀ x : Nat, F * 4096 ≤ x ∧ x < F * 4096 + 4096 → ¬X x
  tab_rd : ∀ F : Nat, (σ.owner F).belongs p = true → ∀ i : Nat, i < 512 → IdAt r W .READ (BitVec.ofNat 64 (F * 4096 + i * 8))
  slot : ∀ t, P.l3 (vaJ va.toNat) = .some t → (∀ x, slotA t va.toNat ≤ x ∧ x < slotA t va.toNat + 8 → W x) ∧
    IdAt r W .WRITE (BitVec.ofNat 64 (slotA t va.toNat))
  freed : ∀ f q, P.pages (vaJ va.toNat) (vaK va.toNat) = .some (f, q) →
    (∀ x, f * 4096 ≤ x ∧ x < f * 4096 + 8 → W x) ∧ IdAt r W .WRITE (BitVec.ofNat 64 (f * 4096))

/-- The state `z` at the return of a call made in `y`: only `x0`,
`x8`–`x13`, the flags, the monitor, the TLB and memory changed. -/
structure UmOut (y z : XState) : Prop where
  pc : z.core.PC = y.core.rX 30
  x : ∀ i, i ≠ 0 → (i < 8 ∨ 13 < i) → z.core.rX i = y.core.rX i
  sp : z.core.SP_EL1 = y.core.SP_EL1
  sp0 : z.core.SP_EL0 = y.core.SP_EL0
  sys : z.core.sys = y.core.sys
  el : z.core.PSTATE.EL = y.core.PSTATE.EL
  spsel : z.core.PSTATE.SPSel = y.core.PSTATE.SPSel
  il : z.core.PSTATE.IL = y.core.PSTATE.IL
  daif : z.core.PSTATE.D = y.core.PSTATE.D ∧ z.core.PSTATE.A = y.core.PSTATE.A ∧ z.core.PSTATE.I = y.core.PSTATE.I ∧
    z.core.PSTATE.F = y.core.PSTATE.F
  V : z.V = y.V

/-! ## Memory and descriptors -/

theorem disj_of {X : Nat → Prop} {A n B k : Nat} (h1 : ∀ x, A ≤ x ∧ x < A + n → ¬X x) (h2 : ∀ x, B ≤ x ∧ x < B + k → X x)
    (hn : 0 < n) (hk : 0 < k) : A + n ≤ B ∨ B + k ≤ A := by
  have c1 : ¬(B ≤ A ∧ A < B + k) := fun e => h1 A ⟨Nat.le_refl _, by omega⟩ (h2 A e)
  have c2 : ¬(A ≤ B ∧ B < A + n) := fun e => h1 B e (h2 B ⟨Nat.le_refl _, by omega⟩)
  omega

/-- A descriptor of the translation's memory, read by the machine. -/
theorem rd_desc {X : Nat → Prop} {m : Mm} {sm : Rust.Mem} (h : RamAt X m sm) {A : Nat} (hA : A + 8 ≤ 2 ^ 64)
    (hX : ∀ x, A ≤ x ∧ x < A + 8 → ¬X x) {d : BitVec 64} (hd : readDesc (armMem sm) (BitVec.ofNat 64 A) = d) :
    readLE m (BitVec.ofNat 64 A) 8 = d.toNat := by
  have e : readLE m (BitVec.ofNat 64 A) 8 = readLE (armMem sm) (BitVec.ofNat 64 A) 8 := by
    refine readLE_agree (armMem sm) m A 8 (fun x h1 h2 => BitVec.eq_of_toNat_eq ?_) hA
    have hx := h x.toNat x.isLt (hX _ ⟨h1, h2⟩)
    have hb := armMem_byte sm x.isLt
    rw [BitVec.ofNat_toNat] at hx hb
    exact hx.trans hb.symm
  rw [e, ← hd]
  unfold readDesc
  exact (toNat_ofNat_lt (readLE_lt (armMem sm) 8 (BitVec.ofNat 64 A))).symm

/-- `d & ADDR_MASK` is the table's or the page's address. -/
theorem desc_and {d : BitVec 64} {lo f h : Nat} (hd : d.toNat = lo + 2 ^ 12 * (f + 2 ^ 36 * h)) (hlo : lo < 2 ^ 12)
    (hf : f < 2 ^ 36) : d &&& BitVec.ofNat 64 0xfffffffff000 = BitVec.ofNat 64 (f * 4096) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ofNat_lt (show f * 4096 < 2 ^ 64 by omega)]
  show d.toNat &&& 281474976706560 = _
  rw [hd, desc_addr hlo hf, Nat.mul_comm]

theorem desc_bit {d : BitVec 64} {lo X : Nat} (hd : d.toNat = lo + 2 ^ 12 * X) (hlo : lo < 2 ^ 12)
    (h1 : Nat.testBit lo 0 = true) : bit d 0 = true := by
  rw [bit0, hd, testBit_split hlo, if_pos (by decide)]
  exact h1

theorem pageLo_bit (q : Perms) : Nat.testBit (bitsVal (pageLo q)) 0 = true := by
  obtain ⟨w, x⟩ := q
  cases w <;> cases x <;> rfl

theorem tlbi_congr {s1 s2 : State} (op : TlbiOp) (v : BitVec 64) (h1 : s1.sys = s2.sys) (h2 : s1.tlb = s2.tlb) :
    (tlbi op v s1).tlb = (tlbi op v s2).tlb := by
  show filterL (tlbiKeep op (tlbiAsid s1 v) _) s1.tlb = filterL (tlbiKeep op (tlbiAsid s2 v) _) s2.tlb
  unfold tlbiAsid
  rw [h1, h2]

/-- An identity mapping still holds later in the run, for fewer writes. -/
theorem idAt_mono {r s : State} {W V : Nat → Prop} (hx : Arm64.Ctx r W s) (hs : ∀ x, V x → W x) {acc : AccType} {va : BitVec 64}
    (h : IdAt r W acc va) : IdAt s V acc va := fun u h1 h2 h3 h4 h5 hm =>
  h u (h1.trans hx.sctlr) (h2.trans hx.tcr) (h3.trans hx.ttbr0) (h4.trans hx.mair) (h5.trans hx.el) (agree_trans hm hx.mem hs)

theorem codeOk_mono {r s : State} {W V : Nat → Prop} (hx : Arm64.Ctx r W s) (hs : ∀ x, V x → W x) {B : Nat} {ws : List (BitVec 32)}
    (h : CodeOk r W B ws) : CodeOk s V B ws := by
  refine ⟨fun k hk => ?_, h.al, h.lt, fun x h1 h2 hv => h.nw x h1 h2 (hs x hv), fun k hk => idAt_mono hx hs (h.fetch k hk)⟩
  have hl := h.lt
  rw [← h.words k hk]
  exact readLE_of_agree hx.mem _ 4 (by omega) (fun x h1 h2 => h.nw x (by omega) (by omega))

section
variable {r : State} {W X : Nat → Prop} {y : XState} {S Q : Nat} {c : Mmu.Ctx} {σ : Sys} {s : State} {p : Nat} {P : Proc}
  {self : AddressSpace} {st : Mmu.St} {va : UInt64}

abbrev U (r : State) (W : Nat → Prop) (y : XState) (p : Pt) : XState → Prop := On r W y unmapB addressSpaceUnmapCode p

/-- Memory with `x30` and `x19` saved. -/
def mA (y : XState) (S : Nat) : Mm :=
  writeLE (writeLE y.core.mem (BitVec.ofNat 64 (S - 16)) (y.core.rX 30).toNat 8) (BitVec.ofNat 64 (S - 16 + 8))
    (y.core.rX 19).toNat 8

theorem sp_sub (S k : Nat) (h : k ≤ S) (hS : S ≤ 2 ^ 64) (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 S - BitVec.ofNat 64 k = BitVec.ofNat 64 (S - k) := by
  have e : BitVec.ofNat 64 S = BitVec.ofNat 64 (S - k) + BitVec.ofNat 64 k := by
    rw [ofNat_add_ofNat, Nat.sub_add_cancel h]
  rw [e, BitVec.add_sub_cancel]

theorem uown_pool (S Q x : Nat) (h1 : poolAddr ≤ x) (h2 : x < poolAddr + 0x4030) : UOwn S Q x := Or.inl ⟨h1, h2⟩
theorem uown_sp (S Q x : Nat) (h1 : S - 64 ≤ x) (h2 : x < S) : UOwn S Q x := Or.inr (Or.inl ⟨h1, h2⟩)
theorem uown_q (S Q x : Nat) (h1 : Q ≤ x) (h2 : x < Q + 24) : UOwn S Q x := Or.inr (Or.inr ⟨h1, h2⟩)

theorem self_out {m : Mm} (h : SelfAt m Q self) (hQ : Q + 24 ≤ 2 ^ 64) (A v n : Nat) (hA : A + n ≤ 2 ^ 64)
    (hd : Q + 24 ≤ A ∨ A + n ≤ Q) : SelfAt (writeLE m (BitVec.ofNat 64 A) v n) Q self :=
  ⟨(readLE_writeLE_disj m A v n Q 8 hA (by omega) (by omega)).trans h.l1,
    (readLE_writeLE_disj m A v n (Q + 8) 8 hA (by omega) (by omega)).trans h.pages,
    (readLE_writeLE_disj m A v n (Q + 16) 1 hA (by omega) (by omega)).trans h.asid⟩

theorem pool_out {m : Mm} {q : Frame.Pool} (h : PoolAt m poolAddr q) (A v n : Nat) (hA : A + n ≤ 2 ^ 64)
    (hd : A + n ≤ poolAddr ∨ poolAddr + 0x4030 ≤ A) : PoolAt (writeLE m (BitVec.ofNat 64 A) v n) poolAddr q :=
  ⟨(readLE_writeLE_disj m A v n poolAddr 1 hA (by decide) (by omega)).trans h.lock,
    fields_out h.fields pool_lt A v n hA (by omega)⟩

theorem self_mA (h : UmPre r W X y S Q c σ s p P self st va) : SelfAt (mA y S) Q self := by
  have h1 := h.s_ge
  have h2 := h.s_lt
  have h3 := h.q_sp
  exact self_out (self_out h.self_at h.q_lt (S - 16) _ 8 (by omega) (by omega)) h.q_lt (S - 16 + 8) _ 8 (by omega) (by omega)

theorem pool_mA (h : UmPre r W X y S Q c σ s p P self st va) : PoolAt (mA y S) poolAddr st.POOL := by
  have h1 := h.s_ge
  have h2 := h.s_lt
  have h3 := h.dj
  exact pool_out (pool_out h.pool (S - 16) _ 8 (by omega) (by omega)) (S - 16 + 8) _ 8 (by omega) (by omega)

theorem ram_mA (h : UmPre r W X y S Q c σ s p P self st va) : RamAt X (mA y S) st.mem := by
  have h1 := h.s_ge
  have h2 := h.s_lt
  exact ram_own (ram_own h.ram (S - 16) _ 8 (by omega) (fun x hx => h.own_x x (uown_sp S Q x (by omega) (by omega))))
    (S - 16 + 8) _ 8 (by omega) (fun x hx => h.own_x x (uown_sp S Q x (by omega) (by omega)))

theorem saved_mA (h : UmPre r W X y S Q c σ s p P self st va) :
    readLE (mA y S) (BitVec.ofNat 64 (S - 16)) 8 = (y.core.rX 30).toNat ∧
      readLE (mA y S) (BitVec.ofNat 64 (S - 16 + 8)) 8 = (y.core.rX 19).toNat := by
  have h1 := h.s_ge
  have h2 := h.s_lt
  constructor
  · refine slot_out ?_ (by omega) (S - 16 + 8) _ 8 (by omega) (by omega)
    rw [readLE_writeLE_same _ _ _ _ (by decide)]
    exact Nat.mod_eq_of_lt (y.core.rX 30).isLt
  · unfold mA
    rw [readLE_writeLE_same _ _ _ _ (by decide)]
    exact Nat.mod_eq_of_lt (y.core.rX 19).isLt

/-- An entry of a table of the address space, read while memory is `m`. -/
theorem rd_tab (h : UmPre r W X y S Q c σ s p P self st va) {m : Mm} (hm : RamAt X m st.mem) {F i : Nat}
    (hF : (σ.owner F).belongs p = true) (hlt : F < 2 ^ 36) (hi : i < 512) {d : BitVec 64}
    (hd : readDesc (armMem st.mem) (BitVec.ofNat 64 (F * 4096 + i * 8)) = d) :
    readLE m (BitVec.ofNat 64 (F * 4096 + i * 8)) 8 = d.toNat :=
  rd_desc hm (by omega) (fun x hx => h.tab_x F hF x ⟨by omega, by omega⟩) hd

/-! ## The walk -/

/-- The flags of `cmp x8, #0x100`. -/
def fW (va : UInt64) : BitVec.Nzcv := (BitVec.adc (BitVec.ofNat 64 (va.toNat / 2 ^ 30)) (~~~(BitVec.ofNat 64 256)) true).2

theorem fW_z (va : UInt64) : (fW va).z = decide (InWin va.toNat) := by
  unfold fW
  rw [BitVec.adc_sub_z]
  have hv : va.toNat < 2 ^ 64 := va.toBitVec.isLt
  apply Nat.decide_eq_decide
  unfold InWin
  constructor
  · intro e
    have e2 := congrArg BitVec.toNat e
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide)] at e2
    omega
  · intro e
    rw [show va.toNat / 2 ^ 30 = 256 by omega]

def gW (va : UInt64) : List (Nat × BitVec 64) := [(8, BitVec.ofNat 64 (va.toNat / 2 ^ 30))]

/-- Words 0-3: the prologue and the window test. -/
theorem um_4 (h : UmPre r W X y S Q c σ s p P self st va) :
    Rn 4 y (U r W y ⟨4, mA y S, gW va, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) := by
  have h1 := h.s_ge
  have h2 := h.s_lt
  have h3 := h.s_al
  have s0 := rn_zero (on_start0 h.at0.code h.at0.ctx 0 h.at0.pc h.at0.el h.at0.spsel h.at0.il)
  have s1 : Rn 1 y (U r W y ⟨1, y.core.mem, [], BitVec.ofNat 64 (S - 48), y.core.nzcv, y.core.excl, false⟩) :=
    rn_step s0 (fun z hz => on_sp hz (by decide) 0xd100c3ff rfl (.ADD_SUB_IMM true true false 31 31 (BitVec.ofNat 64 48)) rfl rfl
      (BitVec.ofNat 64 (S - 48)) (fun s K => by
        have e : s.SP_EL1 = BitVec.ofNat 64 S := K.sp.trans h.sp
        rw [exec_subSP (translate s) s _ K.el K.spsel, e, sp_sub S 48 (by omega) h2 (by decide)]))
  have s2 : Rn 2 y (U r W y ⟨2, mA y S, [], BitVec.ofNat 64 (S - 48), y.core.nzcv, y.core.excl, false⟩) :=
    rn_step s1 (fun z hz => on_stpSp hz (by decide) 0xa9024ffe rfl 30 19 (BitVec.ofNat 64 32) rfl rfl (S - 16) (by omega)
      (by
        show BitVec.ofNat 64 (S - 48) + BitVec.ofNat 64 32 = _
        rw [ofNat_add_ofNat, show S - 48 + 32 = S - 16 by omega]) (by omega)
      (fun x hx => h.own_w x (uown_sp S Q x (by omega) (by omega))) (h.own_wr _ (uown_sp S Q _ (by omega) (by omega)))
      (h.own_wr _ (uown_sp S Q _ (by omega) (by omega))))
  have s3 : Rn 3 y (U r W y ⟨3, mA y S, gW va, BitVec.ofNat 64 (S - 48), y.core.nzcv, y.core.excl, false⟩) :=
    rn_step s2 (fun z hz => on_wr hz (by decide) 0xd35efc28 rfl
      (.BITFIELD true true false 8 1 30 63 (2 ^ 64 - 1) (2 ^ (64 - 30) - 1)) rfl rfl 8 (by decide)
      (BitVec.ofNat 64 (va.toNat / 2 ^ 30)) (fun s K => by
        have e : s.rX 1 = va.toBitVec := (K.x 1).trans h.x1
        rw [exec_lsr (translate s) s 8 1 30 (by decide), e]
        rfl))
  exact rn_step s3 (fun z hz => on_fl hz (by decide) 0xf104011f rfl (.ADD_SUB_IMM true true true 31 8 (BitVec.ofNat 64 256)) rfl rfl
    (fW va) (fun s K => by
      have e : s.rX 8 = BitVec.ofNat 64 (va.toNat / 2 ^ 30) := K.x 8
      rw [exec_cmpImm (translate s) s 8 _ (by decide), e]
      rfl))

/-- Registers at word 12: `x8` the L2 entry. -/
def g12 (P : Proc) (self : AddressSpace) (va : UInt64) : List (Nat × BitVec 64) :=
  (8, l2DescOf (P.l3 (vaJ va.toNat))) :: (8, BitVec.ofNat 64 (P.l2 * 4096 + vaJ va.toNat * 8)) ::
    (8, BitVec.ofNat 64 (P.l2 * 4096)) :: (8, userL1Desc P.l2) :: (9, BitVec.ofNat 64 (8 * vaJ va.toNat)) ::
    (9, BitVec.ofNat 64 (va.toNat / 2 ^ 18)) :: (8, self.l1.toBitVec) :: gW va

/-- Words 4-11: the L1 and L2 entries read. -/
theorem um_12 (h : UmPre r W X y S Q c σ s p P self st va) (hw : InWin va.toNat) :
    Rn 12 y (U r W y ⟨12, mA y S, g12 P self va, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) := by
  have ok := h.rel.good.inv.procs p P h.handle.live
  have hsm := h.rel.good.smem p P h.handle.live
  rw [h.rel.mem] at hsm
  have hq := h.q_lt
  have hqa := h.q_al
  have hl1 : self.l1.toBitVec = BitVec.ofNat 64 (P.l1 * 4096) := by
    rw [← h.handle.l1]
    exact (BitVec.ofNat_toNat self.l1.toBitVec).symm
  have b1 : (σ.owner P.l1).belongs p = true := by rw [ok.l1_own]; exact belongs_self_l1 p
  have b2 : (σ.owner P.l2).belongs p = true := by rw [ok.l2_own]; exact belongs_self_l2 p
  have l1lt := ok.l1_lt
  have l2lt := ok.l2_lt
  have hj := vaJ_lt va.toNat
  have hu : PtOs.USER_L1_INDEX = 256 := rfl
  have s1 : Rn 5 y (U r W y ⟨5, mA y S, gW va, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step (um_4 h) (fun z hz => on_bn hz (by decide) 0x54000421 rfl 1 (BitVec.ofNat 64 132) rfl rfl (fun s e _ => by
      show (!s.PSTATE.Z) = false
      rw [e]
      exact congrArg (fun b => !b) ((fW_z va).trans (decide_eq_true hw))))
  have s2 : Rn 6 y (U r W y ⟨6, mA y S, (8, self.l1.toBitVec) :: gW va, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step s1 (fun z hz => on_ldr hz (by decide) 0xf9400008 rfl 8 0 (by decide) (by decide) (BitVec.ofNat 64 0) rfl rfl Q (by omega)
      ((BitVec.add_zero _).trans h.x0) hqa (h.own_rd _ (uown_q S Q _ (by omega) (by omega))) self.l1 (self_mA h).l1)
  have s3 : Rn 7 y (U r W y ⟨7, mA y S, (9, BitVec.ofNat 64 (va.toNat / 2 ^ 18)) :: (8, self.l1.toBitVec) :: gW va,
      BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step s2 (fun z hz => on_wr hz (by decide) 0xd352fc29 rfl
      (.BITFIELD true true false 9 1 18 63 (2 ^ 64 - 1) (2 ^ (64 - 18) - 1)) rfl rfl 9 (by decide)
      (BitVec.ofNat 64 (va.toNat / 2 ^ 18)) (fun s K => by
        have e : s.rX 1 = va.toBitVec := (K.x 1).trans h.x1
        rw [exec_lsr (translate s) s 9 1 18 (by decide), e]
        rfl))
  have hv : va.toNat < 2 ^ 64 := va.toBitVec.isLt
  have s4 : Rn 8 y (U r W y ⟨8, mA y S, (9, BitVec.ofNat 64 (8 * vaJ va.toNat)) :: (9, BitVec.ofNat 64 (va.toNat / 2 ^ 18)) ::
      (8, self.l1.toBitVec) :: gW va, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step s3 (fun z hz => on_wr hz (by decide) 0x927d2129 rfl (.LOGICAL_IMM true .AND false 9 9 (BitVec.ofNat 64 0xff8)) rfl rfl 9
      (by decide) (BitVec.ofNat 64 (8 * vaJ va.toNat)) (fun s K => by
        have e : s.rX 9 = BitVec.ofNat 64 (va.toNat / 2 ^ 18) := K.x 9
        have e2 : BitVec.ofNat 64 (va.toNat / 2 ^ 18) &&& BitVec.ofNat 64 0xff8 = BitVec.ofNat 64 (8 * vaJ va.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, toNat_ofNat_lt (show va.toNat / 2 ^ 18 < 2 ^ 64 by omega), toNat_ofNat_lt (by decide),
            toNat_ofNat_lt (show 8 * vaJ va.toNat < 2 ^ 64 by omega)]
          exact l2off va.toNat hw
        rw [exec_andImm (translate s) s 9 9 _ (by decide), e, e2]))
  have hu1 := userL1Desc_toNat l2lt
  have s5 : Rn 9 y (U r W y ⟨9, mA y S, (8, userL1Desc P.l2) :: (9, BitVec.ofNat 64 (8 * vaJ va.toNat)) ::
      (9, BitVec.ofNat 64 (va.toNat / 2 ^ 18)) :: (8, self.l1.toBitVec) :: gW va, BitVec.ofNat 64 (S - 48), fW va, y.core.excl,
      false⟩) :=
    rn_step s4 (fun z hz => on_ldr hz (by decide) 0xf9440108 rfl 8 8 (by decide) (by decide) (BitVec.ofNat 64 0x800) rfl rfl
      (P.l1 * 4096 + 256 * 8) (by omega) (by
        show self.l1.toBitVec + BitVec.ofNat 64 0x800 = _
        rw [hl1, ofNat_add_ofNat]) (by omega) (h.tab_rd _ b1 256 (by decide)) ⟨userL1Desc P.l2⟩
      (rd_tab h (ram_mA h) b1 l1lt (by decide) hsm.l1_user))
  have s6 : Rn 10 y (U r W y ⟨10, mA y S, (8, BitVec.ofNat 64 (P.l2 * 4096)) :: (8, userL1Desc P.l2) ::
      (9, BitVec.ofNat 64 (8 * vaJ va.toNat)) :: (9, BitVec.ofNat 64 (va.toNat / 2 ^ 18)) :: (8, self.l1.toBitVec) :: gW va,
      BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step s5 (fun z hz => on_wr hz (by decide) 0x92748d08 rfl (.LOGICAL_IMM true .AND false 8 8 (BitVec.ofNat 64 0xfffffffff000))
      rfl rfl 8 (by decide) (BitVec.ofNat 64 (P.l2 * 4096)) (fun s K => by
        have e : s.rX 8 = userL1Desc P.l2 := K.x 8
        rw [exec_andImm (translate s) s 8 8 _ (by decide), e, desc_and hu1 (by decide) l2lt]))
  have s7 : Rn 11 y (U r W y ⟨11, mA y S, (8, BitVec.ofNat 64 (P.l2 * 4096 + vaJ va.toNat * 8)) :: (8, BitVec.ofNat 64 (P.l2 * 4096)) ::
      (8, userL1Desc P.l2) :: (9, BitVec.ofNat 64 (8 * vaJ va.toNat)) :: (9, BitVec.ofNat 64 (va.toNat / 2 ^ 18)) ::
      (8, self.l1.toBitVec) :: gW va, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step s6 (fun z hz => on_wr hz (by decide) 0xaa090108 rfl (.LOGICAL_SHIFT true .ORR false false 8 8 9 .LSL 0) rfl rfl 8
      (by decide) (BitVec.ofNat 64 (P.l2 * 4096 + vaJ va.toNat * 8)) (fun s K => by
        have e8 : s.rX 8 = BitVec.ofNat 64 (P.l2 * 4096) := K.x 8
        have e9 : s.rX 9 = BitVec.ofNat 64 (8 * vaJ va.toNat) := K.x 9
        have e2 : BitVec.ofNat 64 (P.l2 * 4096) ||| BitVec.ofNat 64 (8 * vaJ va.toNat) =
            BitVec.ofNat 64 (P.l2 * 4096 + vaJ va.toNat * 8) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_or, toNat_ofNat_lt (show P.l2 * 4096 < 2 ^ 64 by omega),
            toNat_ofNat_lt (show 8 * vaJ va.toNat < 2 ^ 64 by omega),
            toNat_ofNat_lt (show P.l2 * 4096 + vaJ va.toNat * 8 < 2 ^ 64 by omega), or_table _ _ (by omega), Nat.mul_comm 8]
        rw [exec_orrLsl, e8, e9, shiftW_0, e2]))
  exact rn_step s7 (fun z hz => on_ldr hz (by decide) 0xf9400108 rfl 8 8 (by decide) (by decide) (BitVec.ofNat 64 0) rfl rfl
    (P.l2 * 4096 + vaJ va.toNat * 8) (by omega) (BitVec.add_zero _) (by omega) (h.tab_rd _ b2 _ hj)
    ⟨l2DescOf (P.l3 (vaJ va.toNat))⟩ (rd_tab h (ram_mA h) b2 l2lt hj (hsm.l2 _ hj)))

/-- Registers at word 18: `x9` the L3 entry, `x10` table `t`. -/
def g18 (P : Proc) (self : AddressSpace) (va : UInt64) (t : Nat) : List (Nat × BitVec 64) :=
  (9, pteOf (P.pages (vaJ va.toNat) (vaK va.toNat))) :: (9, BitVec.ofNat 64 (slotA t va.toNat)) :: (9, BitVec.ofNat 64 (t * 4096)) ::
    (8, BitVec.ofNat 64 (va.toNat / 2 ^ 12)) :: (10, BitVec.ofNat 64 (t * 4096)) :: g12 P self va

/-- Words 12-17: the L3 entry read, when there is a table. -/
theorem um_18 (h : UmPre r W X y S Q c σ s p P self st va) (hw : InWin va.toNat) {t : Nat} (ht : P.l3 (vaJ va.toNat) = .some t) :
    Rn 18 y (U r W y ⟨18, mA y S, g18 P self va t, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) := by
  have ok := h.rel.good.inv.procs p P h.handle.live
  have hsm := h.rel.good.smem p P h.handle.live
  rw [h.rel.mem] at hsm
  have tlt := ok.l3_lt _ _ ht
  have b3 : (σ.owner t).belongs p = true := by rw [ok.l3_own _ _ ht]; exact belongs_self_l3 p _
  have hk := vaK_lt va.toNat
  have hv : va.toNat < 2 ^ 64 := va.toBitVec.isLt
  have hd := l3TableDesc_toNat tlt
  have hkv : va.toNat / 2 ^ 12 % 512 = vaK va.toNat := by
    unfold InWin at hw
    unfold vaK
    omega
  have s1 : Rn 13 y (U r W y ⟨13, mA y S, g12 P self va, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step (um_12 h hw) (fun z hz => on_nx hz (by decide) 0x36000328 rfl (.TBZ 0 false 8 (BitVec.ofNat 64 100)) rfl rfl
      (fun s K => exec_tbz_set (translate s) s 8 _ (by
        have e : s.rX 8 = l2DescOf (P.l3 (vaJ va.toNat)) := K.x 8
        rw [e, ht]
        exact desc_bit hd (by decide) rfl)))
  have s2 : Rn 14 y (U r W y ⟨14, mA y S, (10, BitVec.ofNat 64 (t * 4096)) :: g12 P self va, BitVec.ofNat 64 (S - 48), fW va,
      y.core.excl, false⟩) :=
    rn_step s1 (fun z hz => on_wr hz (by decide) 0x92748d0a rfl (.LOGICAL_IMM true .AND false 10 8 (BitVec.ofNat 64 0xfffffffff000))
      rfl rfl 10 (by decide) (BitVec.ofNat 64 (t * 4096)) (fun s K => by
        have e : s.rX 8 = l2DescOf (P.l3 (vaJ va.toNat)) := K.x 8
        rw [exec_andImm (translate s) s 10 8 _ (by decide), e, ht, l2DescOf_some, desc_and hd (by decide) tlt]))
  have s3 : Rn 15 y (U r W y ⟨15, mA y S, (8, BitVec.ofNat 64 (va.toNat / 2 ^ 12)) :: (10, BitVec.ofNat 64 (t * 4096)) ::
      g12 P self va, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step s2 (fun z hz => on_wr hz (by decide) 0xd34cfc28 rfl
      (.BITFIELD true true false 8 1 12 63 (2 ^ 64 - 1) (2 ^ (64 - 12) - 1)) rfl rfl 8 (by decide)
      (BitVec.ofNat 64 (va.toNat / 2 ^ 12)) (fun s K => by
        have e : s.rX 1 = va.toBitVec := (K.x 1).trans h.x1
        rw [exec_lsr (translate s) s 8 1 12 (by decide), e]
        rfl))
  have s4 : Rn 16 y (U r W y ⟨16, mA y S, (9, BitVec.ofNat 64 (t * 4096)) :: (8, BitVec.ofNat 64 (va.toNat / 2 ^ 12)) ::
      (10, BitVec.ofNat 64 (t * 4096)) :: g12 P self va, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step s3 (fun z hz => on_wr hz (by decide) 0xaa0a03e9 rfl (.LOGICAL_SHIFT true .ORR false false 9 31 10 .LSL 0) rfl rfl 9
      (by decide) (BitVec.ofNat 64 (t * 4096)) (fun s K => by
        have e : s.rX 10 = BitVec.ofNat 64 (t * 4096) := K.x 10
        rw [exec_movReg, e]))
  have s5 : Rn 17 y (U r W y ⟨17, mA y S, (9, BitVec.ofNat 64 (slotA t va.toNat)) :: (9, BitVec.ofNat 64 (t * 4096)) ::
      (8, BitVec.ofNat 64 (va.toNat / 2 ^ 12)) :: (10, BitVec.ofNat 64 (t * 4096)) :: g12 P self va, BitVec.ofNat 64 (S - 48), fW va,
      y.core.excl, false⟩) :=
    rn_step s4 (fun z hz => on_wr hz (by decide) 0xb37d2109 rfl (.BITFIELD true false false 9 8 61 8 0xff8 0xfff) rfl rfl 9
      (by decide) (BitVec.ofNat 64 (slotA t va.toNat)) (fun s K => by
        have e9 : s.rX 9 = BitVec.ofNat 64 (t * 4096) := K.x 9
        have e8 : s.rX 8 = BitVec.ofNat 64 (va.toNat / 2 ^ 12) := K.x 8
        rw [exec_bfi (translate s) s 9 8 t (va.toNat / 2 ^ 12) (by rw [e9, toNat_ofNat_lt (by omega)])
          (by rw [e8, toNat_ofNat_lt (by omega)]) tlt (by omega), hkv, Nat.mul_comm 8]
        rfl))
  exact rn_step s5 (fun z hz => on_ldr hz (by decide) 0xf9400129 rfl 9 9 (by decide) (by decide) (BitVec.ofNat 64 0) rfl rfl
    (t * 4096 + vaK va.toNat * 8) (by omega) (BitVec.add_zero _) (by omega) (h.tab_rd _ b3 _ hk)
    ⟨pteOf (P.pages (vaJ va.toNat) (vaK va.toNat))⟩ (rd_tab h (ram_mA h) b3 tlt hk (hsm.l3 _ t ht _ hk)))

/-! ## The epilogue -/

/-- Words 37-39, from a run started in `yb`: `x30`, `x19` and `SP` restored. -/
theorem um_tail (h : UmPre r W X y S Q c σ s p P self st va) {yb : XState} {n : Nat} {m : Mm} {g : List (Nat × BitVec 64)}
    {f : BitVec.Nzcv} {e : Option (BitVec 64 × Nat)}
    (hr : Rn n yb (U r W yb ⟨37, m, g, BitVec.ofNat 64 (S - 48), f, e, false⟩))
    (h30 : readLE m (BitVec.ofNat 64 (S - 16)) 8 = (y.core.rX 30).toNat)
    (h19 : readLE m (BitVec.ofNat 64 (S - 16 + 8)) 8 = (y.core.rX 19).toNat)
    (hg : ∀ i, i ≠ 0 → (i < 8 ∨ 13 < i) → i ≠ 19 → i ≠ 30 → look yb.core g i = y.core.rX i)
    (e1 : yb.core.SP_EL0 = y.core.SP_EL0) (e2 : yb.core.sys = y.core.sys) (e3 : yb.core.PSTATE.EL = y.core.PSTATE.EL)
    (e4 : yb.core.PSTATE.SPSel = y.core.PSTATE.SPSel) (e5 : yb.core.PSTATE.IL = y.core.PSTATE.IL)
    (e6 : yb.core.PSTATE.D = y.core.PSTATE.D ∧ yb.core.PSTATE.A = y.core.PSTATE.A ∧ yb.core.PSTATE.I = y.core.PSTATE.I ∧
      yb.core.PSTATE.F = y.core.PSTATE.F) (e7 : yb.V = y.V) :
    ∃ z, xrun (n + 3) yb = .normal z ∧ UmOut y z ∧ z.core.mem = m ∧ z.core.tlb = yb.core.tlb ∧ Arm64.Ctx r W z.core := by
  have h1 := h.s_ge
  have h2 := h.s_lt
  have h3 := h.s_al
  have s1 : Rn (n + 1) yb (U r W yb ⟨38, m, (19, y.core.rX 19) :: (30, y.core.rX 30) :: g, BitVec.ofNat 64 (S - 48), f, e, false⟩) :=
    rn_step hr (fun z hz => on_ldpSp hz (by decide) 0xa9424ffe rfl 30 19 (by decide) (by decide) (BitVec.ofNat 64 32) rfl rfl (S - 16)
      (by omega) (by
        show BitVec.ofNat 64 (S - 48) + BitVec.ofNat 64 32 = _
        rw [ofNat_add_ofNat, show S - 48 + 32 = S - 16 by omega]) (by omega)
      (h.own_rd _ (uown_sp S Q _ (by omega) (by omega))) (h.own_rd _ (uown_sp S Q _ (by omega) (by omega))) _ _ h30 h19)
  have s2 : Rn (n + 2) yb (U r W yb ⟨39, m, (19, y.core.rX 19) :: (30, y.core.rX 30) :: g, BitVec.ofNat 64 S, f, e, false⟩) :=
    rn_step s1 (fun z hz => on_sp hz (by decide) 0x9100c3ff rfl (.ADD_SUB_IMM true false false 31 31 (BitVec.ofNat 64 48)) rfl rfl
      (BitVec.ofNat 64 S) (fun s K => by
        have e : s.SP_EL1 = BitVec.ofNat 64 (S - 48) := K.sp
        rw [exec_addSP (translate s) s _ K.el K.spsel, e, ofNat_add_ofNat, show S - 48 + 48 = S by omega]))
  obtain ⟨z, hz, hp⟩ := s2
  obtain ⟨z', hs, hsm, hx, hpc, htlb⟩ := st_ret hp (by decide) 0xd65f03c0 rfl rfl rfl
  refine ⟨z', xrun_comp1 hz hs, ⟨hpc.trans (hp.x 30), fun i h0 hi => ?_, (hsm.sp.trans hp.sp).trans h.sp.symm,
    (hsm.sp0.trans hp.sp0).trans e1, (hsm.sys.trans hp.sys).trans e2, ?_, ?_, ?_, ?_, (hsm.V.trans hp.V).trans e7⟩,
    hsm.mem.trans hp.mem, htlb.trans hp.tlb, same_ctx hsm hp.ctx⟩
  · refine (hx i).trans ((hp.x i).trans ?_)
    show (if i = 19 then y.core.rX 19 else if i = 30 then y.core.rX 30 else look yb.core g i) = _
    by_cases a1 : i = 19
    · rw [if_pos a1, a1]
    · rw [if_neg a1]
      by_cases a2 : i = 30
      · rw [if_pos a2, a2]
      · rw [if_neg a2]
        exact hg i h0 hi a1 a2
  · rw [hsm.ps]
    exact hp.el.trans h.at0.el.symm
  · rw [hsm.ps]
    exact hp.spsel.trans h.at0.spsel.symm
  · rw [hsm.ps]
    exact hp.il.trans h.at0.il.symm
  · obtain ⟨d1, d2, d3, d4⟩ := hp.da rfl
    obtain ⟨c1, c2, c3, c4⟩ := e6
    rw [hsm.ps]
    exact ⟨d1.trans c1, d2.trans c2, d3.trans c3, d4.trans c4⟩

theorem small_look (y : State) (g : List (Nat × BitVec 64)) (hg : small g = true) :
    ∀ i, i ≠ 0 → (i < 8 ∨ 13 < i) → i ≠ 19 → i ≠ 30 → look y g i = y.rX i := fun i h0 hi _ _ => look_small y g hg i h0 hi

/-- The state `z1` where `unmap` calls `try_free_frame`: the descriptor is
cleared and the TLB as at the return, and the pool still holds the frame. -/
structure Flushed (z1 z : XState) (st : Mmu.St) (t : Nat) (va : UInt64) : Prop where
  pc : z1.core.PC = BitVec.ofNat 64 tryFree
  tlb : z1.core.tlb = z.core.tlb
  pool : PoolAt z1.core.mem poolAddr st.POOL
  slot : readLE z1.core.mem (BitVec.ofNat 64 (slotA t va.toNat)) 8 = 0

/-- What the call leaves, tied to the translation. -/
def UmAgrees (r : State) (W X : Nat → Prop) (y : XState) (Q : Nat) (P : Proc) (st : Mmu.St) (va : UInt64) (b : Bool)
    (self' : AddressSpace) (st' : Mmu.St) : Prop :=
  ∃ n z ins, n ≤ 87 ∧ xrun n y = .normal z ∧ UmOut y z ∧ SelfAt z.core.mem Q self' ∧ PoolAt z.core.mem poolAddr st'.POOL ∧
    RamAt X z.core.mem st'.mem ∧ Arm64.Ctx r W z.core ∧ st'.asm = st.asm ++ ins ∧
    z.core.tlb = (Rust.Arm.run ins y.core).tlb ∧
    (b = true → ∃ k z1 t, k < n ∧ xrun k y = .normal z1 ∧ P.l3 (vaJ va.toNat) = .some t ∧ Flushed z1 z st t va)

/-- Nothing to unmap: from word 37 with only the prologue's stores. -/
theorem um_none (h : UmPre r W X y S Q c σ s p P self st va) {n : Nat} {g : List (Nat × BitVec 64)} {f : BitVec.Nzcv} (hn : n ≤ 84)
    (hr : Rn n y (U r W y ⟨37, mA y S, g, BitVec.ofNat 64 (S - 48), f, y.core.excl, false⟩)) (hg : small g = true) :
    UmAgrees r W X y Q P st va false self st := by
  obtain ⟨z, hz, ho, hm, ht, hc⟩ := um_tail h hr (saved_mA h).1 (saved_mA h).2 (small_look y.core g hg) rfl rfl rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩ rfl
  refine ⟨n + 3, z, [], by omega, hz, ho, ?_, ?_, ?_, hc, (List.append_nil _).symm, ht, fun e => by cases e⟩
  · rw [hm]; exact self_mA h
  · rw [hm]; exact pool_mA h
  · rw [hm]; exact ram_mA h

theorem um_nowin (h : UmPre r W X y S Q c σ s p P self st va) (hw : ¬InWin va.toNat) : UmAgrees r W X y Q P st va false self st :=
  um_none h (n := 5) (g := gW va) (by decide) (rn_step (um_4 h) (fun z hz => on_bt hz (by decide) 0x54000421 rfl 1
    (BitVec.ofNat 64 132) rfl rfl 37 (by decide) (fun s e _ => by
      show (!s.PSTATE.Z) = true
      rw [e]
      exact congrArg (fun b => !b) ((fW_z va).trans (decide_eq_false hw))))) rfl

theorem um_nol3 (h : UmPre r W X y S Q c σ s p P self st va) (hw : InWin va.toNat) (hn : P.l3 (vaJ va.toNat) = .none) :
    UmAgrees r W X y Q P st va false self st :=
  um_none h (n := 13) (g := g12 P self va) (by decide) (rn_step (um_12 h hw) (fun z hz => on_jp hz (by decide) 0x36000328 rfl
    (.TBZ 0 false 8 (BitVec.ofNat 64 100)) rfl rfl (BitVec.ofNat 64 100) 37 (by decide)
    (fun s K => exec_tbz_clear (translate s) s 8 _ (by
      have e : s.rX 8 = l2DescOf (P.l3 (vaJ va.toNat)) := K.x 8
      rw [e, hn]
      rfl)))) rfl

theorem um_nopage (h : UmPre r W X y S Q c σ s p P self st va) (hw : InWin va.toNat) {t : Nat} (ht : P.l3 (vaJ va.toNat) = .some t)
    (hn : P.pages (vaJ va.toNat) (vaK va.toNat) = .none) : UmAgrees r W X y Q P st va false self st :=
  um_none h (n := 19) (g := g18 P self va t) (by decide) (rn_step (um_18 h hw ht) (fun z hz => on_jp hz (by decide) 0x36000269 rfl
    (.TBZ 0 false 9 (BitVec.ofNat 64 76)) rfl rfl (BitVec.ofNat 64 76) 37 (by decide)
    (fun s K => exec_tbz_clear (translate s) s 9 _ (by
      have e : s.rX 9 = pteOf (P.pages (vaJ va.toNat) (vaK va.toNat)) := K.x 9
      rw [e, hn]
      rfl)))) rfl

/-! ## A mapped page: cleared, then flushed -/

/-- Memory with the descriptor cleared. -/
def mB (y : XState) (S t : Nat) (va : UInt64) : Mm := writeLE (mA y S) (BitVec.ofNat 64 (slotA t va.toNat)) 0 8

def gU (P : Proc) (self : AddressSpace) (va : UInt64) (Q t f : Nat) : List (Nat × BitVec 64) :=
  (8, tlbiVal self.asid.toNat (pageNum (vaJ va.toNat) (vaK va.toNat))) :: (0, BitVec.ofNat 64 (f * 4096)) ::
    (10, BitVec.ofNat 64 self.asid.toNat) :: (19, BitVec.ofNat 64 Q) :: (11, BitVec.ofNat 64 (vaK va.toNat)) :: g18 P self va t

/-- Words 18-25: the descriptor cleared, the frame and the flush operand ready. -/
theorem um_26 (h : UmPre r W X y S Q c σ s p P self st va) (hw : InWin va.toNat) {t f : Nat} {q : Perms}
    (ht : P.l3 (vaJ va.toNat) = .some t) (hf : P.pages (vaJ va.toNat) (vaK va.toNat) = .some (f, q)) :
    Rn 26 y (U r W y ⟨26, mB y S t va, gU P self va Q t f, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) := by
  have ok := h.rel.good.inv.procs p P h.handle.live
  have tlt := ok.l3_lt _ _ ht
  have flt := ok.page_lt _ _ _ _ hf
  have b3 : (σ.owner t).belongs p = true := by rw [ok.l3_own _ _ ht]; exact belongs_self_l3 p _
  have hk := vaK_lt va.toNat
  have hq := h.q_lt
  have hv : va.toNat < 2 ^ 64 := va.toBitVec.isLt
  have hd := pageDesc_toNat q flt
  have ha := self.asid.toNat_lt
  have hkv : va.toNat / 2 ^ 12 % 512 = vaK va.toNat := by
    unfold InWin at hw
    unfold vaK
    omega
  have hpn : va.toNat / 2 ^ 12 = pageNum (vaJ va.toNat) (vaK va.toNat) := by
    unfold InWin at hw
    unfold pageNum vaJ vaK
    have hu : PtOs.USER_L1_INDEX = 256 := rfl
    rw [hu]
    omega
  have hsd : slotA t va.toNat + 8 ≤ Q ∨ Q + 24 ≤ slotA t va.toNat :=
    disj_of (fun x hx => h.tab_x t b3 x (by unfold slotA at hx; omega)) (fun x hx => h.own_x x (uown_q S Q x hx.1 hx.2)) (by decide)
      (by decide)
  have hsl : slotA t va.toNat = t * 4096 + vaK va.toNat * 8 := rfl
  have s1 : Rn 19 y (U r W y ⟨19, mA y S, g18 P self va t, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step (um_18 h hw ht) (fun z hz => on_nx hz (by decide) 0x36000269 rfl (.TBZ 0 false 9 (BitVec.ofNat 64 76)) rfl rfl
      (fun s K => exec_tbz_set (translate s) s 9 _ (by
        have e : s.rX 9 = pteOf (P.pages (vaJ va.toNat) (vaK va.toNat)) := K.x 9
        rw [e, hf]
        exact desc_bit hd (pageLo_lt q) (pageLo_bit q))))
  have s2 : Rn 20 y (U r W y ⟨20, mA y S, (11, BitVec.ofNat 64 (vaK va.toNat)) :: g18 P self va t, BitVec.ofNat 64 (S - 48), fW va,
      y.core.excl, false⟩) :=
    rn_step s1 (fun z hz => on_wr hz (by decide) 0xd34c502b rfl
      (.BITFIELD true true false 11 1 12 20 (rorN 64 (2 ^ 21 - 1) 12) 511) rfl dec_ubfx12 11 (by decide) (BitVec.ofNat 64 (vaK va.toNat))
      (fun s K => by
        have e : s.rX 1 = va.toBitVec := (K.x 1).trans h.x1
        rw [exec_ubfx12, e]
        show Res.ok (State.next (s.wX 11 (BitVec.ofNat 64 (va.toNat / 2 ^ 12 % 512)))) = _
        rw [hkv]))
  have s3 : Rn 21 y (U r W y ⟨21, mA y S, (19, BitVec.ofNat 64 Q) :: (11, BitVec.ofNat 64 (vaK va.toNat)) :: g18 P self va t,
      BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step s2 (fun z hz => on_wr hz (by decide) 0xaa0003f3 rfl (.LOGICAL_SHIFT true .ORR false false 19 31 0 .LSL 0) rfl rfl 19
      (by decide) (BitVec.ofNat 64 Q) (fun s K => by
        have e : s.rX 0 = BitVec.ofNat 64 Q := (K.x 0).trans h.x0
        rw [exec_movReg, e]))
  have s4 : Rn 22 y (U r W y ⟨22, mB y S t va, (19, BitVec.ofNat 64 Q) :: (11, BitVec.ofNat 64 (vaK va.toNat)) :: g18 P self va t,
      BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step s3 (fun z hz => on_st hz (by decide) 0xf82b795f rfl (.LDST .STORE 3 false 64 31 10 (.reg 11 .UXTX 3) false) rfl rfl
      (slotA t va.toNat) 0 8 (by omega) (h.slot t ht).1 (fun s K => by
        have e10 : s.rX 10 = BitVec.ofNat 64 (t * 4096) := K.x 10
        have e11 : s.rX 11 = BitVec.ofNat 64 (vaK va.toNat) := K.x 11
        rw [exec_strReg0 (translate s) s 10 11 (BitVec.ofNat 64 (slotA t va.toNat)) (by decide)
          (by rw [e10, e11, uxtx3 _ hk, ofNat_add_ofNat, hsl, Nat.mul_comm 8])
          (by rw [toNat_ofNat_lt (by omega)]; omega) (ctx_tr K.ctx (h.slot t ht).2)]))
  have hself : SelfAt (mB y S t va) Q self := self_out (self_mA h) hq _ 0 8 (by omega) (by omega)
  have s5 : Rn 23 y (U r W y ⟨23, mB y S t va, (10, BitVec.ofNat 64 self.asid.toNat) :: (19, BitVec.ofNat 64 Q) ::
      (11, BitVec.ofNat 64 (vaK va.toNat)) :: g18 P self va t, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step s4 (fun z hz => on_wr hz (by decide) 0x3940400a rfl
      (.LDST .LOAD 0 false 32 10 0 (.imm (BitVec.ofNat 64 16) false false) false) rfl rfl 10 (by decide)
      (BitVec.ofNat 64 self.asid.toNat) (fun s K => by
        have e : s.rX 0 = BitVec.ofNat 64 Q := (K.x 0).trans h.x0
        rw [exec_ldrb (translate s) s 10 0 _ (BitVec.ofNat 64 (Q + 16)) (by rw [rXSP_lt s 0 (by decide), e, ofNat_add_ofNat])
          (ctx_tr K.ctx (h.own_rd _ (uown_q S Q _ (by omega) (by omega)))), K.mem, hself.asid]))
  have s6 : Rn 24 y (U r W y ⟨24, mB y S t va, (0, BitVec.ofNat 64 (f * 4096)) :: (10, BitVec.ofNat 64 self.asid.toNat) ::
      (19, BitVec.ofNat 64 Q) :: (11, BitVec.ofNat 64 (vaK va.toNat)) :: g18 P self va t, BitVec.ofNat 64 (S - 48), fW va,
      y.core.excl, false⟩) :=
    rn_step s5 (fun z hz => on_wr hz (by decide) 0x92748d20 rfl (.LOGICAL_IMM true .AND false 0 9 (BitVec.ofNat 64 0xfffffffff000))
      rfl rfl 0 (by decide) (BitVec.ofNat 64 (f * 4096)) (fun s K => by
        have e : s.rX 9 = pteOf (P.pages (vaJ va.toNat) (vaK va.toNat)) := K.x 9
        rw [exec_andImm (translate s) s 0 9 _ (by decide), e, hf, pteOf_some, desc_and hd (pageLo_lt q) flt]))
  have s7 : Rn 25 y (U r W y ⟨25, mB y S t va, gU P self va Q t f, BitVec.ofNat 64 (S - 48), fW va, y.core.excl, false⟩) :=
    rn_step s6 (fun z hz => on_wr hz (by decide) 0xaa0ac108 rfl (.LOGICAL_SHIFT true .ORR false false 8 8 10 .LSL 48) rfl rfl 8
      (by decide) (tlbiVal self.asid.toNat (pageNum (vaJ va.toNat) (vaK va.toNat))) (fun s K => by
        have e8 : s.rX 8 = BitVec.ofNat 64 (va.toNat / 2 ^ 12) := K.x 8
        have e10 : s.rX 10 = BitVec.ofNat 64 self.asid.toNat := K.x 10
        have ha' : self.asid.toNat < 256 := ha
        have hvl : va.toNat / 2 ^ 12 < 2 ^ 48 := by
          unfold InWin at hw
          omega
        have e2 : BitVec.ofNat 64 (va.toNat / 2 ^ 12) ||| BitVec.ofNat 64 (self.asid.toNat * 2 ^ 48 % 2 ^ 64) =
            tlbiVal self.asid.toNat (pageNum (vaJ va.toNat) (vaK va.toNat)) := by
          unfold tlbiVal
          rw [← hpn, ← or_asid _ _ hvl ha']
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod,
            Nat.mod_eq_of_lt (show va.toNat / 2 ^ 12 < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (Nat.lor_lt_two_pow (show va.toNat / 2 ^ 12 < 2 ^ 64 by omega) (Nat.mod_lt _ (Nat.two_pow_pos 64)))]
        rw [exec_orrLsl, e8, e10, shiftW_lsl, toNat_ofNat_lt (show self.asid.toNat < 2 ^ 64 by omega), e2]))
  exact rn_step s7 (fun z hz => on_nx hz (by decide) 0xd5033a9f rfl .NOP rfl rfl (fun s _ => rfl))

/-! ## The call of `try_free_frame` -/

theorem run_comp {m n : Nat} {x y z : XState} (h1 : xrun m x = .normal y) (h2 : xrun n y = .normal z) :
    xrun (m + n) x = .normal z := by
  rw [xrun_add, h1]
  exact h2

/-- Memory at the call. -/
def mC (y : XState) (S t f : Nat) (va : UInt64) : Mm := writeLE (mB y S t va) (BitVec.ofNat 64 (S - 40)) (f * 4096) 8

/-- The state at the call: words 26-30 run, the TLB flushed. -/
structure AtCall (r : State) (W X : Nat → Prop) (y : XState) (S Q t f : Nat) (self : AddressSpace) (va : UInt64) (z : XState) : Prop where
  ctx : Arm64.Ctx r W z.core
  mem : z.core.mem = mC y S t f va
  sp : z.core.SP_EL1 = BitVec.ofNat 64 (S - 48)
  sp0 : z.core.SP_EL0 = y.core.SP_EL0
  sys : z.core.sys = y.core.sys
  el : z.core.PSTATE.EL = .EL1
  spsel : z.core.PSTATE.SPSel = true
  il : z.core.PSTATE.IL = false
  daif : z.core.PSTATE.D = y.core.PSTATE.D ∧ z.core.PSTATE.A = y.core.PSTATE.A ∧ z.core.PSTATE.I = y.core.PSTATE.I ∧
    z.core.PSTATE.F = y.core.PSTATE.F
  V : z.V = y.V
  pc : z.core.PC = BitVec.ofNat 64 tryFree
  x0 : z.core.rX 0 = BitVec.ofNat 64 (f * 4096)
  x30 : z.core.rX 30 = BitVec.ofNat 64 (unmapB + 4 * 31)
  x19 : z.core.rX 19 = BitVec.ofNat 64 Q
  x : ∀ i, i ≠ 0 → (i < 8 ∨ 13 < i) → i ≠ 19 → i ≠ 30 → z.core.rX i = y.core.rX i
  tlb : z.core.tlb = (tlbi .VAE1 (tlbiVal self.asid.toNat (pageNum (vaJ va.toNat) (vaK va.toNat))) y.core).tlb

theorem um_call (h : UmPre r W X y S Q c σ s p P self st va) (hw : InWin va.toNat) {t f : Nat} {q : Perms}
    (ht : P.l3 (vaJ va.toNat) = .some t) (hf : P.pages (vaJ va.toNat) (vaK va.toNat) = .some (f, q)) :
    Rn 31 y (AtCall r W X y S Q t f self va) := by
  have h1 := h.s_ge
  have h2 := h.s_lt
  have h3 := h.s_al
  have ok := h.rel.good.inv.procs p P h.handle.live
  have flt := ok.page_lt _ _ _ _ hf
  obtain ⟨z1, hz1, p1⟩ := um_26 h hw ht hf
  obtain ⟨z2, hs2, m2, x2, pc2, tl2⟩ := st_tlbi p1 (by decide) 0xd5088328 rfl .VAE1 8 rfl rfl
  have ctx2 := same_ctx m2 p1.ctx
  have o2 : Rn 0 z2 (U r W z2 ⟨27, z2.core.mem, [], z2.core.SP_EL1, z2.core.nzcv, z2.core.excl, false⟩) :=
    rn_zero (on_start0 h.at0.code ctx2 27 pc2 (by rw [m2.ps]; exact p1.el) (by rw [m2.ps]; exact p1.spsel)
    (by rw [m2.ps]; exact p1.il))
  have o3 : Rn 1 z2 (U r W z2 ⟨28, z2.core.mem, [], z2.core.SP_EL1, z2.core.nzcv, z2.core.excl, false⟩) :=
    rn_step o2 (fun z hz => on_nx hz (by decide) 0xd5033b9f rfl .NOP rfl rfl (fun s _ => rfl))
  have o4 : Rn 2 z2 (U r W z2 ⟨29, z2.core.mem, [], z2.core.SP_EL1, z2.core.nzcv, z2.core.excl, false⟩) :=
    rn_step o3 (fun z hz => on_nx hz (by decide) 0xd5033fdf rfl .NOP rfl rfl (fun s _ => rfl))
  have o5 : Rn 3 z2 (U r W z2 ⟨30, writeLE z2.core.mem (BitVec.ofNat 64 (S - 40)) (z2.core.rX 0).toNat 8, [], z2.core.SP_EL1,
      z2.core.nzcv, z2.core.excl, false⟩) :=
    rn_step o4 (fun z hz => on_strSp hz (by decide) 0xf90007e0 rfl 0 (BitVec.ofNat 64 8) rfl rfl (S - 40) (by omega)
      (by
        show z2.core.SP_EL1 + BitVec.ofNat 64 8 = _
        rw [m2.sp, p1.sp]
        show BitVec.ofNat 64 (S - 48) + BitVec.ofNat 64 8 = _
        rw [ofNat_add_ofNat, show S - 48 + 8 = S - 40 by omega]) (by omega)
      (fun x hx => h.own_w x (uown_sp S Q x (by omega) (by omega))) (h.own_wr _ (uown_sp S Q _ (by omega) (by omega))))
  obtain ⟨z5, hz5, p5⟩ := o5
  obtain ⟨z6, hs6, m6, x6, x630, pc6, tl6⟩ := st_bl p5 (by decide) 0x97ffff9a rfl (BitVec.ofNat 64 (2 ^ 64 - 408)) rfl rfl tryFree
    (by decide)
  have hx0 : z2.core.rX 0 = BitVec.ofNat 64 (f * 4096) := (x2 0).trans (p1.x 0)
  have hps : z6.core.PSTATE = z5.core.PSTATE := m6.ps
  obtain ⟨d1, d2, d3, d4⟩ := p1.da rfl
  obtain ⟨e1, e2, e3, e4⟩ := p5.da rfl
  refine ⟨z6, ?_, ⟨same_ctx m6 p5.ctx, ?_, (m6.sp.trans p5.sp).trans (m2.sp.trans p1.sp), (m6.sp0.trans p5.sp0).trans (m2.sp0.trans p1.sp0),
    (m6.sys.trans p5.sys).trans (m2.sys.trans p1.sys), by rw [hps]; exact p5.el, by rw [hps]; exact p5.spsel, by rw [hps]; exact p5.il,
    ?_, (m6.V.trans p5.V).trans (m2.V.trans p1.V), pc6, ?_, x630, ?_, ?_, ?_⟩⟩
  · exact xrun_comp1 (run_comp (m := 27) (n := 3) (xrun_comp1 hz1 hs2) hz5) hs6
  · rw [m6.mem, p5.mem]
    show writeLE z2.core.mem _ (z2.core.rX 0).toNat 8 = _
    rw [hx0, m2.mem, p1.mem, toNat_ofNat_lt (show f * 4096 < 2 ^ 64 by omega)]
    rfl
  · rw [hps]
    rw [m2.ps] at e1 e2 e3 e4
    exact ⟨e1.trans d1, e2.trans d2, e3.trans d3, e4.trans d4⟩
  · exact (x6 0 (by decide)).trans ((p5.x 0).trans hx0)
  · exact (x6 19 (by decide)).trans ((p5.x 19).trans ((x2 19).trans (p1.x 19)))
  · intro i i0 hi i19 i30
    refine (x6 i i30).trans ((p5.x i).trans ((x2 i).trans ((p1.x i).trans ?_)))
    show (if i = 8 then _ else if i = 0 then _ else if i = 10 then _ else if i = 19 then _ else if i = 11 then _ else
      look y.core (g18 P self va t) i) = _
    rw [if_neg (by omega), if_neg i0, if_neg (by omega), if_neg i19, if_neg (by omega)]
    exact look_small y.core _ rfl i i0 hi
  · rw [tl6, p5.tlb, tl2, show z1.core.rX 8 = tlbiVal self.asid.toNat (pageNum (vaJ va.toNat) (vaK va.toNat)) from p1.x 8]
    exact tlbi_congr _ _ p1.sys p1.tlb

/-- The bytes `try_free_frame` may write: its own and the freed frame's link. -/
def FOwn (S f x : Nat) : Prop := Own poolAddr (S - 48) x ∨ (f * 4096 ≤ x ∧ x < f * 4096 + 8)

/-- Memory at the call, compared with the translation's. -/
structure CallMem (X : Nat → Prop) (m : Mm) (y : XState) (S Q t : Nat) (self : AddressSpace) (st : Mmu.St) (sm : Rust.Mem)
    (va : UInt64) : Prop where
  self_at : SelfAt m Q self
  pool : PoolAt m poolAddr st.POOL
  ram : RamAt X m sm
  s30 : readLE m (BitVec.ofNat 64 (S - 16)) 8 = (y.core.rX 30).toNat
  s19 : readLE m (BitVec.ofNat 64 (S - 16 + 8)) 8 = (y.core.rX 19).toNat
  slot : readLE m (BitVec.ofNat 64 (slotA t va.toNat)) 8 = 0

theorem um_mem (h : UmPre r W X y S Q c σ s p P self st va) {t : Nat} (f : Nat) (ht : P.l3 (vaJ va.toNat) = .some t) {a : UInt64}
    {sm : Rust.Mem} (ha : a.toNat = slotA t va.toNat) (hwr : Rust.writeUsize st.mem a (0 : UInt64) = .ok sm) :
    CallMem X (mC y S t f va) y S Q t self st sm va := by
  have h1 := h.s_ge
  have h2 := h.s_lt
  have h3 := h.q_sp
  have h4 := h.dj
  have hq := h.q_lt
  have hpl := pool_lt
  have ok := h.rel.good.inv.procs p P h.handle.live
  have tlt := ok.l3_lt _ _ ht
  have b3 : (σ.owner t).belongs p = true := by rw [ok.l3_own _ _ ht]; exact belongs_self_l3 p _
  have hk := vaK_lt va.toNat
  have hsl : slotA t va.toNat = t * 4096 + vaK va.toNat * 8 := rfl
  have hX : ∀ x, slotA t va.toNat ≤ x ∧ x < slotA t va.toNat + 8 → ¬X x := fun x hx => h.tab_x t b3 x (by omega)
  have dq : slotA t va.toNat + 8 ≤ Q ∨ Q + 24 ≤ slotA t va.toNat :=
    disj_of hX (fun x hx => h.own_x x (uown_q S Q x hx.1 hx.2)) (by decide) (by decide)
  have dp : slotA t va.toNat + 8 ≤ poolAddr ∨ poolAddr + 0x4030 ≤ slotA t va.toNat :=
    disj_of hX (fun x hx => h.own_x x (uown_pool S Q x hx.1 hx.2)) (by decide) (by decide)
  have ds : slotA t va.toNat + 8 ≤ S - 64 ∨ S - 64 + 64 ≤ slotA t va.toNat :=
    disj_of hX (fun x hx => h.own_x x (uown_sp S Q x hx.1 (by omega))) (by decide) (by decide)
  have hr : RamAt X (mB y S t va) sm := by
    have e := ram_link (ram_mA h) a 0 (by omega) hwr
    rw [ha] at e
    exact e
  refine ⟨self_out (self_out (self_mA h) hq _ 0 8 (by omega) (by omega)) hq (S - 40) _ 8 (by omega) (by omega),
    pool_out (pool_out (pool_mA h) _ 0 8 (by omega) (by omega)) (S - 40) _ 8 (by omega) (by omega),
    ram_own hr (S - 40) _ 8 (by omega) (fun x hx => h.own_x x (uown_sp S Q x (by omega) (by omega))),
    slot_out (slot_out (saved_mA h).1 (by omega) _ 0 8 (by omega) (by omega)) (by omega) (S - 40) _ 8 (by omega) (by omega),
    slot_out (slot_out (saved_mA h).2 (by omega) _ 0 8 (by omega) (by omega)) (by omega) (S - 40) _ 8 (by omega) (by omega),
    slot_out ?_ (by omega) (S - 40) _ 8 (by omega) (by omega)⟩
  exact (readLE_writeLE_same _ _ _ _ (by decide)).trans rfl

/-- The hypotheses of `try_free_frame_bin` hold at the call. -/
theorem um_pre (h : UmPre r W X y S Q c σ s p P self st va) {t f : Nat} {q : Perms}
    (hf : P.pages (vaJ va.toNat) (vaK va.toNat) = .some (f, q)) {z : XState} (hz : AtCall r W X y S Q t f self va z) {sm : Rust.Mem}
    (hm : CallMem X z.core.mem y S Q t self st sm va) {pa : UInt64} (hpa : pa.toNat = f * 4096) :
    (∀ x, FOwn S f x → W x) ∧ FreePre z.core (FOwn S f) X z (S - 48) ({ POOL := st.POOL, mem := sm } : Frame.St) pa := by
  have h1 := h.s_ge
  have h2 := h.s_lt
  have h3 := h.s_al
  have h4 := h.dj
  have ok := h.rel.good.inv.procs p P h.handle.live
  have b : (σ.owner f).belongs p = true := by rw [ok.page_own _ _ _ _ hf]; exact belongs_self_user p
  have hu : ∀ x, Own poolAddr (S - 48) x → UOwn S Q x := by
    intro x hx
    rcases hx with hx | hx
    · exact uown_pool S Q x hx.1 hx.2
    · exact uown_sp S Q x (by omega) (by omega)
  have hs : ∀ x, FOwn S f x → W x := by
    intro x hx
    rcases hx with hx | hx
    · exact h.own_w x (hu x hx)
    · exact (h.freed f q hf).1 x hx
  refine ⟨hs, ⟨⟨ctx_refl _ _, hz.pc, codeOk_mono hz.ctx hs h.try_code, hz.il, hz.el, hz.spsel⟩, hz.sp, by omega, by omega, by omega,
    by omega, fun x hx => Or.inl hx, fun x hx => idAt_mono hz.ctx hs (h.own_rd x (hu x hx)),
    fun x hx => idAt_mono hz.ctx hs (h.own_wr x (hu x hx)), ?_, hm.pool, fun x hx => h.own_x x (hu x hx), hm.ram, ?_, ?_, ?_⟩⟩
  · rw [hz.x0, ← hpa]
    exact BitVec.ofNat_toNat pa.toBitVec
  · have e := h.rel.pool
    rw [h.frame] at e
    exact e
  · intro _ x hx
    rw [hpa] at hx
    exact ⟨Or.inr hx, fun ho => h.tab_x f b x (by omega) (h.own_x x (hu x ho))⟩
  · intro _
    rw [hpa]
    exact idAt_mono hz.ctx hs (h.freed f q hf).2

/-- After the call: words 31-39. -/
theorem um_mapped (h : UmPre r W X y S Q c σ s p P self st va) {self' : AddressSpace} {st' : Mmu.St} {t f : Nat} {q : Perms}
    {sm : Rust.Mem} {fs : Frame.St} {x : UInt64} (hu : Unmapped c P self va st self' st' t f q sm fs x) :
    UmAgrees r W X y Q P st va true self' st' := by
  have h1 := h.s_ge
  have h2 := h.s_lt
  have h3 := h.q_sp
  have h4 := h.dj
  have h5 := h.q_pool
  have hq := h.q_lt
  have hqa := h.q_al
  have ok := h.rel.good.inv.procs p P h.handle.live
  have flt := ok.page_lt _ _ _ _ hu.page
  have b : (σ.owner f).belongs p = true := by rw [ok.page_own _ _ _ _ hu.page]; exact belongs_self_user p
  obtain ⟨a, ha, hwr⟩ := hu.clear
  obtain ⟨pa, hpa, hfree⟩ := hu.free
  rw [h.frame] at hfree
  obtain ⟨z1, hz1, c1⟩ := um_call h hu.win hu.l3 hu.page
  have hm1 : CallMem X z1.core.mem y S Q t self st sm va := by
    rw [c1.mem]
    exact um_mem h f hu.l3 ha hwr
  obtain ⟨hs, pre⟩ := um_pre h hu.page c1 hm1 hpa
  obtain ⟨n, z2, res, st2, hn, hr, hrun, out, pl, rm, cx⟩ := try_free_frame_bin pre
  have er := Rust.ok_inj (hr.symm.trans hfree)
  have er1 : res = .ok () := congrArg Prod.fst er
  have er2 : st2 = fs := congrArg Prod.snd er
  rw [er1] at out
  rw [er2] at pl rm
  have dq : f * 4096 + 8 ≤ Q ∨ Q + 24 ≤ f * 4096 :=
    disj_of (fun x hx => h.tab_x f b x (by omega)) (fun x hx => h.own_x x (uown_q S Q x hx.1 hx.2)) (by decide) (by decide)
  have ds : f * 4096 + 8 ≤ S - 64 ∨ S - 64 + 64 ≤ f * 4096 :=
    disj_of (fun x hx => h.tab_x f b x (by omega)) (fun x hx => h.own_x x (uown_sp S Q x hx.1 (by omega))) (by decide) (by decide)
  have nq : ∀ x, Q ≤ x → x < Q + 24 → ¬FOwn S f x := by
    intro x a1 a2 a3
    rcases a3 with (a3 | a3) | a3 <;> omega
  have ns : ∀ x, S - 16 ≤ x → x < S → ¬FOwn S f x := by
    intro x a1 a2 a3
    rcases a3 with (a3 | a3) | a3 <;> omega
  have keep : ∀ A k, A + k ≤ 2 ^ 64 → (∀ x, A ≤ x → x < A + k → ¬FOwn S f x) →
      readLE z2.core.mem (BitVec.ofNat 64 A) k = readLE z1.core.mem (BitVec.ofNat 64 A) k :=
    fun A k hA hx => readLE_of_agree cx.mem A k hA hx
  have self2 : SelfAt z2.core.mem Q self :=
    ⟨(keep Q 8 (by omega) (fun x a1 a2 => nq x a1 (by omega))).trans hm1.self_at.l1,
      (keep (Q + 8) 8 (by omega) (fun x a1 a2 => nq x (by omega) (by omega))).trans hm1.self_at.pages,
      (keep (Q + 16) 1 (by omega) (fun x a1 a2 => nq x (by omega) (by omega))).trans hm1.self_at.asid⟩
  have s30 := (keep (S - 16) 8 (by omega) (fun x a1 a2 => ns x a1 (by omega))).trans hm1.s30
  have s19 := (keep (S - 16 + 8) 8 (by omega) (fun x a1 a2 => ns x (by omega) (by omega))).trans hm1.s19
  have ctx2 : Arm64.Ctx r W z2.core := ctx_step c1.ctx (by rw [out.sys]) (by rw [out.sys]) (by rw [out.sys]) (by rw [out.sys]) out.el
    cx.mem hs
  have hx19 : z2.core.rX 19 = BitVec.ofNat 64 Q := (out.x 19 (by decide) (Or.inr (by decide))).trans c1.x19
  have o0 : Rn 0 z2 (U r W z2 ⟨31, z2.core.mem, [], BitVec.ofNat 64 (S - 48), z2.core.nzcv, z2.core.excl, false⟩) := by
    have e := on_start0 h.at0.code ctx2 31 (out.pc.trans c1.x30) (out.el.trans c1.el) (out.spsel.trans c1.spsel)
      (out.il.trans c1.il)
    rw [out.sp.trans c1.sp] at e
    exact rn_zero e
  have o1 : Rn 1 z2 (U r W z2 ⟨32, z2.core.mem, [(8, BitVec.ofNat 64 2)], BitVec.ofNat 64 (S - 48),
      z2.core.nzcv, z2.core.excl, false⟩) :=
    rn_step o0 (fun z hz => on_wr hz (by decide) 0x12001c08 rfl (.LOGICAL_IMM false .AND false 8 0 (BitVec.ofNat 64 0xff))
    rfl rfl 8 (by decide) (BitVec.ofNat 64 2) (fun s K => by
      have e : s.rX 0 = BitVec.ofNat 64 2 := (K.x 0).trans out.x0
      rw [exec_andImmW (translate s) s 8 0 _ (by decide), e]
      rfl))
  have o2 : Rn 2 z2 (U r W z2 ⟨33, z2.core.mem, [(8, BitVec.ofNat 64 2)], BitVec.ofNat 64 (S - 48),
      (addWithCarry false (trunc false (BitVec.ofNat 64 2)) (~~~(BitVec.ofNat 64 2)) true).2, z2.core.excl, false⟩) :=
    rn_step o1 (fun z hz => on_fl hz (by decide) 0x7100091f rfl (.ADD_SUB_IMM false true true 31 8 (BitVec.ofNat 64 2)) rfl rfl
    (addWithCarry false (trunc false (BitVec.ofNat 64 2)) (~~~(BitVec.ofNat 64 2)) true).2 (fun s K => by
      have e : s.rX 8 = BitVec.ofNat 64 2 := K.x 8
      rw [exec_cmpW (translate s) s 8 _ (by decide), e]
      rfl))
  have o3 : Rn 3 z2 (U r W z2 ⟨34, z2.core.mem, [(8, BitVec.ofNat 64 2)], BitVec.ofNat 64 (S - 48),
      (addWithCarry false (trunc false (BitVec.ofNat 64 2)) (~~~(BitVec.ofNat 64 2)) true).2, z2.core.excl, false⟩) :=
    rn_step o2 (fun z hz => on_bn hz (by decide) 0x540000e1 rfl 1 (BitVec.ofNat 64 28) rfl rfl (fun s e _ => by
    show (!s.PSTATE.Z) = false
    rw [e]
    rfl))
  have o4 : Rn 4 z2 (U r W z2 ⟨35, z2.core.mem, [(8, self.pages.toBitVec), (8, BitVec.ofNat 64 2)], BitVec.ofNat 64 (S - 48),
      (addWithCarry false (trunc false (BitVec.ofNat 64 2)) (~~~(BitVec.ofNat 64 2)) true).2, z2.core.excl, false⟩) :=
    rn_step o3 (fun z hz => on_ldr hz (by decide) 0xf9400668 rfl 8 19 (by decide) (by decide) (BitVec.ofNat 64 8) rfl rfl
    (Q + 8) (by omega) (by
      show z2.core.rX 19 + BitVec.ofNat 64 8 = _
      rw [hx19, ofNat_add_ofNat]) (by omega) (h.own_rd _ (uown_q S Q _ (by omega) (by omega))) self.pages self2.pages)
  have o5 : Rn 5 z2 (U r W z2 ⟨36, z2.core.mem, [(8, (self.pages - 1).toBitVec), (8, self.pages.toBitVec), (8, BitVec.ofNat 64 2)], BitVec.ofNat 64 (S - 48),
      (addWithCarry false (trunc false (BitVec.ofNat 64 2)) (~~~(BitVec.ofNat 64 2)) true).2, z2.core.excl, false⟩) :=
    rn_step o4 (fun z hz => on_wr hz (by decide) 0xd1000508 rfl (.ADD_SUB_IMM true true false 8 8 (BitVec.ofNat 64 1)) rfl rfl
    8 (by decide) (self.pages - 1).toBitVec (fun s K => by
      have e : s.rX 8 = self.pages.toBitVec := K.x 8
      rw [exec_subImm (translate s) s 8 8 _ (by decide) (by decide), e]
      rfl))
  have o6 : Rn 6 z2 (U r W z2 ⟨37, writeLE z2.core.mem (BitVec.ofNat 64 (Q + 8)) (self.pages - 1).toNat 8, [(8, (self.pages - 1).toBitVec), (8, self.pages.toBitVec), (8, BitVec.ofNat 64 2)], BitVec.ofNat 64 (S - 48),
      (addWithCarry false (trunc false (BitVec.ofNat 64 2)) (~~~(BitVec.ofNat 64 2)) true).2, z2.core.excl, false⟩) :=
    rn_step o5 (fun z hz => on_str hz (by decide) 0xf9000668 rfl 8 19 (by decide) (BitVec.ofNat 64 8) rfl rfl
    (Q + 8) (by omega) (by
      show z2.core.rX 19 + BitVec.ofNat 64 8 = _
      rw [hx19, ofNat_add_ofNat]) (by omega) (fun x hx => h.own_w x (uown_q S Q x (by omega) (by omega)))
    (h.own_wr _ (uown_q S Q _ (by omega) (by omega))) (self.pages - 1) rfl)
  obtain ⟨z, hz, ho, hm, htl, hc⟩ := um_tail h o6 (slot_out s30 (by omega) (Q + 8) _ 8 (by omega) (by omega))
    (slot_out s19 (by omega) (Q + 8) _ 8 (by omega) (by omega)) (fun i i0 hi i19 i30 =>
      (look_small z2.core _ rfl i i0 hi).trans ((out.x i i0 hi).trans (c1.x i i0 hi i19 i30)))
    (out.sp0.trans c1.sp0) (out.sys.trans c1.sys) ((out.el.trans c1.el).trans h.at0.el.symm)
    ((out.spsel.trans c1.spsel).trans h.at0.spsel.symm) ((out.il.trans c1.il).trans h.at0.il.symm)
    ⟨out.daif.1.trans c1.daif.1, out.daif.2.1.trans c1.daif.2.1, out.daif.2.2.1.trans c1.daif.2.2.1,
      out.daif.2.2.2.trans c1.daif.2.2.2⟩ (out.V.trans c1.V)
  have tl : z.core.tlb = z1.core.tlb := htl.trans out.tlb
  refine ⟨31 + (n + (6 + 3)), z, _, by omega, run_comp hz1 (run_comp hrun hz), ho, ?_, ?_, ?_, hc, hu.asm_eq, ?_,
    fun _ => ⟨31, z1, t, by omega, hz1, hu.l3, ⟨c1.pc, tl.symm, hm1.pool, hm1.slot⟩⟩⟩
  · rw [hm, hu.self_eq]
    exact ⟨(readLE_writeLE_disj _ (Q + 8) _ 8 Q 8 (by omega) (by omega) (by omega)).trans self2.l1,
      (readLE_writeLE_same _ _ _ _ (by decide)).trans (Nat.mod_eq_of_lt (self.pages - 1).toBitVec.isLt),
      (readLE_writeLE_disj _ (Q + 8) _ 8 (Q + 16) 1 (by omega) (by omega) (by omega)).trans self2.asid⟩
  · rw [hm, hu.pool_eq]
    exact pool_out pl (Q + 8) _ 8 (by omega) (by omega)
  · rw [hm, hu.mem_eq]
    exact ram_own rm (Q + 8) _ 8 (by omega) (fun x hx => h.own_x x (uown_q S Q x (by omega) (by omega)))
  · rw [tl, c1.tlb, ← hu.arg]
    rfl

/-- **The compiled `AddressSpace::unmap` does what its translation says.**
When the translated `unmap` returns `(b, self', st')`, the 61 words at
`0x4008bf90`, run from their entry, return to the caller within 87
instructions with the callee-saved registers, `SP` and the system registers
as they were, and memory holding `self'`, the pool and the page tables of
`st'`. The TLB is the one the translation's logged instructions leave.
When a page was unmapped, the descriptor was already cleared and the TLB
flushed when `try_free_frame` was called. rustc dropped the result `b`: no
caller reads it, and `w0` does not hold it. -/
theorem unmap_bin (h : UmPre r W X y S Q c σ s p P self st va) {b : Bool} {self' : AddressSpace} {st' : Mmu.St}
    (hr : AddressSpace.unmap c self va st = .ok (b, self', st')) : UmAgrees r W X y Q P st va b self' st' := by
  rcases unmap_split h.rel h.handle hr with ⟨e1, e2, e3, hw | ⟨hw, hn⟩ | ⟨hw, ⟨t, ht⟩, hn⟩⟩ | ⟨e1, t, f, q, m, fs, x, hu⟩
  · rw [e1, e2, e3]
    exact um_nowin h hw
  · rw [e1, e2, e3]
    exact um_nol3 h hw hn
  · rw [e1, e2, e3]
    exact um_nopage h hw ht hn
  · rw [e1]
    exact um_mapped h hu

end

end PtOs.FrameBin

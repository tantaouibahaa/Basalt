/-!
# `__pt_switch`: the frame, the hypotheses, and helpers for the proof

`__pt_switch(prev_sp: *mut usize, next_sp: usize, handoff: usize) -> usize`
(`src/arch/context.rs`, extracted in `PtOs.Generated.PtSwitch`) pushes a
192-byte `SwitchFrame` on the current stack, stores the new SP in
`*prev_sp`, loads `next_sp`, pops the next thread's frame and returns
into it with `x0 = handoff`.

* `SwitchFrame` mirrors the Rust `#[repr(C)] struct SwitchFrame`: 24
  64-bit slots, `x19`–`x28`, `x29`, `x30`, `d8`–`d15`, `daif`, `fp_ctl`
  (FPCR in the low and FPSR in the high 32 bits), `sp_el0`, `tpidr_el0`;
  `FrameAt mem base f` says memory holds `f` at `base`.
* `saved x0`: the frame the code pushes for the state `x0` it is entered
  in; `initFrame arg`: the one `init_stack` writes.
* `SwitchPre x0`: the hypotheses (PC and code, EL1 on `SP_EL1`, alignment,
  disjointness, identity translation of the accessed pages).
-/

import Arm64.SymExec
import PtOs.Generated.PtSwitch
import PtOs.Generated.PtThreadEntry

namespace PtOs

open Arm64

/-- The Rust `SwitchFrame` (`src/arch/context.rs`), slot by slot. -/
structure SwitchFrame where
  x19 : BitVec 64
  x20 : BitVec 64
  x21 : BitVec 64
  x22 : BitVec 64
  x23 : BitVec 64
  x24 : BitVec 64
  x25 : BitVec 64
  x26 : BitVec 64
  x27 : BitVec 64
  x28 : BitVec 64
  x29 : BitVec 64
  x30 : BitVec 64
  d8 : BitVec 64
  d9 : BitVec 64
  d10 : BitVec 64
  d11 : BitVec 64
  d12 : BitVec 64
  d13 : BitVec 64
  d14 : BitVec 64
  d15 : BitVec 64
  daif : BitVec 64
  fpCtl : BitVec 64
  spEl0 : BitVec 64
  tpidrEl0 : BitVec 64

/-- The 64-bit slot at byte offset `8 i` (the `repr(C)` layout). -/
def SwitchFrame.slot (f : SwitchFrame) : Nat → BitVec 64
  | 0 => f.x19
  | 1 => f.x20
  | 2 => f.x21
  | 3 => f.x22
  | 4 => f.x23
  | 5 => f.x24
  | 6 => f.x25
  | 7 => f.x26
  | 8 => f.x27
  | 9 => f.x28
  | 10 => f.x29
  | 11 => f.x30
  | 12 => f.d8
  | 13 => f.d9
  | 14 => f.d10
  | 15 => f.d11
  | 16 => f.d12
  | 17 => f.d13
  | 18 => f.d14
  | 19 => f.d15
  | 20 => f.daif
  | 21 => f.fpCtl
  | 22 => f.spEl0
  | 23 => f.tpidrEl0
  | _ => 0

/-- `SWITCH_FRAME_SIZE`. -/
def frameSize : Nat := 192

/-- Memory holds the frame `f` at `base`. -/
def FrameAt (mem : BitVec 64 → BitVec 8) (base : Nat) (f : SwitchFrame) : Prop :=
  ∀ i, i < 24 → readLE mem (BitVec.ofNat 64 (base + 8 * i)) 8 = (f.slot i).toNat

/-- The frame `init_stack(stack_top, arg)` writes: `x19 = arg`, `x30 =
__pt_thread_entry`, `daif = 0x3c0` (all masked), everything else 0. -/
def initFrame (arg : BitVec 64) : SwitchFrame :=
  { x19 := arg, x20 := 0, x21 := 0, x22 := 0, x23 := 0, x24 := 0, x25 := 0, x26 := 0, x27 := 0, x28 := 0,
    x29 := 0, x30 := ptThreadEntryAddr, d8 := 0, d9 := 0, d10 := 0, d11 := 0, d12 := 0, d13 := 0, d14 := 0,
    d15 := 0, daif := 0x3c0, fpCtl := 0, spEl0 := 0, tpidrEl0 := 0 }

/-- The frame `__pt_switch` pushes for the state it is entered in. -/
def saved (x : XState) : SwitchFrame :=
  { x19 := x.core.rX 19, x20 := x.core.rX 20, x21 := x.core.rX 21, x22 := x.core.rX 22, x23 := x.core.rX 23,
    x24 := x.core.rX 24, x25 := x.core.rX 25, x26 := x.core.rX 26, x27 := x.core.rX 27, x28 := x.core.rX 28,
    x29 := x.core.rX 29, x30 := x.core.rX 30,
    d8 := x.rD 8, d9 := x.rD 9, d10 := x.rD 10, d11 := x.rD 11, d12 := x.rD 12, d13 := x.rD 13, d14 := x.rD 14,
    d15 := x.rD 15,
    daif := BitVec.ofNat 64 (x.core.daifBits * 2 ^ 6),
    fpCtl := BitVec.ofNat 64 (x.core.sys.FPCR.toNat % 2 ^ 32 + 2 ^ 32 * (x.core.sys.FPSR.toNat % 2 ^ 32)),
    spEl0 := x.core.SP_EL0, tpidrEl0 := x.core.sys.TPIDR_EL0 }

/-! ## The addresses involved -/

/-- The outgoing frame: `SP - 192`. -/
def swF (x0 : XState) : Nat := x0.core.SP_EL1.toNat - 192

/-- `prev_sp` (`x0`). -/
def swP (x0 : XState) : Nat := (x0.core.rX 0).toNat

/-- `next_sp` (`x1`). -/
def swN (x0 : XState) : Nat := (x0.core.rX 1).toNat

/-- The bytes `__pt_switch` writes: the outgoing frame and `*prev_sp`. -/
def swW (x0 : XState) : Nat → Prop :=
  fun y => (swF x0 ≤ y ∧ y < swF x0 + 192) ∨ (swP x0 ≤ y ∧ y < swP x0 + 8)

/-- The `k` bytes at offset `o` of the incoming frame, in the initial
memory. -/
def nrd (x0 : XState) (o k : Nat) : Nat := readLE x0.core.mem (BitVec.ofNat 64 (swN x0 + o)) k

/-- The first and the last address of the code. -/
def codeLo : Nat := ptSwitchAddr.toNat
def codeHi : Nat := codeLo + 4 * ptSwitchLen

/-- What the proof assumes about the state in which `__pt_switch` is entered. -/
structure SwitchPre (x0 : XState) : Prop where
  /-- Entered at its first instruction, with its bytes in memory. -/
  pc : x0.core.PC = ptSwitchAddr
  code : codeAt x0.core.mem ptSwitchAddr ptSwitchCode
  /-- At EL1 on `SP_EL1` (pt-os's kernel), not in an illegal state. -/
  il : x0.core.PSTATE.IL = false
  el : x0.core.PSTATE.EL = .EL1
  spsel : x0.core.PSTATE.SPSel = true
  /-- The stack has room for the frame; SP is 16-byte aligned (AAPCS64). -/
  sp_ge : 192 ≤ x0.core.SP_EL1.toNat
  sp_al : x0.core.SP_EL1.toNat % 16 = 0
  /-- `prev_sp` is an aligned `*mut usize`, `next_sp` an aligned frame. -/
  prev_al : swP x0 % 8 = 0
  prev_lt : swP x0 + 8 ≤ 2 ^ 64
  next_al : swN x0 % 16 = 0
  next_lt : swN x0 + 192 ≤ 2 ^ 64
  /-- `*prev_sp` is not in the outgoing frame. -/
  prev_disj : swP x0 + 8 ≤ swF x0 ∨ swF x0 + 192 ≤ swP x0
  /-- The incoming frame and the code are not written. -/
  next_disj : ∀ y, swN x0 ≤ y → y < swN x0 + 192 → ¬ swW x0 y
  code_disj : ∀ y, codeLo ≤ y → y < codeHi → ¬ swW x0 y
  /-- The kernel's identity map: fetches from the code, stores to the
  outgoing frame and `*prev_sp`, loads from the incoming frame translate
  to themselves (with page tables outside the written bytes). -/
  fetch_id : ∀ va : BitVec 64, codeLo ≤ va.toNat → va.toNat < codeHi → IdAt x0.core (swW x0) .FETCH va
  write_id : ∀ va : BitVec 64, swW x0 va.toNat → IdAt x0.core (swW x0) .WRITE va
  read_id : ∀ va : BitVec 64, swN x0 ≤ va.toNat → va.toNat < swN x0 + 192 → IdAt x0.core (swW x0) .READ va

/-! ## Helpers -/

theorem two64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl

section
variable {x0 : XState}

theorem sw_F (h : SwitchPre x0) : swF x0 + 192 = x0.core.SP_EL1.toNat := by
  have := h.sp_ge
  unfold swF
  omega

theorem sw_Flt (h : SwitchPre x0) : swF x0 + 192 ≤ 2 ^ 64 := by
  have := sw_F h
  have := x0.core.SP_EL1.isLt
  omega

theorem sw_Fal (h : SwitchPre x0) : swF x0 % 16 = 0 := by
  have := sw_F h
  have := h.sp_al
  omega

theorem sw_sub (h : SwitchPre x0) : x0.core.SP_EL1 - BitVec.ofNat 64 192 = BitVec.ofNat 64 (swF x0) :=
  sub_ofNat_of_le x0.core.SP_EL1 192 h.sp_ge

theorem toNat_F (h : SwitchPre x0) (o : Nat) (ho : o < 192) : (BitVec.ofNat 64 (swF x0 + o)).toNat = swF x0 + o :=
  toNat_ofNat_lt (by have := sw_Flt h; omega)

theorem toNat_N (h : SwitchPre x0) (o : Nat) (ho : o < 192) : (BitVec.ofNat 64 (swN x0 + o)).toNat = swN x0 + o :=
  toNat_ofNat_lt (by have := h.next_lt; omega)

theorem sw_alF (h : SwitchPre x0) (o k : Nat) (ho : o < 192) (hk : o % k = 0) (hk8 : k = 8 ∨ k = 4) :
    (BitVec.ofNat 64 (swF x0 + o)).toNat % k = 0 := by
  rw [toNat_F h o ho]
  have := sw_Fal h
  rcases hk8 with e | e <;> rw [e] at hk ⊢ <;> omega

theorem sw_alN (h : SwitchPre x0) (o k : Nat) (ho : o < 192) (hk : o % k = 0) (hk8 : k = 8 ∨ k = 4) :
    (BitVec.ofNat 64 (swN x0 + o)).toNat % k = 0 := by
  rw [toNat_N h o ho]
  have := h.next_al
  rcases hk8 with e | e <;> rw [e] at hk ⊢ <;> omega

/-- A store to the outgoing frame translates to itself. -/
theorem sw_wrF (h : SwitchPre x0) (o : Nat) (ho : o < 192) (s : State)
    (h1 : s.sys.SCTLR_EL1 = x0.core.sys.SCTLR_EL1) (h2 : s.sys.TCR_EL1 = x0.core.sys.TCR_EL1)
    (h3 : s.sys.TTBR0_EL1 = x0.core.sys.TTBR0_EL1) (h4 : s.sys.MAIR_EL1 = x0.core.sys.MAIR_EL1)
    (h5 : s.PSTATE.EL = x0.core.PSTATE.EL) (hag : Agree s.mem x0.core.mem (swW x0)) :
    ∃ d, translate s .WRITE (BitVec.ofNat 64 (swF x0 + o)) = .ok (BitVec.ofNat 64 (swF x0 + o)) d :=
  h.write_id _ (by rw [toNat_F h o ho]; exact Or.inl ⟨by omega, by omega⟩) s h1 h2 h3 h4 h5 hag

/-- The store to `*prev_sp` translates to itself. -/
theorem sw_wrP (h : SwitchPre x0) (s : State)
    (h1 : s.sys.SCTLR_EL1 = x0.core.sys.SCTLR_EL1) (h2 : s.sys.TCR_EL1 = x0.core.sys.TCR_EL1)
    (h3 : s.sys.TTBR0_EL1 = x0.core.sys.TTBR0_EL1) (h4 : s.sys.MAIR_EL1 = x0.core.sys.MAIR_EL1)
    (h5 : s.PSTATE.EL = x0.core.PSTATE.EL) (hag : Agree s.mem x0.core.mem (swW x0)) :
    ∃ d, translate s .WRITE (BitVec.ofNat 64 (swP x0)) = .ok (BitVec.ofNat 64 (swP x0)) d :=
  h.write_id _ (by rw [toNat_ofNat_lt (A := swP x0) (by have := h.prev_lt; omega)]; exact Or.inr ⟨by omega, by have := h.prev_lt; omega⟩)
    s h1 h2 h3 h4 h5 hag

/-- A load from the incoming frame translates to itself. -/
theorem sw_rdN (h : SwitchPre x0) (o : Nat) (ho : o < 192) (s : State)
    (h1 : s.sys.SCTLR_EL1 = x0.core.sys.SCTLR_EL1) (h2 : s.sys.TCR_EL1 = x0.core.sys.TCR_EL1)
    (h3 : s.sys.TTBR0_EL1 = x0.core.sys.TTBR0_EL1) (h4 : s.sys.MAIR_EL1 = x0.core.sys.MAIR_EL1)
    (h5 : s.PSTATE.EL = x0.core.PSTATE.EL) (hag : Agree s.mem x0.core.mem (swW x0)) :
    ∃ d, translate s .READ (BitVec.ofNat 64 (swN x0 + o)) = .ok (BitVec.ofNat 64 (swN x0 + o)) d :=
  h.read_id _ (by rw [toNat_N h o ho]; omega) (by rw [toNat_N h o ho]; omega) s h1 h2 h3 h4 h5 hag

/-- The incoming frame reads as in the initial memory. -/
theorem sw_rd (h : SwitchPre x0) (o k : Nat) (hok : o + k ≤ 192) (m : BitVec 64 → BitVec 8)
    (hag : Agree m x0.core.mem (swW x0)) : readLE m (BitVec.ofNat 64 (swN x0 + o)) k = nrd x0 o k :=
  readLE_of_agree hag (swN x0 + o) k (by have := h.next_lt; omega)
    (fun y h1 h2 => h.next_disj y (by omega) (by omega))

/-- The bytes of a frame write are in `swW`. -/
theorem sw_inW (o n : Nat) (hon : o + n ≤ 192) : ∀ y, swF x0 + o ≤ y → y < swF x0 + o + n → swW x0 y :=
  fun _ h1 h2 => Or.inl ⟨by omega, by omega⟩

theorem fetch_arith (L k P : Nat) (hk : k < 43) (hal : L % 4 = 0) (hbig : L + 176 ≤ P) :
    L + 4 * k < P ∧ L ≤ L + 4 * k ∧ L + 4 * k < L + 172 ∧ (L + 4 * k) % 4 = 0 ∧ L + 4 * k + 4 ≤ P ∧
      ∀ y, L + 4 * k ≤ y → y < L + 4 * k + 4 → L ≤ y ∧ y < L + 172 :=
  ⟨by omega, by omega, by omega, by omega, by omega, fun _ h1 h2 => ⟨by omega, by omega⟩⟩

/-- The fetch of code word `k`. -/
theorem sw_fetch (h : SwitchPre x0) (s : State) (k : Nat) (hk : k < 43) (w : BitVec 32)
    (hpc : s.PC = BitVec.ofNat 64 (codeLo + 4 * k))
    (h1 : s.sys.SCTLR_EL1 = x0.core.sys.SCTLR_EL1) (h2 : s.sys.TCR_EL1 = x0.core.sys.TCR_EL1)
    (h3 : s.sys.TTBR0_EL1 = x0.core.sys.TTBR0_EL1) (h4 : s.sys.MAIR_EL1 = x0.core.sys.MAIR_EL1)
    (h5 : s.PSTATE.EL = x0.core.PSTATE.EL) (hag : Agree s.mem x0.core.mem (swW x0))
    (hw : readLE x0.core.mem (BitVec.ofNat 64 (codeLo + 4 * k)) 4 = w.toNat) : fetch (translate s) s = .ok w := by
  -- the arithmetic is done for a variable `L` (`omega` on large numerals is slow for `checker2`)
  have hch : codeHi = codeLo + 172 := rfl
  obtain ⟨hlt, a1, a2, a3, a4, a5⟩ := fetch_arith codeLo k (2 ^ 64) hk (by decide) (by decide)
  have ht : (BitVec.ofNat 64 (codeLo + 4 * k)).toNat = codeLo + 4 * k := toNat_ofNat_lt hlt
  apply fetch_of x0.core s (swW x0) _ w hpc h1 h2 h3 h4 h5 hag
  · apply h.fetch_id
    · rw [ht]; exact a1
    · rw [ht, hch]; exact a2
  · rw [ht]; exact a3
  · intro y hy1 hy2
    rw [ht] at hy1 hy2
    obtain ⟨hy3, hy4⟩ := a5 y hy1 hy2
    exact h.code_disj y hy3 (by rw [hch]; exact hy4)
  · rw [ht]; exact a4
  · exact hw

/-- `str x9, [x0]`: the address is `prev_sp`. -/
theorem sw_addrP (s : State) (hs : s.rX 0 = x0.core.rX 0) : s.rXSP 0 + BitVec.ofNat 64 0 = BitVec.ofNat 64 (swP x0) := by
  rw [rXSP_lt s 0 (by decide), hs]
  show x0.core.rX 0 + 0 = BitVec.ofNat 64 (x0.core.rX 0).toNat
  rw [BitVec.add_zero, BitVec.ofNat_toNat]

theorem sw_x1 (s : State) (hs : s.rX 1 = x0.core.rX 1) : s.rX 1 = BitVec.ofNat 64 (swN x0) := by
  rw [hs]
  exact (BitVec.ofNat_toNat _).symm

end

/-- `msr SP_EL0, Xt` at `SPSel = 1`. -/
theorem sysWrite_spEl0 (s : State) (v : BitVec 64) (h : s.PSTATE.SPSel = true) :
    sysWrite s 0xc208 v = .some { s with SP_EL0 := v } := by
  show (if s.PSTATE.SPSel then Option.some { s with SP_EL0 := v } else Option.none) = _
  rw [h]
  rfl

end PtOs

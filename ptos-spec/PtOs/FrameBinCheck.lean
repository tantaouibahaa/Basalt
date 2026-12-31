/-!
# The hypotheses of `try_free_frame_bin` can be met

A concrete machine state with one allocated frame, in which `FreePre`
holds for that frame (`exPre`), so the theorem is not vacuous on its
longest path: the binary returns 2 and the pool has the frame free
(`exRun`).
-/

import PtOs.FrameBin

namespace PtOs.FrameBin.Check

open Arm64

/-- The frame freed, and the stack pointer. -/
def exPa : UInt64 := 0x50000000
def exS : Nat := 0x48000000

/-- One frame handed out and allocated, one still to be handed out. -/
def exPool : Frame.Pool :=
  { start := 0x50000000, «end» := 0x50002000, bump := 0x50001000, free_list := 0, free := 1,
    used := fun i => if i = 1024 then 1 else 0 }

/-- `POOL` as 64-bit slots from its lock on. -/
def exVals (i : Nat) : BitVec 64 :=
  if i = 1025 then 1 else if i = 2049 then 0x50000000 else if i = 2050 then 0x50002000 else
    if i = 2051 then 0x50001000 else if i = 2053 then 1 else 0

abbrev exCode (x : Nat) : Prop := tryFree ≤ x ∧ x < tryFree + 4 * 71
abbrev exIn (x : Nat) : Prop := poolAddr ≤ x ∧ x < poolAddr + 0x4030


def exMem (x : BitVec 64) : BitVec 8 :=
  if exCode x.toNat then
    BitVec.ofNat 8 ((wordAt tryFreeFrameCode ((x.toNat - tryFree) / 4)).toNat >>> (8 * ((x.toNat - tryFree) % 4)))
  else if exIn x.toNat then frameByte exVals (x.toNat - poolAddr) else 0

def exSys : SysRegs :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- At the first word of `try_free_frame`, at EL1h, the MMU off. -/
def exState : XState :=
  ⟨{ R := fun (i : Fin 31) => if i.val = 0 then exPa.toBitVec else 0,
     SP_EL0 := 0, SP_EL1 := BitVec.ofNat 64 exS, PC := BitVec.ofNat 64 (tryFree + 4 * 0),
     PSTATE := { N := false, Z := false, C := false, V := false, D := false, A := false, I := false, F := false,
       EL := .EL1, SPSel := true, IL := false },
     sys := exSys, mem := exMem, excl := .none, tlb := [] }, fun _ => 0⟩

def exSt : Frame.St := { POOL := exPool, mem := fun x => UInt8.ofNat (exMem (BitVec.ofNat 64 x)).toNat }

def exW (x : Nat) : Prop := Own poolAddr exS x ∨ (0x50000000 ≤ x ∧ x < 0x50000008)

theorem exMem_code (k j : Nat) (hk : k < 71) (hj : j < 4) :
    exMem (BitVec.ofNat 64 (tryFree + 4 * k + j)) = BitVec.ofNat 8 ((wordAt tryFreeFrameCode k).toNat >>> (8 * j)) := by
  have ht : tryFree < 2 ^ 32 := by decide
  have e : (BitVec.ofNat 64 (tryFree + 4 * k + j)).toNat = tryFree + 4 * k + j := toNat_ofNat_lt (by omega)
  have e1 : (tryFree + 4 * k + j - tryFree) / 4 = k := by omega
  have e2 : (tryFree + 4 * k + j - tryFree) % 4 = j := by omega
  unfold exMem
  rw [e, if_pos (show exCode _ from ⟨by omega, by omega⟩), e1, e2]

theorem exCodeOk : CodeOk exState.core exW tryFree tryFreeFrameCode := by
  have hl : tryFreeFrameCode.length = 71 := rfl
  refine ⟨fun k hk => ?_, by decide, by decide, fun x h1 h2 hx => ?_, fun k hk => ?_⟩
  · rw [hl] at hk
    have h := Arm64.readLE_bytes exMem (tryFree + 4 * k) (wordAt tryFreeFrameCode k).toNat 4
      (fun j hj => exMem_code k j hk hj) 4 0 (by decide)
    rw [Nat.add_zero, Nat.mul_zero, Nat.shiftRight_zero] at h
    exact h.trans (BitVec.toNat_mod _)
  · rw [hl] at h2
    have a1 : tryFree + 4 * 71 ≤ poolAddr := by decide
    have a2 : poolAddr + 0x4030 ≤ exS - 16 := by decide
    have a3 : exS ≤ 0x50000000 := by decide
    rcases hx with (h | h) | h <;> omega
  · rw [hl] at hk
    have ht : tryFree < 2 ^ 32 := by decide
    exact idAt_mmu_off _ _ _ _ rfl (by rw [toNat_ofNat_lt (by omega)]; omega)

theorem exPrefix : Prefix exMem poolAddr 0x4030 (frameByte exVals) := by
  intro j hj
  have hp : poolAddr < 2 ^ 32 := by decide
  have a1 : tryFree + 4 * 71 ≤ poolAddr := by decide
  have e : (BitVec.ofNat 64 (poolAddr + j)).toNat = poolAddr + j := toNat_ofNat_lt (by omega)
  unfold exMem
  rw [e, if_neg (show ¬exCode _ from fun h => by have := h.2; omega), if_pos (show exIn _ from ⟨by omega, by omega⟩),
    Nat.add_sub_cancel_left]

theorem exSlot (i : Nat) (hi : i < 2054) (A : Nat) (hA : poolAddr + 8 * i = A) :
    readLE exMem (BitVec.ofNat 64 A) 8 = (exVals i).toNat := by
  rw [← hA]
  exact readLE_frame exPrefix i (by omega)

theorem exPoolAt : PoolAt exState.core.mem poolAddr exSt.POOL := by
  refine ⟨?_, ⟨fun i hi => ?_, exSlot 2049 (by decide) _ rfl, exSlot 2050 (by decide) _ rfl, exSlot 2051 (by decide) _ rfl,
    exSlot 2052 (by decide) _ rfl, exSlot 2053 (by decide) _ rfl⟩⟩
  · have h := Arm64.readLE_bytes exMem poolAddr 0 1 (fun j hj => by
      have e : j = 0 := by omega
      rw [e]
      exact exPrefix 0 (by decide)) 1 0 (by decide)
    exact h
  · refine (exSlot (i + 1) (by omega) _ (by omega)).trans ?_
    show (exVals (i + 1)).toNat = (if i = 1024 then (1 : UInt64) else 0).toNat
    unfold exVals
    by_cases e : i = 1024
    · rw [if_pos e, if_pos (show i + 1 = 1025 by omega)]
      rfl
    · rw [if_neg e, if_neg (show ¬i + 1 = 1025 by omega), if_neg (show ¬i + 1 = 2049 by omega),
        if_neg (show ¬i + 1 = 2050 by omega), if_neg (show ¬i + 1 = 2051 by omega), if_neg (show ¬i + 1 = 2053 by omega)]
      rfl

theorem exUsed (a : Nat) (h : Frame.InRam bc a) (hu : Frame.usedBit bc exPool a = true) : a = 0x50000000 := by
  have hu' : Nat.testBit (if (a - 0x40000000) / 4096 / 64 = 1024 then (1 : UInt64) else 0).toNat
      ((a - 0x40000000) / 4096 % 64) = true := hu
  have h1 : a % 4096 = 0 := h.1
  have h2 : 0x40000000 ≤ a := h.2.1
  by_cases e : (a - 0x40000000) / 4096 / 64 = 1024
  · rw [if_pos e] at hu'
    have h3 := FrameBits.testBit_two_pow 0 ((a - 0x40000000) / 4096 % 64)
    have h4 : decide ((a - 0x40000000) / 4096 % 64 = 0) = true := h3.symm.trans hu'
    have h5 := of_decide_eq_true h4
    omega
  · rw [if_neg e] at hu'
    exact (Bool.false_ne_true ((FrameBits.testBit_zero_left _).symm.trans hu')).elim

theorem exInv : Frame.PoolInv bc exPool :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ => by decide, fun _ => by decide,
    fun _ => by decide, fun a h hu => by
      rw [exUsed a h hu]
      decide⟩

theorem exHanded (a : Nat) (h : Frame.HandedOut exPool a) : a = 0x50000000 := by
  have h1 : a % 4096 = 0 := h.1
  have h2 : 0x50000000 ≤ a := h.2.1
  have h3 : a < 0x50001000 := h.2.2
  omega

theorem exId (acc : AccType) (x : Nat) (hx : x < 2 ^ 32) : IdAt exState.core exW acc (BitVec.ofNat 64 x) :=
  idAt_mmu_off _ _ _ _ rfl (by rw [toNat_ofNat_lt (by omega)]; omega)

theorem exOwn_lt (x : Nat) (h : Own poolAddr exS x) : x < 2 ^ 32 := by
  have a1 : poolAddr + 0x4030 ≤ 2 ^ 32 := by decide
  have a2 : exS ≤ 2 ^ 32 := by decide
  rcases h with h | h <;> omega

theorem exRam : RamAt (Own poolAddr exS) exState.core.mem exSt.mem := fun x _ _ => by
  show (exMem (BitVec.ofNat 64 x)).toNat = (UInt8.ofNat (exMem (BitVec.ofNat 64 x)).toNat).toNat
  rw [UInt8.toNat_ofNat]
  exact (BitVec.toNat_mod _).symm

theorem exFr (a : Nat) (h : Frame.HandedOut exSt.POOL a) (x : Nat) (hx : a ≤ x ∧ x < a + 8) :
    exW x ∧ ¬Own poolAddr exS x := by
  rw [exHanded a h] at hx
  refine ⟨Or.inr hx, fun ho => ?_⟩
  have a1 : poolAddr + 0x4030 ≤ 0x50000000 := by decide
  have a2 : exS ≤ 0x50000000 := by decide
  rcases ho with h | h <;> omega

/-- `FreePre` holds in `exState`, for an allocated frame. -/
theorem exPre : FreePre exState.core exW exState exS exSt exPa :=
  ⟨⟨ctx_refl _ _, rfl, exCodeOk, rfl, rfl, rfl⟩, rfl, by decide, by decide, by decide, Or.inr (by decide),
    fun _ h => Or.inl h, fun x h => exId _ x (exOwn_lt x h), fun x h => exId _ x (exOwn_lt x h), rfl, exPoolAt,
    exRam, exInv, exFr, fun a h => by
      rw [exHanded a h]
      exact exId _ _ (by decide)⟩

theorem exLive : Frame.Live bc exPool exPa.toNat := ⟨⟨by decide, by decide, by decide⟩, by decide⟩

/-- The bytes run in that state return 2 (`Ok`), and the frame is free. -/
theorem exRun : ∃ n z p, xrun n exState = .normal z ∧ z.core.rX 0 = BitVec.ofNat 64 2 ∧ PoolAt z.core.mem poolAddr p ∧
    Frame.Free bc p exPa.toNat := by
  obtain ⟨n, z, res, st', _, ht, hx, ho, hp, _, _⟩ := try_free_frame_bin exPre
  obtain ⟨st2, h2, hf, _⟩ := Frame.try_free_frame_live (Frame.virt_ok .wrap) (st := exSt) exInv exLive (Or.inl rfl)
  have e := Rust.ok_inj (ht.symm.trans h2)
  have e1 : res = .ok () := congrArg Prod.fst e
  have e2 : st' = st2 := congrArg Prod.snd e
  subst e2
  rw [e1] at ho
  exact ⟨n, z, _, hx, ho.x0, hp, hf⟩

end PtOs.FrameBin.Check

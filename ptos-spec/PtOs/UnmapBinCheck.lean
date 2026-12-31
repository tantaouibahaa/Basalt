/-!
# The hypotheses of `unmap_bin` can be met

For every state of the translated kernel that refines the model (`Rel`,
which every step of the isolation proof keeps), every live address space
and every address, there is a machine state in which `UmPre` holds
(`um_exists`): the MMU off, the two functions at their addresses, and
`POOL`, the `AddressSpace` and the page tables in memory. The one
condition is pt-os's layout: the pool starts at or after `__heap_start`.
-/

import PtOs.UnmapBin

namespace PtOs.FrameBin.UmCheck

open Arm64 PtOs.Mmu PtOs.MmuBits

def exQ : Nat := 0x40140000
def exS : Nat := 0x40150000
/-- `__heap_start`. -/
def heap : Nat := 0x40171000

/-- `POOL` as 64-bit slots from its lock on. -/
def poolV (q : Frame.Pool) (i : Nat) : BitVec 64 :=
  if i = 0 then 0 else if i = 2049 then q.start.toBitVec else if i = 2050 then q.«end».toBitVec else
    if i = 2051 then q.bump.toBitVec else if i = 2052 then q.free_list.toBitVec else if i = 2053 then q.free.toBitVec else
      (q.used (i - 1)).toBitVec

/-- The `AddressSpace` as 64-bit slots. -/
def selfV (a : AddressSpace) (i : Nat) : BitVec 64 :=
  if i = 0 then a.l1.toBitVec else if i = 1 then a.pages.toBitVec else BitVec.ofNat 64 a.asid.toNat

abbrev inT (x : Nat) : Prop := tryFree ≤ x ∧ x < tryFree + 4 * 71
abbrev inU (x : Nat) : Prop := unmapB ≤ x ∧ x < unmapB + 4 * 61
abbrev inP (x : Nat) : Prop := poolAddr ≤ x ∧ x < poolAddr + 0x4030
abbrev inQ (x : Nat) : Prop := exQ ≤ x ∧ x < exQ + 24

def codeByte (ws : List (BitVec 32)) (B x : Nat) : BitVec 8 :=
  BitVec.ofNat 8 ((wordAt ws ((x - B) / 4)).toNat >>> (8 * ((x - B) % 4)))

def exMem (st : Mmu.St) (a : AddressSpace) (x : BitVec 64) : BitVec 8 :=
  if inT x.toNat then codeByte tryFreeFrameCode tryFree x.toNat
  else if inU x.toNat then codeByte addressSpaceUnmapCode unmapB x.toNat
  else if inP x.toNat then frameByte (poolV st.POOL) (x.toNat - poolAddr)
  else if inQ x.toNat then frameByte (selfV a) (x.toNat - exQ)
  else armMem st.mem x

def exSys : SysRegs :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- At the first word of `unmap`, at EL1h, the MMU off. -/
def exState (st : Mmu.St) (a : AddressSpace) (va : UInt64) : XState :=
  ⟨{ R := fun (i : Fin 31) => if i.val = 0 then BitVec.ofNat 64 exQ else if i.val = 1 then va.toBitVec else 0,
     SP_EL0 := 0, SP_EL1 := BitVec.ofNat 64 exS, PC := BitVec.ofNat 64 (unmapB + 4 * 0),
     PSTATE := { N := false, Z := false, C := false, V := false, D := false, A := false, I := false, F := false,
       EL := .EL1, SPSel := true, IL := false },
     sys := exSys, mem := exMem st a, excl := .none, tlb := [] }, fun _ => 0⟩

/-- Everything but the code may be written. -/
def exW (x : Nat) : Prop := ¬inT x ∧ ¬inU x
def exX (x : Nat) : Prop := x < heap

theorem lay : tryFree + 4 * 71 ≤ unmapB ∧ unmapB + 4 * 61 ≤ poolAddr ∧ poolAddr + 0x4030 ≤ exQ ∧ exQ + 24 ≤ exS - 64 ∧
    64 ≤ exS ∧ exS ≤ heap ∧ heap < 2 ^ 32 := by decide

theorem uown_lay {x : Nat} (h : UOwn exS exQ x) : unmapB + 4 * 61 ≤ x ∧ x < heap := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lay
  rcases h with h | h | h <;> omega

theorem nat64 {x : Nat} (h : x < heap) : (BitVec.ofNat 64 x).toNat = x := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lay
  exact toNat_ofNat_lt (by omega)

section
variable (st : Mmu.St) (a : AddressSpace) (va : UInt64)

theorem exId (acc : AccType) (x : Nat) (hx : x < 2 ^ 48) : IdAt (exState st a va).core exW acc (BitVec.ofNat 64 x) :=
  idAt_mmu_off _ _ _ _ rfl (by rw [toNat_ofNat_lt (by omega)]; exact hx)

theorem codeT : CodeOk (exState st a va).core exW tryFree tryFreeFrameCode := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lay
  have hl : tryFreeFrameCode.length = 71 := rfl
  refine ⟨fun k hk => ?_, by decide, by decide, fun x h1 h2 hx => hx.1 ⟨h1, by rw [hl] at h2; exact h2⟩, fun k hk => ?_⟩
  · rw [hl] at hk
    have h := Arm64.readLE_bytes (exMem st a) (tryFree + 4 * k) (wordAt tryFreeFrameCode k).toNat 4 (fun j hj => by
      unfold exMem codeByte
      rw [nat64 (show tryFree + 4 * k + j < heap by omega), if_pos (show inT _ from ⟨by omega, by omega⟩),
        show (tryFree + 4 * k + j - tryFree) / 4 = k by omega, show (tryFree + 4 * k + j - tryFree) % 4 = j by omega]) 4 0 (by decide)
    rw [Nat.add_zero, Nat.mul_zero, Nat.shiftRight_zero] at h
    exact h.trans (BitVec.toNat_mod _)
  · rw [hl] at hk
    exact exId st a va _ _ (by omega)

theorem codeU : CodeOk (exState st a va).core exW unmapB addressSpaceUnmapCode := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lay
  have hl : addressSpaceUnmapCode.length = 61 := rfl
  refine ⟨fun k hk => ?_, by decide, by decide, fun x h1 h2 hx => hx.2 ⟨h1, by rw [hl] at h2; exact h2⟩, fun k hk => ?_⟩
  · rw [hl] at hk
    have h := Arm64.readLE_bytes (exMem st a) (unmapB + 4 * k) (wordAt addressSpaceUnmapCode k).toNat 4 (fun j hj => by
      unfold exMem codeByte
      rw [nat64 (show unmapB + 4 * k + j < heap by omega), if_neg (show ¬inT _ from fun h => by have := h.2; omega),
        if_pos (show inU _ from ⟨by omega, by omega⟩),
        show (unmapB + 4 * k + j - unmapB) / 4 = k by omega, show (unmapB + 4 * k + j - unmapB) % 4 = j by omega]) 4 0 (by decide)
    rw [Nat.add_zero, Nat.mul_zero, Nat.shiftRight_zero] at h
    exact h.trans (BitVec.toNat_mod _)
  · rw [hl] at hk
    exact exId st a va _ _ (by omega)

theorem preP : Prefix (exMem st a) poolAddr 0x4030 (frameByte (poolV st.POOL)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lay
  intro j hj
  unfold exMem
  rw [nat64 (show poolAddr + j < heap by omega), if_neg (show ¬inT _ from fun h => by have := h.2; omega),
    if_neg (show ¬inU _ from fun h => by have := h.2; omega), if_pos (show inP _ from ⟨by omega, by omega⟩), Nat.add_sub_cancel_left]

theorem preQ : Prefix (exMem st a) exQ 24 (frameByte (selfV a)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lay
  intro j hj
  unfold exMem
  rw [nat64 (show exQ + j < heap by omega), if_neg (show ¬inT _ from fun h => by have := h.2; omega),
    if_neg (show ¬inU _ from fun h => by have := h.2; omega), if_neg (show ¬inP _ from fun h => by have := h.2; omega),
    if_pos (show inQ _ from ⟨by omega, by omega⟩), Nat.add_sub_cancel_left]

theorem slotP (i : Nat) (hi : i < 2054) (A : Nat) (hA : poolAddr + 8 * i = A) :
    readLE (exMem st a) (BitVec.ofNat 64 A) 8 = (poolV st.POOL i).toNat := by
  rw [← hA]
  exact readLE_frame (preP st a) i (by omega)

theorem poolOk : PoolAt (exMem st a) poolAddr st.POOL := by
  refine ⟨?_, ⟨fun i hi => ?_, slotP st a 2049 (by decide) _ rfl, slotP st a 2050 (by decide) _ rfl, slotP st a 2051 (by decide) _ rfl,
    slotP st a 2052 (by decide) _ rfl, slotP st a 2053 (by decide) _ rfl⟩⟩
  · exact Arm64.readLE_bytes (exMem st a) poolAddr 0 1 (fun j hj => by
      have e : j = 0 := by omega
      rw [e]
      exact preP st a 0 (by decide)) 1 0 (by decide)
  · refine (slotP st a (i + 1) (by omega) _ (by omega)).trans ?_
    unfold poolV
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      Nat.add_sub_cancel]
    rfl

theorem selfOk : SelfAt (exMem st a) exQ a := by
  refine ⟨readLE_frame (preQ st a) 0 (by decide), readLE_frame (preQ st a) 1 (by decide), ?_⟩
  have ha := a.asid.toNat_lt
  have h := Arm64.readLE_bytes (exMem st a) (exQ + 16) a.asid.toNat 1 (fun j hj => by
    have e : j = 0 := by omega
    rw [e]
    refine (preQ st a 16 (by decide)).trans ?_
    show BitVec.ofNat 8 ((BitVec.ofNat 64 a.asid.toNat).toNat >>> 0) = _
    rw [toNat_ofNat_lt (Nat.lt_of_lt_of_le ha (by decide))]) 1 0 (by decide)
  rw [Nat.add_zero, Nat.mul_zero, Nat.shiftRight_zero] at h
  exact h.trans (Nat.mod_eq_of_lt ha)

theorem ramOk : RamAt exX (exMem st a) st.mem := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lay
  intro x hx hn
  have hn' : heap ≤ x := Nat.le_of_not_lt hn
  rw [← armMem_byte st.mem hx]
  unfold exMem
  rw [toNat_ofNat_lt hx, if_neg (show ¬inT _ from fun h => by have := h.2; omega),
    if_neg (show ¬inU _ from fun h => by have := h.2; omega), if_neg (show ¬inP _ from fun h => by have := h.2; omega),
    if_neg (show ¬inQ _ from fun h => by have := h.2; omega)]

end

/-- **`UmPre` can be met** in every refined state, for every live address
space and every address. -/
theorem um_exists {c : Mmu.Ctx} {σ : Sys} {st : Mmu.St} {s : State} {p : Nat} {P : Proc} {self : AddressSpace}
    (hr : Mmu.Rel c σ st s) (hh : Handle σ p P self) (hc : c.frame = bc) (hs : heap ≤ st.POOL.start.toNat) (va : UInt64) :
    UmPre (exState st self va).core exW exX (exState st self va) exS exQ c σ s p P self st va := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lay
  have ok := hr.good.inv.procs p P hh.live
  have ge : ∀ F : Nat, (σ.owner F).belongs p = true → heap ≤ F * 4096 := fun F hF => Nat.le_trans hs (hr.live F p hF).1.2.1
  have lt : ∀ F : Nat, (σ.owner F).belongs p = true → F * 4096 + 4096 ≤ 2 ^ 48 := fun F hF => by
    have h1 := (hr.live F p hF).1.2.2
    have h2 := (hr.live F p hF).1.2.1
    have h3 := hr.pool.handed_ram (Nat.lt_of_le_of_lt h2 h1)
    rw [hc] at h3
    have h4 : bc.RAM_END.toNat ≤ 2 ^ 47 := by decide
    omega
  have hk := vaK_lt va.toNat
  have wr : ∀ x : Nat, heap ≤ x → exW x := fun x hx => ⟨fun h => by have := h.2; omega, fun h => by have := h.2; omega⟩
  refine ⟨⟨ctx_refl _ _, rfl, codeU st self va, rfl, rfl, rfl⟩, codeT st self va, rfl, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, fun x hx => (uown_lay hx).2,
    fun x hx => ⟨fun h => by have := h.2; have := (uown_lay hx).1; omega, fun h => by have := h.2; have := (uown_lay hx).1; omega⟩,
    fun x hx => exId st self va _ _ (by have := (uown_lay hx).2; omega), fun x hx => exId st self va _ _ (by have := (uown_lay hx).2; omega),
    rfl, rfl, selfOk st self, poolOk st self, ramOk st self, hc, hr, hh, ?_, ?_, ?_, ?_⟩
  · intro F hF x hx hn
    have h1 := ge F hF
    have h2 : x < heap := hn
    omega
  · intro F hF i hi
    have h1 := lt F hF
    exact exId st self va _ _ (by omega)
  · intro t ht
    have b : (σ.owner t).belongs p = true := by rw [ok.l3_own _ _ ht]; exact belongs_self_l3 p _
    have h1 := lt t b
    have h2 := ge t b
    have e : slotA t va.toNat = t * 4096 + vaK va.toNat * 8 := rfl
    exact ⟨fun x hx => wr x (by omega), exId st self va _ _ (by omega)⟩
  · intro f q hf
    have b : (σ.owner f).belongs p = true := by rw [ok.page_own _ _ _ _ hf]; exact belongs_self_user p
    have h1 := lt f b
    have h2 := ge f b
    exact ⟨fun x hx => wr x (by omega), exId st self va _ _ (by omega)⟩

end PtOs.FrameBin.UmCheck

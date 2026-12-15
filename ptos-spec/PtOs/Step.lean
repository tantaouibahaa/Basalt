/-!
# EL0 stores stay in the running process's frames

The isolation theorem is about translations. A store writes bytes: an
aligned store of `n` bytes writes `pa, …, pa + n - 1` after translating
only `va`, and an unaligned one translates every byte (`memWrite`,
`writeBytesSplit`). `memWrite_in`: through a translator whose write
translations land at the page offset of `va` in frames satisfying `F`
(`WritesTo`), a store of a size dividing 4 KiB (every size the decoder
produces: 1, 2, 4, 8 bytes, `Arm64.Proofs.decode_sizes`) changes only
bytes in such frames, and no register; `writeLE_in` is the same for the
aligned write of a store-exclusive. With address space `p` loaded at EL0
every allowed translator has this property for `p`'s frames
(`writesTo_el0`), hence `memWrite_confined`.
-/

import PtOs.Isolation

namespace PtOs

open Arm64
open Arm64.Proofs

/-- `(x - a).toNat < n` with `a` well below `2^64`: `x = a + off`. -/
theorem sub_mod_small {M P X off n : Nat} (hX : X < M) (hP : P + 4096 ≤ M) (hoff : (M - P + X) % M = off)
    (hn : off < n) (hn4 : n ≤ 4096) : X = P + off := by
  by_cases hXP : P ≤ X
  · have e : M - P + X = (X - P) + M * 1 := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show X - P < M by omega)] at hoff
    omega
  · have e : (M - P + X) % M = M - P + X := Nat.mod_eq_of_lt (show M - P + X < M by omega)
    rw [e] at hoff
    omega

theorem two_pow_48_le : (2 : Nat) ^ 48 + 4096 ≤ 2 ^ 64 := by
  have h2 : (4096 : Nat) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide : 12 ≤ 48)
  have h3 : (2 : Nat) ^ 48 + 2 ^ 48 = 2 ^ 49 := by rw [← Nat.mul_two, ← Nat.pow_succ]
  have h4 : (2 : Nat) ^ 49 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide : 49 ≤ 64)
  have h5 : (2 : Nat) ^ 48 + 2 ^ 48 ≤ 2 ^ 64 := by
    rw [h3]
    exact h4
  exact Nat.le_trans (Nat.add_le_add_left _ h2) h5

/-- An aligned write of `n` bytes at `pa = f * 4096 + o` with
`o + n ≤ 4096` changes only bytes of frame `f`. -/
theorem writeLE_frame {mem : BitVec 64 → BitVec 8} {pa : BitVec 64} {v n f o : Nat} (hpa : pa.toNat = f * 4096 + o)
    (hon : o + n ≤ 4096) (h48 : pa.toNat < 2 ^ 48) (x : BitVec 64) (hx : ¬writeLE mem pa v n x = mem x) :
    x.toNat / 4096 = f := by
  unfold writeLE at hx
  by_cases hoff : (x - pa).toNat < n
  · have e := BitVec.toNat_sub x pa
    have hX := BitVec.isLt x
    have hP : pa.toNat + 4096 ≤ 2 ^ 64 := Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt h48) 4096) two_pow_48_le
    have hxe := sub_mod_small hX hP e.symm hoff (by omega)
    rw [hxe, hpa]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact absurd (if_neg hoff) hx

/-- `va % n = 0` with `n ∣ 4096`: an aligned access stays in its page. -/
theorem aligned_in_page {va n k : Nat} (hk : n * k = 4096) (hn : 0 < n) (hva : va % n = 0) : va % 2 ^ 12 + n ≤ 4096 := by
  have e12 : (2 : Nat) ^ 12 = n * k := hk.symm
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.mul_zero] at hk
      cases hk
    · exact h
  rw [e12, mod_mul_split va n k hn hk0, hva, Nat.zero_add]
  have hq : va / n % k + 1 ≤ k := Nat.mod_lt _ hk0
  have := Nat.mul_le_mul_left n hq
  rw [Nat.left_distrib, Nat.mul_one, hk] at this
  exact this

theorem res_cases {α : Type} (r : Res α) : (∃ a, r = .ok a) ∨ ∃ e, r = .exc e := by
  cases r with
  | ok a => exact Or.inl ⟨a, rfl⟩
  | exc e => exact Or.inr ⟨e, rfl⟩

theorem tr_cases (r : TransResult) : (∃ pa dev, r = .ok pa dev) ∨ ∃ f, r = .fault f := by
  cases r with
  | ok pa dev => exact Or.inl ⟨pa, dev, rfl⟩
  | fault f => exact Or.inr ⟨f, rfl⟩

/-- The bytes an unaligned store writes one by one. -/
theorem writeBytesSplit_confined {tr : Translator} {A : BitVec 64 → Prop}
    (htr : ∀ (va pa : BitVec 64) (dev : Bool), tr .WRITE va = .ok pa dev → A pa) :
    ∀ (n : Nat) (mem m' : BitVec 64 → BitVec 8) (va : BitVec 64) (v : Nat),
      writeBytesSplit tr mem va v n = .ok m' → ∀ x, ¬m' x = mem x → A x := by
  intro n
  induction n with
  | zero =>
    intro mem m' va v h x hx
    have hm : mem = m' := by injection h
    rw [hm] at hx
    exact absurd rfl hx
  | succ n ih =>
    intro mem m' va v h x hx
    rcases tr_cases (tr .WRITE va) with ⟨pa, dev, hw⟩ | ⟨f, hw⟩
    · have e : writeBytesSplit tr mem va v (n + 1) =
          (if dev then (Res.exc (.DATA_ABORT ⟨.ALIGNMENT, 0, va, .WRITE⟩) : Res (BitVec 64 → BitVec 8))
           else writeBytesSplit tr (write8 mem pa (BitVec.ofNat 8 v)) (va + 1) (v / 256) n) := by
        unfold writeBytesSplit
        rw [hw]
      rw [e] at h
      by_cases hd : dev = true
      · rw [if_pos hd] at h
        cases h
      · rw [if_neg hd] at h
        by_cases h1 : m' x = write8 mem pa (BitVec.ofNat 8 v) x
        · have h2 : ¬write8 mem pa (BitVec.ofNat 8 v) x = mem x := by
            intro h3
            exact hx (h1.trans h3)
          by_cases hxa : x = pa
          · rw [hxa]
            exact htr va pa dev hw
          · exact absurd (if_neg hxa) h2
        · exact ih _ _ _ _ h x h1
    · have e : writeBytesSplit tr mem va v (n + 1) = (Res.exc (.DATA_ABORT f) : Res (BitVec 64 → BitVec 8)) := by
        unfold writeBytesSplit
        rw [hw]
      rw [e] at h
      cases h

/-- Every write translation of `tr` lands at the page offset of the
virtual address in a frame satisfying `F` (below 2^36). -/
def WritesTo (tr : Translator) (F : Nat → Prop) : Prop :=
  ∀ (va pa : BitVec 64) (dev : Bool), tr .WRITE va = .ok pa dev →
    ∃ f, F f ∧ f < 2 ^ (36 : Nat) ∧ pa.toNat = f * 4096 + va.toNat % 2 ^ (12 : Nat)

theorem frame_of_off {f o : Nat} (ho : o < 4096) : (f * 4096 + o) / 4096 = f :=
  Nat.div_eq_of_lt_le (by omega) (by omega)

theorem pa_lt_48 {f o : Nat} (hf : f < 2 ^ 36) (ho : o < 4096) : f * 4096 + o < 2 ^ 48 := by
  have h1 : (f + 1) * 4096 ≤ 2 ^ 36 * 4096 := Nat.mul_le_mul_right 4096 hf
  have h2 : (f + 1) * 4096 = f * 4096 + 4096 := Nat.succ_mul f 4096
  rw [h2, two_pow_48] at h1
  have key : ∀ M : Nat, f * 4096 + 4096 ≤ M → f * 4096 + o < M := fun M h => by omega
  exact key _ h1

/-- An aligned write at an address `tr` gives for writing (a store, or a
store-exclusive) changes only bytes of that frame. -/
theorem writeLE_in {tr : Translator} {F : Nat → Prop} (htr : WritesTo tr F) {mem : BitVec 64 → BitVec 8}
    {va pa : BitVec 64} {dev : Bool} {bytes k v : Nat} (hw : tr .WRITE va = .ok pa dev) (hk : bytes * k = 4096)
    (hb : 0 < bytes) (hal : va.toNat % bytes = 0) : ∀ x, ¬writeLE mem pa v bytes x = mem x → F (x.toNat / 4096) := by
  obtain ⟨f, hf, hfl, hpa⟩ := htr va pa dev hw
  have hon := aligned_in_page hk hb hal
  have hr : va.toNat % 2 ^ 12 < 4096 := Nat.mod_lt _ (Nat.two_pow_pos 12)
  have hf48 : pa.toNat < 2 ^ 48 := by
    rw [hpa]
    exact pa_lt_48 hfl hr
  intro x hx
  rw [writeLE_frame hpa (by omega) hf48 x hx]
  exact hf

/-- A store of a size dividing 4 KiB through a translator whose writes
land in frames satisfying `F` changes only the memory, and only bytes in
such frames. -/
theorem memWrite_in {tr : Translator} {F : Nat → Prop} (htr : WritesTo tr F) {s s' : State} {va : BitVec 64}
    {bytes k v : Nat} {force : Bool} (hk : bytes * k = 4096) (hb : 0 < bytes) (h : memWrite tr s va bytes v force = .ok s') :
    s'.sys = s.sys ∧ s'.tlb = s.tlb ∧ s'.PSTATE = s.PSTATE ∧ ∀ x, ¬s'.mem x = s.mem x → F (x.toNat / 4096) := by
  unfold memWrite at h
  rcases opt_cases (alignFault s va bytes force .WRITE) with ha | ⟨e, ha⟩
  · rw [ha] at h
    by_cases hal : (va.toNat % bytes == 0) = true
    · rw [if_pos hal] at h
      rcases tr_cases (tr .WRITE va) with ⟨pa, dev, hw⟩ | ⟨f, hw⟩
      · rw [hw] at h
        have hs : { s with mem := writeLE s.mem pa v bytes } = s' := by injection h
        subst hs
        exact ⟨rfl, rfl, rfl, writeLE_in htr hw hk hb (Nat.eq_of_beq_eq_true _ _ hal)⟩
      · rw [hw] at h
        cases h
    · rw [if_neg hal] at h
      rcases res_cases (writeBytesSplit tr s.mem va v bytes) with ⟨m, hm⟩ | ⟨e, hm⟩
      · rw [hm] at h
        have hs : { s with mem := m } = s' := by injection h
        subst hs
        refine ⟨rfl, rfl, rfl, ?_⟩
        refine writeBytesSplit_confined (A := fun x => F (x.toNat / 4096)) ?_ bytes s.mem m va v hm
        intro va' pa dev hw
        obtain ⟨f, hf, _, hpa⟩ := htr va' pa dev hw
        show F (pa.toNat / 4096)
        rw [hpa, frame_of_off (Nat.mod_lt _ (Nat.two_pow_pos 12))]
        exact hf
      · rw [hm] at h
        cases h
  · rw [ha] at h
    cases h

/-- With `p` loaded at EL0, every write translation of an allowed
translator lands in a frame of `p`. -/
theorem writesTo_el0 {σ : Sys} {s : State} {p : Nat} {P : Proc} {tr : Translator} (hg : Good σ s)
    (hel : s.PSTATE.EL = .EL0) (hp : σ.procs p = .some P) (ht : s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid)
    (htr : AllowedTranslator s tr) : WritesTo tr (fun f => σ.owner f = .user p) :=
  fun _ _ _ hw => el0_isolation_offset hg hel hp ht htr hw

/-- **Stores.** At EL0 with `p` loaded, a store through any allowed
translator changes only the memory, and only bytes in frames `p` owns. -/
theorem memWrite_confined {σ : Sys} {s s' : State} {p : Nat} {P : Proc} {tr : Translator} {va : BitVec 64}
    {bytes k v : Nat} {force : Bool} (hg : Good σ s) (hel : s.PSTATE.EL = .EL0) (hp : σ.procs p = .some P)
    (ht : s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (htr : AllowedTranslator s tr) (hk : bytes * k = 4096)
    (hb : 0 < bytes) (h : memWrite tr s va bytes v force = .ok s') :
    s'.sys = s.sys ∧ s'.tlb = s.tlb ∧ s'.PSTATE = s.PSTATE ∧
      ∀ x, ¬s'.mem x = s.mem x → σ.owner (x.toNat / 4096) = .user p :=
  memWrite_in (writesTo_el0 hg hel hp ht htr) hk hb h

end PtOs

/-!
# The TLB invariant

The model's TLB (`State.tlb`) may hold any entry a walk once produced,
however stale, until a TLBI removes it, and a lookup may use any matching
entry (`LookupChoice`). `TlbOk σ s.tlb` says every cached entry is still
harmless in the abstract state `σ`:

* a global entry (`nG = 0`) is a kernel entry (`KEntry`: no EL0 access,
  UXN, outside the user window, PXN except as a page of the kernel's code), and
* a non-global entry is tagged with an ASID `a` in 1..255 that is still
  allocated, and if a live address space has ASID `a`, the entry is a
  translation of one of its pages, to the frame the page has now
  (`UEntry`).

An entry of a destroyed address space may survive until its ASID is
freed (`asid_free` flushes it, `src/arch/mmu.rs:308-317`); since no live
address space has that ASID meanwhile, no lookup can use it. Unmapping a
page breaks the invariant for that page's entries, and the `TLBI VAE1`
of `tlb_flush_page` (`mmu.rs:243-247`) restores it.
-/

import PtOs.AddressSpace

namespace PtOs

open Arm64
open Arm64.Proofs

/-! ## A walk's entry is for the walked address -/

theorem leafEntry_va {d : BitVec 64} {level : Nat} {va : BitVec 64} {asid : BitVec 16} {a0 a1 x0 x1 : Bool}
    {e : TlbEntry} (h : leafEntry d level va asid a0 a1 x0 x1 = .ok e) : e.va = va := by
  rw [leafEntry_ok h]

theorem walkLevel_succ_eq {mem : BitVec 64 → BitVec 8} {va : BitVec 64} {asid : BitVec 16} {hpd : Bool}
    {fuel level table idxBits : Nat} {a0 a1 x0 x1 : Bool} {d : BitVec 64}
    (hd : readDesc mem (BitVec.ofNat 64 (table + (va.toNat >>> blockBits level) % 2 ^ idxBits * 8)) = d) :
    walkLevel mem va asid hpd (fuel + 1) level table idxBits a0 a1 x0 x1 =
      if !bit d 0 then .fault .TRANSLATION level
      else if level == 3 then (if bit d 1 then leafEntry d 3 va asid a0 a1 x0 x1 else .fault .TRANSLATION 3)
      else if !bit d 1 then (if level == 0 then .fault .TRANSLATION 0 else leafEntry d level va asid a0 a1 x0 x1)
      else walkLevel mem va asid hpd fuel (level + 1) (fld d 12 36 * 4096) 9
        (a0 || (!hpd && bit d 61)) (a1 || (!hpd && bit d 62)) (x0 || (!hpd && bit d 60)) (x1 || (!hpd && bit d 59)) := by
  rw [← hd]
  rfl

theorem walkLevel_va {mem : BitVec 64 → BitVec 8} {va : BitVec 64} {asid : BitVec 16} {hpd : Bool} {e : TlbEntry} :
    ∀ (fuel level table idxBits : Nat) (a0 a1 x0 x1 : Bool),
      walkLevel mem va asid hpd fuel level table idxBits a0 a1 x0 x1 = .ok e → e.va = va := by
  intro fuel
  induction fuel with
  | zero => intro level table idxBits a0 a1 x0 x1 h; cases h
  | succ n ih =>
    intro level table idxBits a0 a1 x0 x1 h
    obtain ⟨d, hd⟩ : ∃ d, readDesc mem (BitVec.ofNat 64 (table + (va.toNat >>> blockBits level) % 2 ^ idxBits * 8)) = d :=
      ⟨_, rfl⟩
    rw [walkLevel_succ_eq hd] at h
    by_cases h0 : (!bit d 0) = true
    · rw [if_pos h0] at h
      cases h
    · rw [if_neg h0] at h
      by_cases h3 : (level == 3) = true
      · rw [if_pos h3] at h
        by_cases h1 : bit d 1 = true
        · rw [if_pos h1] at h
          exact leafEntry_va h
        · rw [if_neg h1] at h
          cases h
      · rw [if_neg h3] at h
        by_cases h1 : (!bit d 1) = true
        · rw [if_pos h1] at h
          by_cases hz : (level == 0) = true
          · rw [if_pos hz] at h
            cases h
          · rw [if_neg hz] at h
            exact leafEntry_va h
        · rw [if_neg h1] at h
          exact ih _ _ _ _ _ _ _ h

/-- A walk's entry records the walked VA. -/
theorem walk_va {s : State} {va : BitVec 64} {e : TlbEntry} (h : walk s va = .ok e) : e.va = va := by
  unfold walk at h
  by_cases c1 : (va.toNat >>> (64 - fld s.sys.TCR_EL1 0 6) != 0) = true
  · rw [if_pos c1] at h
    cases h
  · rw [if_neg c1] at h
    by_cases c2 : bit s.sys.TCR_EL1 7 = true
    · rw [if_pos c2] at h
      cases h
    · rw [if_neg c2] at h
      by_cases c3 : (fld s.sys.TCR_EL1 14 2 != 0 || fld s.sys.TCR_EL1 0 6 < 16 || 39 < fld s.sys.TCR_EL1 0 6) = true
      · rw [if_pos c3] at h
        cases h
      · rw [if_neg c3] at h
        exact walkLevel_va _ _ _ _ _ _ _ _ h

/-! ## User page numbers and the TLBI operands -/

/-- `va >> 12` for the user page with L2 index `j` and L3 index `k`
(`USER_BASE + j * 2 MiB + k * 4 KiB`). -/
def pageNum (j k : Nat) : Nat := k + 2 ^ 9 * (j + 2 ^ 9 * USER_L1_INDEX)

/-- The operand of `TLBI VAE1`/`ASIDE1`: `asid << 48 | n`
(`mmu.rs:237-238`, `mmu.rs:244`). -/
def tlbiVal (a n : Nat) : BitVec 64 := BitVec.ofNat 64 (n + 2 ^ 48 * a)

theorem pageNum_lt {j k : Nat} (hj : j < 512) (hk : k < 512) : pageNum j k < 2 ^ 27 := by
  have h1 : j + 2 ^ 9 * USER_L1_INDEX < 2 ^ (9 + 9) := add_two_pow_mul_lt (m := 9) hj (by decide)
  exact add_two_pow_mul_lt (n := 9) (m := 18) hk h1

theorem lt_pow_of_lt {x m n : Nat} (h : x < 2 ^ m) (hmn : m ≤ n) : x < 2 ^ n :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right hmn)

theorem tlbiVal_lt {a n : Nat} (hn : n < 2 ^ 48) (ha : a < 2 ^ 16) : n + 2 ^ 48 * a < 2 ^ 64 :=
  add_two_pow_mul_lt (n := 48) (m := 16) hn ha

theorem tlbiVal_lo {a n : Nat} (hn : n < 2 ^ 44) (ha : a < 2 ^ 16) : fld (tlbiVal a n) 0 44 = n := by
  unfold fld tlbiVal
  rw [BitVec.toNat_extractLsb', BitVec.toNat_ofNat_of_lt (tlbiVal_lt (lt_pow_of_lt hn (by decide)) ha),
    Nat.shiftRight_zero]
  have e : (2 : Nat) ^ 48 * a = 2 ^ 44 * (2 ^ 4 * a) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]
  rw [e, mod_add_two_pow_mul hn]

theorem tlbiVal_asid {a n : Nat} (hn : n < 2 ^ 48) (ha : a < 2 ^ 16) : fld (tlbiVal a n) 48 16 = a := by
  unfold fld tlbiVal
  rw [BitVec.toNat_extractLsb', BitVec.toNat_ofNat_of_lt (tlbiVal_lt hn ha), shiftRight_add_two_pow_mul hn,
    Nat.mod_eq_of_lt ha]

theorem tlbiAsid_val {s : State} {a n : Nat} (hctl : CtrlOk s) (hn : n < 2 ^ 48) (ha : a < 256) :
    tlbiAsid s (tlbiVal a n) = BitVec.ofNat 16 a := by
  unfold tlbiAsid
  rw [tlbiVal_asid hn (lt_256_lt_16 ha), hctl.as8, Nat.mod_eq_of_lt ha]
  rfl

theorem ofNat16_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (h : BitVec.ofNat 16 a = BitVec.ofNat 16 b) : a = b := by
  have h' := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat_of_lt (lt_256_lt_16 ha), BitVec.toNat_ofNat_of_lt (lt_256_lt_16 hb)] at h'

theorem nat_beq_self (n : Nat) : (n == n) = true := by
  by_cases h : Nat.beq n n = true
  · exact h
  · exact absurd rfl (Nat.ne_of_beq_eq_false n n (bool_eq_false h))

/-- The page number of a VA in the user window, from its L2 and L3
indices. -/
theorem shift12_eq {x : Nat} (h : x >>> 30 = USER_L1_INDEX) :
    x >>> 12 = pageNum ((x >>> 21) % 2 ^ 9) ((x >>> 12) % 2 ^ 9) := by
  unfold pageNum
  have e1 : x >>> 12 >>> 9 = x >>> 21 := (Nat.shiftRight_add x 12 9).symm
  have e2 : x >>> 21 >>> 9 = x >>> 30 := (Nat.shiftRight_add x 21 9).symm
  have d1 := Nat.mod_add_div (x >>> 12) (2 ^ 9)
  have d2 := Nat.mod_add_div (x >>> 21) (2 ^ 9)
  rw [Nat.shiftRight_eq (x >>> 12) 9, e1] at *
  rw [Nat.shiftRight_eq (x >>> 21) 9] at e2
  rw [e2, h] at d2
  rw [← d2] at d1
  exact d1.symm

/-! ## The invariant -/

/-- A non-global entry's tag: an allocated user ASID, and the entry is
a translation of a current page of whichever live address space has it. -/
structure UTag (σ : Sys) (e : TlbEntry) (a : Nat) : Prop where
  pos : 0 < a
  lt : a < 256
  tag : e.asid = BitVec.ofNat 16 a
  used : σ.asidUsed a = true
  ok : ∀ (p : Nat) (P : Proc), σ.procs p = .some P → P.asid = a → UEntry a P.pages e

structure EntryOk (σ : Sys) (e : TlbEntry) : Prop where
  global : e.nG = false → KEntry σ.K e
  user : e.nG = true → ∃ a, UTag σ e a

def TlbOk (σ : Sys) (tlb : List TlbEntry) : Prop := ∀ e, Mem e tlb → EntryOk σ e

/-- Any TLBI only removes entries. -/
theorem tlbOk_tlbi {σ : Sys} {s : State} (op : TlbiOp) (val : BitVec 64) (h : TlbOk σ s.tlb) :
    TlbOk σ (tlbi op val s).tlb :=
  fun e he => h e (mem_filterL _ e s.tlb he).2

/-- After `TLBI VAE1` of page `(j, k)` with ASID `a`, no entry tagged
`a` for that page is left. -/
theorem tlbi_vae1_gone {s : State} {a j k : Nat} {e : TlbEntry} (hctl : CtrlOk s) (ha : a < 256) (hj : j < 512)
    (hk : k < 512) (hm : Mem e (tlbi .VAE1 (tlbiVal a (pageNum j k)) s).tlb) (hn : e.nG = true)
    (htag : e.asid = BitVec.ofNat 16 a) (hl : e.level = 3) (hw : e.va.toNat >>> 30 = USER_L1_INDEX) :
    ¬(l2Idx e.va = j ∧ l3Idx e.va = k) := by
  intro hjk
  have hkeep := (mem_filterL _ e s.tlb hm).1
  have hp := pageNum_lt hj hk
  have hp44 : pageNum j k < 2 ^ 44 := lt_pow_of_lt hp (by decide)
  have hp48 : pageNum j k < 2 ^ 48 := lt_pow_of_lt hp (by decide)
  have hva : (BitVec.ofNat 64 (fld (tlbiVal a (pageNum j k)) 0 44 * 4096)).toNat >>> 12 = pageNum j k := by
    rw [tlbiVal_lo hp44 (lt_256_lt_16 ha)]
    have e1 : (2 : Nat) ^ 12 = 4096 := rfl
    have hlt : pageNum j k * 4096 < 2 ^ 64 := by
      have h39 : pageNum j k * 2 ^ 12 < 2 ^ (27 + 12) := by
        rw [Nat.pow_add, Nat.mul_comm (pageNum j k), Nat.mul_comm (2 ^ 27)]
        exact Nat.mul_lt_mul_of_lt_left _ (Nat.two_pow_pos 12) hp
      rw [e1] at h39
      exact lt_pow_of_lt h39 (by decide)
    rw [BitVec.toNat_ofNat_of_lt hlt, Nat.shiftRight_eq, e1]
    exact Nat.mul_div_left _ (by decide)
  have hev : e.va.toNat >>> 12 = pageNum j k := by
    rw [shift12_eq hw]
    unfold l2Idx l3Idx at hjk
    rw [hjk.1, hjk.2]
  have hcov : e.coversVA (BitVec.ofNat 64 (fld (tlbiVal a (pageNum j k)) 0 44 * 4096)) = true := by
    unfold TlbEntry.coversVA
    rw [hl]
    show (_ >>> 12 == e.va.toNat >>> 12) = true
    rw [hva, hev]
    exact nat_beq_self _
  have hk' : (!(e.coversVA (BitVec.ofNat 64 (fld (tlbiVal a (pageNum j k)) 0 44 * 4096)) &&
      (!e.nG || e.asid == tlbiAsid s (tlbiVal a (pageNum j k))))) = true := hkeep
  rw [hcov, hn, tlbiAsid_val hctl hp48 ha, htag, bv_beq_self] at hk'
  cases hk'

/-- After `TLBI ASIDE1` with ASID `a`, no entry tagged `a` is left. -/
theorem tlbi_aside1_gone {s : State} {a : Nat} {e : TlbEntry} (hctl : CtrlOk s) (ha : a < 256)
    (hm : Mem e (tlbi .ASIDE1 (tlbiVal a 0) s).tlb) (hn : e.nG = true) : e.asid ≠ BitVec.ofNat 16 a := by
  intro htag
  apply tlbi_aside1_removes s _ e hm
  rw [tlbiAsid_val hctl (Nat.two_pow_pos 48) ha]
  exact ⟨hn, htag⟩

end PtOs

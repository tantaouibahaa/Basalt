/-!
# The model's walk through pt-os's tables

Step lemmas for `Arm64.walkLevel`, and the result of `Arm64.walk` when
`TTBR0_EL1` holds the kernel's tables or a user address space laid out as
`PtOs.Layout` describes. All symbolic in the table frames and the VA.
-/

import PtOs.Layout

namespace PtOs

open Arm64

/-! ## One level of the walk -/

section
variable {mem : BitVec 64 → BitVec 8} {va : BitVec 64} {asid : BitVec 16} {hpd : Bool}
  {fuel level table idxBits idx : Nat} {a0 a1 x0 x1 : Bool} {d : BitVec 64}

theorem walkLevel_invalid
    (hidx : (va.toNat >>> blockBits level) % 2 ^ idxBits = idx)
    (hd : readDesc mem (BitVec.ofNat 64 (table + idx * 8)) = d) (h0 : bit d 0 = false) :
    walkLevel mem va asid hpd (fuel + 1) level table idxBits a0 a1 x0 x1 = .fault .TRANSLATION level := by
  unfold walkLevel
  rw [hidx, hd, h0]
  rfl

theorem walkLevel_table
    (hidx : (va.toNat >>> blockBits level) % 2 ^ idxBits = idx)
    (hd : readDesc mem (BitVec.ofNat 64 (table + idx * 8)) = d) (h0 : bit d 0 = true)
    (h3 : (level == 3) = false) (h1 : bit d 1 = true) :
    walkLevel mem va asid hpd (fuel + 1) level table idxBits a0 a1 x0 x1 =
      walkLevel mem va asid hpd fuel (level + 1) (fld d 12 36 * 4096) 9
        (a0 || (!hpd && bit d 61)) (a1 || (!hpd && bit d 62)) (x0 || (!hpd && bit d 60)) (x1 || (!hpd && bit d 59)) := by
  unfold walkLevel
  rw [hidx, hd, h0, h3, h1]
  rfl

theorem walkLevel_block
    (hidx : (va.toNat >>> blockBits level) % 2 ^ idxBits = idx)
    (hd : readDesc mem (BitVec.ofNat 64 (table + idx * 8)) = d) (h0 : bit d 0 = true)
    (h3 : (level == 3) = false) (h1 : bit d 1 = false) (hl0 : (level == 0) = false) :
    walkLevel mem va asid hpd (fuel + 1) level table idxBits a0 a1 x0 x1 = leafEntry d level va asid a0 a1 x0 x1 := by
  unfold walkLevel
  rw [hidx, hd, h0, h3, h1, hl0]
  rfl

theorem walkLevel_page
    (hidx : (va.toNat >>> blockBits 3) % 2 ^ idxBits = idx)
    (hd : readDesc mem (BitVec.ofNat 64 (table + idx * 8)) = d) (h0 : bit d 0 = true) (h1 : bit d 1 = true) :
    walkLevel mem va asid hpd (fuel + 1) 3 table idxBits a0 a1 x0 x1 = leafEntry d 3 va asid a0 a1 x0 x1 := by
  unfold walkLevel
  rw [hidx, hd, h0, h1]
  rfl

end

/-! ## Leaf entries -/

theorem leafEntry_ok {d : BitVec 64} {level : Nat} {va : BitVec 64} {asid : BitVec 16} {a0 a1 x0 x1 : Bool}
    {e : TlbEntry} (h : leafEntry d level va asid a0 a1 x0 x1 = .ok e) :
    e = { nG := bit d 11, asid := asid, level := level, va := va,
          pa := BitVec.ofNat 64 (fld d (blockBits level) (48 - blockBits level) * 2 ^ blockBits level),
          AP := 2 * b2n (bit d 7 || a1) + b2n (bit d 6 && !a0), UXN := bit d 54 || x0, PXN := bit d 53 || x1,
          attrIndx := fld d 2 3 } := by
  unfold leafEntry at h
  by_cases hAF : (!bit d 10) = true
  · rw [if_pos hAF] at h
    cases h
  · rw [if_neg hAF] at h
    injection h with h
    exact h.symm

/-! ## Entry shapes -/

/-- A translation of the kernel's tables `K`: global, no EL0 access,
never executable at EL0, a block at level 1 or 2 or a page at level 3,
outside the user window, and executable at EL1 (`PXN = 0`) only as a
4 KiB page of one of the kernel's code frames. -/
structure KEntry (K : KernelTables) (e : TlbEntry) : Prop where
  nG : e.nG = false
  ap : e.AP % 2 = 0
  uxn : e.UXN = true
  level : e.level = 1 ∨ e.level = 2 ∨ e.level = 3
  va_lt : e.va.toNat < 2 ^ 39
  not_user : e.va.toNat >>> 30 ≠ USER_L1_INDEX
  exec : e.PXN = false → e.level = 3 ∧
    ∃ f, K.textLo ≤ f ∧ f < K.textHi ∧ f < 2 ^ (36 : Nat) ∧ e.pa = BitVec.ofNat 64 (f * 4096)

/-- The L2 and L3 indices of a VA (the walk's `idx` at levels 2 and 3). -/
def l2Idx (va : BitVec 64) : Nat := (va.toNat >>> 21) % 2 ^ 9
def l3Idx (va : BitVec 64) : Nat := (va.toNat >>> 12) % 2 ^ 9

/-- A translation of a user page of the address space with ASID `a`:
non-global, tagged with `a`, a 4 KiB page in the user window, PXN, and
the frame and rights of the page `pages` maps there. -/
structure UEntry (a : Nat) (pages : Nat → Nat → Option (Nat × Perms)) (e : TlbEntry) : Prop where
  nG : e.nG = true
  asid : e.asid = BitVec.ofNat 16 a
  level : e.level = 3
  in_window : e.va.toNat >>> 30 = USER_L1_INDEX
  pxn : e.PXN = true
  page : ∃ f p, pages (l2Idx e.va) (l3Idx e.va) = .some (f, p) ∧ f < 2 ^ (36 : Nat) ∧ e.pa = BitVec.ofNat 64 (f * 4096) ∧
    e.AP = 2 * b2n (!p.write) + 1 ∧ e.UXN = !p.exec

/-! ## TTBR0 -/

theorem two_mul_ttbr (l1 a : Nat) : l1 * 4096 + 2 ^ 48 * a = 2 * (l1 * 2048 + 2 ^ 47 * a) := by
  rw [Nat.left_distrib, ← Nat.mul_assoc 2 (2 ^ 47) a, ← Nat.two_pow_succ]
  have : 2 * (l1 * 2048) = l1 * 4096 := by omega
  rw [this]

theorem ttbr_base {l1 a : Nat} (hl : l1 < 2 ^ 36) (ha : a < 2 ^ 16) : fld (ttbrOf l1 a) 1 47 * 2 = l1 * 4096 := by
  unfold fld ttbrOf
  rw [BitVec.toNat_extractLsb', BitVec.toNat_ofNat_of_lt (ttbr_lt hl ha), two_mul_ttbr, Nat.shiftRight_eq]
  have e1 : 2 * (l1 * 2048 + 2 ^ 47 * a) / 2 ^ 1 = l1 * 2048 + 2 ^ 47 * a := Nat.mul_div_right _ (by decide)
  have h2 : l1 * 2048 < 2 ^ 47 := by
    have e : (2 : Nat) ^ 47 = 2 ^ 36 * 2048 := Nat.pow_add 2 36 11
    rw [e, Nat.mul_comm l1, Nat.mul_comm (2 ^ 36)]
    exact Nat.mul_lt_mul_of_lt_left 2048 (by decide) hl
  rw [e1, mod_add_two_pow_mul h2]
  omega

theorem ttbr_asid {l1 a : Nat} (hl : l1 < 2 ^ 36) (ha : a < 2 ^ 16) : fld (ttbrOf l1 a) 48 16 = a := by
  unfold fld ttbrOf
  have h1 : l1 * 4096 < 2 ^ 48 := by
    have e : (2 : Nat) ^ 48 = 2 ^ 36 * 4096 := Nat.pow_add 2 36 12
    rw [e, Nat.mul_comm l1, Nat.mul_comm (2 ^ 36)]
    exact Nat.mul_lt_mul_of_lt_left 4096 (by decide) hl
  rw [BitVec.toNat_extractLsb', BitVec.toNat_ofNat_of_lt (ttbr_lt hl ha), shiftRight_add_two_pow_mul h1,
    Nat.mod_eq_of_lt ha]

theorem lt_256_lt_16 {a : Nat} (h : a < 256) : a < 2 ^ 16 := Nat.lt_of_lt_of_le h (by decide)

/-- With `TCR_EL1.AS = 0`, the current ASID is the TTBR0 ASID. -/
theorem state_asid {s : State} {l1 a : Nat} (hctl : CtrlOk s) (ht : s.sys.TTBR0_EL1 = ttbrOf l1 a)
    (hl : l1 < 2 ^ 36) (ha : a < 256) : s.asid = BitVec.ofNat 16 a := by
  unfold State.asid
  rw [ht, ttbr_asid hl (lt_256_lt_16 ha), hctl.as8, Nat.mod_eq_of_lt ha]
  rfl

/-! ## The start of the walk -/

/-- `walk`'s checks of `TCR_EL1` once its fields are known. Stated apart from
`walk_eq` so that no checker has to unfold the walk to compare the two. -/
theorem walk_checks (b : Bool) (f w : WalkResult) :
    (if b = true then f else if false = true then f
      else if (0 != 0 || (25 : Nat) < 16 || (39 : Nat) < 25) = true then f else w) = if b = true then f else w := by
  cases b <;> rfl

theorem walk_eq {s : State} (hctl : CtrlOk s) (va : BitVec 64) :
    walk s va = if (va.toNat >>> 39 != 0) = true then .fault .TRANSLATION 0
      else walkLevel s.mem va s.asid false 4 1 (fld s.sys.TTBR0_EL1 1 47 * 2) 9 false false false false := by
  unfold walk
  rw [hctl.t0sz, hctl.epd0, hctl.tg0, hctl.hpd0]
  exact walk_checks (va.toNat >>> 39 != 0) (.fault .TRANSLATION 0)
    (walkLevel s.mem va s.asid false 4 1 (fld s.sys.TTBR0_EL1 1 47 * 2) 9 false false false false)

theorem beq_of_bne_false {x y : Nat} (h : (x != y) = false) : x = y := by
  apply Nat.eq_of_beq_eq_true
  by_cases hb : Nat.beq x y = true
  · exact hb
  · exfalso
    have e : (x != y) = (!(Nat.beq x y)) := rfl
    rw [e, Arm64.Proofs.bool_eq_false hb] at h
    cases h

theorem va_lt_of_shift {va : BitVec 64} (h : (va.toNat >>> 39 != 0) = false) : va.toNat < 2 ^ 39 := by
  have h1 := beq_of_bne_false h
  rw [Nat.shiftRight_eq] at h1
  have := Nat.lt_mul_div_succ va.toNat (Nat.two_pow_pos 39)
  rw [h1, Nat.zero_add, Nat.mul_one] at this
  exact this


theorem shift30_lt {va : BitVec 64} (h : va.toNat < 2 ^ 39) : va.toNat >>> 30 < 2 ^ 9 := by
  rw [Nat.shiftRight_eq]
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 30)).2
  rw [← Nat.pow_add]
  exact h

theorem idx1_eq {va : BitVec 64} (h : va.toNat < 2 ^ 39) : (va.toNat >>> 30) % 2 ^ 9 = va.toNat >>> 30 :=
  Nat.mod_eq_of_lt (shift30_lt h)

theorem idx_lt (x : Nat) : x % 2 ^ 9 < 512 := Nat.mod_lt x (Nat.two_pow_pos 9)

/-! ## Tables in memory -/

/-- `BOOT_L1`, `BOOT_L2` and `BOOT_L3` are in memory. -/
structure KernelMem (mem : BitVec 64 → BitVec 8) (K : KernelTables) : Prop where
  l1 : ∀ i, i < 512 → readDesc mem (BitVec.ofNat 64 (K.l1f * 4096 + i * 8)) = K.l1 i
  l2 : ∀ j, j < 512 → readDesc mem (BitVec.ofNat 64 (K.l2f * 4096 + j * 8)) = K.l2 j
  l3 : ∀ k, k < 512 → readDesc mem (BitVec.ofNat 64 (K.l3f * 4096 + k * 8)) = K.l3 k

/-- One user address space's tables are in memory: the private L1 (a copy
of `BOOT_L1` with entry 256 pointing at the private L2), the L2 (an L3
table per index that has one), and the L3 tables (a page descriptor per
mapped page). -/
structure SpaceMem (mem : BitVec 64 → BitVec 8) (K : KernelTables) (l1 l2 : Nat) (l3 : Nat → Option Nat)
    (pages : Nat → Nat → Option (Nat × Perms)) : Prop where
  l1_user : readDesc mem (BitVec.ofNat 64 (l1 * 4096 + USER_L1_INDEX * 8)) = userL1Desc l2
  l1_kernel : ∀ i, i < 512 → i ≠ USER_L1_INDEX → readDesc mem (BitVec.ofNat 64 (l1 * 4096 + i * 8)) = K.l1 i
  l2 : ∀ j, j < 512 → readDesc mem (BitVec.ofNat 64 (l2 * 4096 + j * 8)) = l2DescOf (l3 j)
  l3 : ∀ j t, l3 j = .some t → ∀ k, k < 512 → readDesc mem (BitVec.ofNat 64 (t * 4096 + k * 8)) = pteOf (pages j k)

/-- Frame bounds of an address space (48-bit physical addresses). -/
structure SpaceBounds (l2 : Nat) (l3 : Nat → Option Nat) (pages : Nat → Nat → Option (Nat × Perms)) : Prop where
  l2_lt : l2 < 2 ^ 36
  l3_lt : ∀ (j t : Nat), l3 j = .some t → t < 2 ^ (36 : Nat)
  page_lt : ∀ (j k f : Nat) (p : Perms), pages j k = .some (f, p) → f < 2 ^ (36 : Nat)

/-! ## Walks through kernel entries -/

theorem fault_ne_ok {ty : FaultType} {l : Nat} {e : TlbEntry} (h : WalkResult.fault ty l = .ok e) : False := by
  cases h

theorem fld36_lt (d : BitVec 64) : fld d 12 36 < 2 ^ 36 := by
  unfold fld
  exact BitVec.isLt _

theorem bor_true_left (b : Bool) : (true || b) = true := rfl

/-- `PXN = bit 53 || x1` is clear only if bit 53 is. -/
theorem bit_of_or_false {d : BitVec 64} {i : Nat} {x : Bool} (h : (bit d i || x) = false) : bit d i = false := by
  by_cases hb : bit d i = true
  · rw [hb, bor_true_left] at h
    cases h
  · exact Arm64.Proofs.bool_eq_false hb

theorem kentry_of_leaf {K : KernelTables} {d : BitVec 64} {level : Nat} {va : BitVec 64} {asid : BitVec 16}
    {a0 a1 x0 x1 : Bool} {e : TlbEntry} (h : leafEntry d level va asid a0 a1 x0 x1 = .ok e) (hk : KLeaf d)
    (hl : level = 1 ∨ level = 2) (hva : va.toNat < 2 ^ 39) (hne : va.toNat >>> 30 ≠ USER_L1_INDEX) : KEntry K e := by
  have ap := Arm64.Proofs.leafEntry_no_el0 h hk.b6
  have he := leafEntry_ok h
  rw [he]
  rw [he] at ap
  refine ⟨hk.b11, ap, by rw [hk.b54]; rfl, ?_, hva, hne, ?_⟩
  · rcases hl with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · intro hp
    have h53 := bit_of_or_false (hp : (bit d 53 || x1) = false)
    rw [hk.b53] at h53
    cases h53

/-- A kernel page entry: executable at EL1 only for a code frame. -/
theorem kentry_of_page {K : KernelTables} {d : BitVec 64} {va : BitVec 64} {asid : BitVec 16}
    {a0 a1 x0 x1 : Bool} {e : TlbEntry} (h : leafEntry d 3 va asid a0 a1 x0 x1 = .ok e)
    (hk : KPage K.textLo K.textHi d) (hva : va.toNat < 2 ^ 39) (hne : va.toNat >>> 30 ≠ USER_L1_INDEX) :
    KEntry K e := by
  have ap := Arm64.Proofs.leafEntry_no_el0 h hk.b6
  have he := leafEntry_ok h
  rw [he]
  rw [he] at ap
  refine ⟨hk.b11, ap, by rw [hk.b54]; rfl, Or.inr (Or.inr rfl), hva, hne, ?_⟩
  intro hp
  have h53 := bit_of_or_false (hp : (bit d 53 || x1) = false)
  obtain ⟨hlo, hhi⟩ := hk.text h53
  exact ⟨rfl, fld d 12 36, hlo, hhi, fld36_lt d, rfl⟩

/-- Level 3 of a walk through `BOOT_L3`. -/
theorem walk_kernel_l3 {K : KernelTables} {mem : BitVec 64 → BitVec 8} {va : BitVec 64} {asid : BitVec 16}
    {a0 a1 x0 x1 : Bool} {e : TlbEntry} (hK : KernelOk K) (hkm : KernelMem mem K)
    (hva : va.toNat < 2 ^ 39) (hne : va.toNat >>> 30 ≠ USER_L1_INDEX)
    (h : walkLevel mem va asid false 2 3 (K.l3f * 4096) 9 a0 a1 x0 x1 = .ok e) : KEntry K e := by
  have hk := idx_lt (va.toNat >>> 12)
  have hd := hkm.l3 _ hk
  cases hK.l3_ok _ hk with
  | invalid h0 =>
    rw [walkLevel_invalid (level := 3) (idxBits := 9) rfl hd h0] at h
    exact (fault_ne_ok h).elim
  | page kp =>
    by_cases h0 : bit (K.l3 ((va.toNat >>> 12) % 2 ^ 9)) 0 = true
    · rw [walkLevel_page (idxBits := 9) rfl hd h0 kp.b1] at h
      exact kentry_of_page h kp hva hne
    · rw [walkLevel_invalid (level := 3) (idxBits := 9) rfl hd (Arm64.Proofs.bool_eq_false h0)] at h
      exact (fault_ne_ok h).elim

/-- Level 2 of a walk through `BOOT_L2`. -/
theorem walk_kernel_l2 {K : KernelTables} {mem : BitVec 64 → BitVec 8} {va : BitVec 64} {asid : BitVec 16}
    {a0 a1 x0 x1 : Bool} {e : TlbEntry} (hK : KernelOk K) (hkm : KernelMem mem K)
    (hva : va.toNat < 2 ^ 39) (hne : va.toNat >>> 30 ≠ USER_L1_INDEX)
    (h : walkLevel mem va asid false 3 2 (K.l2f * 4096) 9 a0 a1 x0 x1 = .ok e) : KEntry K e := by
  have hj := idx_lt (va.toNat >>> 21)
  have hd := hkm.l2 _ hj
  cases hK.l2_ok _ hj with
  | invalid h0 =>
    rw [walkLevel_invalid (level := 2) (idxBits := 9) rfl hd h0] at h
    exact (fault_ne_ok h).elim
  | leaf hk =>
    by_cases h0 : bit (K.l2 ((va.toNat >>> 21) % 2 ^ 9)) 0 = true
    · rw [walkLevel_block (level := 2) (idxBits := 9) rfl hd h0 rfl hk.b1 rfl] at h
      exact kentry_of_leaf h hk (Or.inr rfl) hva hne
    · rw [walkLevel_invalid (level := 2) (idxBits := 9) rfl hd (Arm64.Proofs.bool_eq_false h0)] at h
      exact (fault_ne_ok h).elim
  | table h1 haddr =>
    by_cases h0 : bit (K.l2 ((va.toNat >>> 21) % 2 ^ 9)) 0 = true
    · rw [walkLevel_table (level := 2) (idxBits := 9) rfl hd h0 rfl h1, haddr] at h
      exact walk_kernel_l3 hK hkm hva hne h
    · rw [walkLevel_invalid (level := 2) (idxBits := 9) rfl hd (Arm64.Proofs.bool_eq_false h0)] at h
      exact (fault_ne_ok h).elim

/-- A walk whose level-1 entry is a kernel entry (`KL1Ok`) yields a
kernel translation. -/
theorem walk_kernel_l1 {K : KernelTables} {mem : BitVec 64 → BitVec 8} {va : BitVec 64} {asid : BitVec 16}
    {base : Nat} {d : BitVec 64} {e : TlbEntry} (hK : KernelOk K) (hkm : KernelMem mem K)
    (hva : va.toNat < 2 ^ 39) (hne : va.toNat >>> 30 ≠ USER_L1_INDEX)
    (hd : readDesc mem (BitVec.ofNat 64 (base + ((va.toNat >>> 30) % 2 ^ 9) * 8)) = d) (hk : KL1Ok K.l2f d)
    (h : walkLevel mem va asid false 4 1 base 9 false false false false = .ok e) : KEntry K e := by
  cases hk with
  | invalid h0 =>
    rw [walkLevel_invalid (level := 1) (idxBits := 9) rfl hd h0] at h
    exact (fault_ne_ok h).elim
  | leaf hl =>
    by_cases h0 : bit d 0 = true
    · rw [walkLevel_block (level := 1) (idxBits := 9) rfl hd h0 rfl hl.b1 rfl] at h
      exact kentry_of_leaf h hl (Or.inl rfl) hva hne
    · rw [walkLevel_invalid (level := 1) (idxBits := 9) rfl hd (Arm64.Proofs.bool_eq_false h0)] at h
      exact (fault_ne_ok h).elim
  | table h1 haddr =>
    by_cases h0 : bit d 0 = true
    · rw [walkLevel_table (level := 1) (idxBits := 9) rfl hd h0 rfl h1, haddr] at h
      exact walk_kernel_l2 hK hkm hva hne h
    · rw [walkLevel_invalid (level := 1) (idxBits := 9) rfl hd (Arm64.Proofs.bool_eq_false h0)] at h
      exact (fault_ne_ok h).elim


/-! ## Walks through the user window -/

theorem ap_calc (w a1 a0 : Bool) (h1 : a1 = false) (h0 : a0 = false) :
    2 * b2n (!w || a1) + b2n (true && !a0) = 2 * b2n (!w) + 1 := by
  rw [h1, h0]
  cases w
  · rfl
  · rfl

theorem or_false_eq (b c : Bool) (h : c = false) : (b || c) = b := by
  rw [h]
  cases b
  · rfl
  · rfl

/-- A walk whose level-1 entry is entry 256 of a user address space
yields a translation of one of its pages (with PXN from `PXN_TABLE` and
the page descriptor). -/
theorem walk_user_l1 {K : KernelTables} {mem : BitVec 64 → BitVec 8} {va : BitVec 64} {a l1 l2 base : Nat}
    {l3 : Nat → Option Nat} {pages : Nat → Nat → Option (Nat × Perms)} {e : TlbEntry}
    (hsm : SpaceMem mem K l1 l2 l3 pages) (hb : SpaceBounds l2 l3 pages)
    (hwin : va.toNat >>> 30 = USER_L1_INDEX) (hidx : (va.toNat >>> 30) % 2 ^ 9 = USER_L1_INDEX)
    (hd : readDesc mem (BitVec.ofNat 64 (base + USER_L1_INDEX * 8)) = userL1Desc l2)
    (h : walkLevel mem va (BitVec.ofNat 16 a) false 4 1 base 9 false false false false = .ok e) : UEntry a pages e := by
  have tb := userL1Desc_bits hb.l2_lt
  rw [walkLevel_table (level := 1) (idxBits := 9) hidx hd tb.b0 rfl tb.b1, tb.addr, tb.b59, tb.b60, tb.b61, tb.b62] at h
  have hj := idx_lt (va.toNat >>> 21)
  have hd2 := hsm.l2 _ hj
  cases hl3 : l3 ((va.toNat >>> 21) % 2 ^ 9) with
  | none =>
    rw [hl3] at hd2
    rw [walkLevel_invalid (level := 2) (idxBits := 9) rfl hd2 (bit_zero_desc 0)] at h
    exact (fault_ne_ok h).elim
  | some t =>
    rw [hl3, l2DescOf_some] at hd2
    have tb2 := l3TableDesc_bits (hb.l3_lt _ t hl3)
    rw [walkLevel_table (level := 2) (idxBits := 9) rfl hd2 tb2.b0 rfl tb2.b1, tb2.addr, tb2.b59, tb2.b60, tb2.b61,
      tb2.b62] at h
    have hk := idx_lt (va.toNat >>> 12)
    have hd3 := hsm.l3 _ t hl3 _ hk
    cases hpg : pages ((va.toNat >>> 21) % 2 ^ 9) ((va.toNat >>> 12) % 2 ^ 9) with
    | none =>
      rw [hpg] at hd3
      rw [walkLevel_invalid (level := 3) (idxBits := 9) rfl hd3 (bit_zero_desc 0)] at h
      exact (fault_ne_ok h).elim
    | some fp =>
      obtain ⟨f, pm⟩ := fp
      obtain ⟨w, x⟩ := pm
      rw [hpg, pteOf_some] at hd3
      have hf := hb.page_lt _ _ f ⟨w, x⟩ hpg
      have pb := pageDesc_bits ⟨w, x⟩ hf
      rw [walkLevel_page (idxBits := 9) rfl hd3 pb.b0 pb.b1] at h
      have he := leafEntry_ok h
      rw [he]
      have haddr : fld (pageDesc f ⟨w, x⟩) (blockBits 3) (48 - blockBits 3) = f := pb.addr
      refine ⟨?_, rfl, rfl, hwin, ?_, ⟨f, ⟨w, x⟩, hpg, hf, ?_, ?_, ?_⟩⟩
      · rw [pb.b11]
      · rw [pb.b53]
        rfl
      · have e4 : (2 : Nat) ^ blockBits 3 = 4096 := rfl
        rw [haddr, e4]
      · rw [pb.b7, pb.b6]
        exact ap_calc w _ _ rfl rfl
      · rw [pb.b54]
        exact or_false_eq _ _ rfl

/-! ## The walk -/

theorem walk_ok_lt {s : State} {va : BitVec 64} {e : TlbEntry} (hctl : CtrlOk s) (h : walk s va = .ok e) :
    va.toNat < 2 ^ 39 ∧
      walkLevel s.mem va s.asid false 4 1 (fld s.sys.TTBR0_EL1 1 47 * 2) 9 false false false false = .ok e := by
  rw [walk_eq hctl] at h
  by_cases hc : (va.toNat >>> 39 != 0) = true
  · rw [if_pos hc] at h
    exact (fault_ne_ok h).elim
  · rw [if_neg hc] at h
    exact ⟨va_lt_of_shift (Arm64.Proofs.bool_eq_false hc), h⟩

/-- A fresh walk with the kernel's TTBR0 only ever yields kernel
translations. -/
theorem walk_kernel {s : State} {K : KernelTables} {va : BitVec 64} {e : TlbEntry} (hctl : CtrlOk s)
    (hK : KernelOk K) (hkm : KernelMem s.mem K) (ht : s.sys.TTBR0_EL1 = kernelTtbr K) (h : walk s va = .ok e) :
    KEntry K e := by
  obtain ⟨hva, h⟩ := walk_ok_lt hctl h
  unfold kernelTtbr at ht
  rw [ht, ttbr_base hK.l1f_lt (Nat.two_pow_pos 16)] at h
  have hi := idx_lt (va.toNat >>> 30)
  have hd := hkm.l1 _ hi
  by_cases hu : va.toNat >>> 30 = USER_L1_INDEX
  · have hidx : (va.toNat >>> 30) % 2 ^ 9 = USER_L1_INDEX := by rw [idx1_eq hva]; exact hu
    rw [hidx] at hd
    rw [walkLevel_invalid (level := 1) (idxBits := 9) hidx hd hK.l1_user] at h
    exact (fault_ne_ok h).elim
  · exact walk_kernel_l1 hK hkm hva hu hd (hK.l1_ok _ hi) h

/-- A fresh walk with a user address space's TTBR0 yields a kernel
translation or a translation of one of that space's pages. -/
theorem walk_space {s : State} {K : KernelTables} {va : BitVec 64} {e : TlbEntry} {a l1 l2 : Nat}
    {l3 : Nat → Option Nat} {pages : Nat → Nat → Option (Nat × Perms)} (hctl : CtrlOk s)
    (hK : KernelOk K) (hkm : KernelMem s.mem K) (hsm : SpaceMem s.mem K l1 l2 l3 pages)
    (hb : SpaceBounds l2 l3 pages) (hl1 : l1 < 2 ^ 36) (ha : a < 256)
    (ht : s.sys.TTBR0_EL1 = ttbrOf l1 a) (h : walk s va = .ok e) : KEntry K e ∨ UEntry a pages e := by
  obtain ⟨hva, h⟩ := walk_ok_lt hctl h
  rw [state_asid hctl ht hl1 ha] at h
  rw [ht, ttbr_base hl1 (lt_256_lt_16 ha)] at h
  have hi := idx_lt (va.toNat >>> 30)
  by_cases hu : va.toNat >>> 30 = USER_L1_INDEX
  · have hidx : (va.toNat >>> 30) % 2 ^ 9 = USER_L1_INDEX := by rw [idx1_eq hva]; exact hu
    exact Or.inr (walk_user_l1 hsm hb hu hidx hsm.l1_user h)
  · have hne : (va.toNat >>> 30) % 2 ^ 9 ≠ USER_L1_INDEX := by rw [idx1_eq hva]; exact hu
    have hd := hsm.l1_kernel _ hi hne
    exact Or.inl (walk_kernel_l1 hK hkm hva hu hd (hK.l1_ok _ hi) h)

end PtOs

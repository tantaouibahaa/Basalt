/-!
# The `BOOT_L3` loop and the `.bss` loop

`boot.rs:88-103` fills `BOOT_L3` with one page descriptor per 4 KiB page of
the kernel's 2 MiB block; the loop body is proved once for a symbolic
iteration `k` (three paths: below `_start`, code, above `__text_end`), and
the loop by induction on `k` (`l3Loop`). The `.bss` loop (`_start` after
`__pt_cpu_setup`) likewise (`bssLoop`), with the MMU on.
-/

import PtOs.BootSteps

namespace PtOs.Boot

open Arm64

/-! ## Arithmetic of one iteration -/

def a16 (k : Nat) : BitVec 64 := BitVec.ofNat 64 (0x40000000 + k * 4096)

theorem shiftW_lsl (x a : Nat) (h : x * 2 ^ a < 2 ^ 64) (hx : x < 2 ^ 64) : shiftW 64 x .LSL a = x * 2 ^ a := by
  show (BitVec.ofNat 64 x <<< a).toNat = _
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_lt hx, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem a16_eq {k : Nat} (hk : k < 512) :
    (addWithCarry true (trunc true (0x40000000 : BitVec 64))
      (BitVec.ofNat 64 (shiftW 64 (trunc true (BitVec.ofNat 64 k)).toNat .LSL 12)) false).1 = a16 k := by
  show (BitVec.adc (BitVec.ofNat 64 0x40000000) (BitVec.ofNat 64 (shiftW 64 (BitVec.ofNat 64 k).toNat .LSL 12)) false).1 = _
  rw [BitVec.adc_false_fst, toNat_ofNat_lt (by omega), shiftW_lsl k 12 (by show k * 4096 < 18446744073709551616; omega)
    (by omega), ofNat_add_ofNat]
  rfl

theorem shift0_lit (c : BitVec 64) : BitVec.ofNat 64 (shiftW 64 (trunc true c).toNat .LSL 0) = c := by
  show BitVec.ofNat 64 (shiftW 64 c.toNat .LSL 0) = c
  rw [shiftW_lsl c.toNat 0 (by rw [Nat.pow_zero, Nat.mul_one]; exact c.isLt) c.isLt, Nat.pow_zero, Nat.mul_one]
  exact BitVec.ofNat_toNat c

theorem ext_uxtx {k : Nat} (hk : k < 512) : extendReg true (BitVec.ofNat 64 k) .UXTX 3 = BitVec.ofNat 64 (8 * k) := by
  show BitVec.ofNat 64 ((extN 64 64 (BitVec.ofNat 64 k).toNat false * 2 ^ 3) % 2 ^ 64) = _
  rw [toNat_ofNat_lt (by omega)]
  unfold extN
  rw [if_pos (Nat.le_refl 64)]
  show BitVec.ofNat 64 ((if (false && decide (2 ^ 64 ≤ 2 * (k % 2 ^ 64))) = true then _ else k % 2 ^ 64) * 2 ^ 3 % 2 ^ 64) = _
  have e1 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by show k < 18446744073709551616; omega)
  have e2 : k * 2 ^ 3 % 2 ^ 64 = 8 * k := by
    show k * 8 % 18446744073709551616 = 8 * k
    omega
  rw [if_neg (by intro e; cases e), e1, e2]

theorem condLO (f : BitVec.Nzcv) : condOf 3 f = !f.c := rfl
theorem condHS (f : BitVec.Nzcv) : condOf 2 f = f.c := rfl

theorem cmp_c {x : BitVec 64} (c : BitVec 64) :
    (addWithCarry true (trunc true x) (~~~(BitVec.ofNat 64 (shiftW 64 (trunc true c).toNat .LSL 0))) true).2.c =
      decide (c.toNat ≤ x.toNat) := by
  rw [shift0_lit]
  exact BitVec.adc_sub_c x c

theorem cmpI_c {x : BitVec 64} (c : BitVec 64) : (addWithCarry true (trunc true x) (~~~c) true).2.c = decide (c.toNat ≤ x.toNat) :=
  BitVec.adc_sub_c x c

theorem a16_toNat {k : Nat} (hk : k < 512) : (a16 k).toNat = 0x40000000 + k * 4096 := toNat_ofNat_lt (by omega)

theorem inc_eq (k : Nat) (hk : k < 512) : (addWithCarry true (trunc true (BitVec.ofNat 64 k)) 1 false).1 = BitVec.ofNat 64 (k + 1) := by
  show (BitVec.adc (BitVec.ofNat 64 k) (BitVec.ofNat 64 1) false).1 = _
  rw [BitVec.adc_false_fst, ofNat_add_ofNat]

/-! ## One iteration of the `BOOT_L3` loop -/

/-- The loop head (`0x400800a4`) before iteration `k`. -/
def pL (s0 : State) (k : Nat) : Pt :=
  ⟨0x400800a4, [(15, BitVec.ofNat 64 k), (14, 0x40000000000787), (13, 0x60000000000707), (12, 0x400ab000),
    (11, 0x40000000), (9, 0x4011a000), (10, 0x40080000), (30, 0x40080040), (20, 0x1), (19, 0x0), (0, s0.rX 0)],
    .some 0x40171000, .none, [], false⟩

/-- `0x400800cc` (the backward `b.lo`) after iteration `k`. -/
def pZ (s0 : State) (k : Nat) : Pt :=
  ⟨0x400800cc, [(15, BitVec.ofNat 64 (k + 1)), (14, 0x40000000000787), (13, 0x60000000000707), (12, 0x400ab000),
    (11, 0x40000000), (9, 0x4011a000), (10, 0x40080000), (30, 0x40080040), (20, 0x1), (19, 0x0), (0, s0.rX 0)],
    .some 0x40171000, .some (addWithCarry true (trunc true (BitVec.ofNat 64 (k + 1))) (~~~(0x200 : BitVec 64)) true).2,
    [], false⟩

def fA (k : Nat) : BitVec.Nzcv :=
  (addWithCarry true (trunc true (a16 k)) (~~~(BitVec.ofNat 64 (shiftW 64 (trunc true (0x40080000 : BitVec 64)).toNat .LSL 0)))
    true).2
def fB (k : Nat) : BitVec.Nzcv :=
  (addWithCarry true (trunc true (a16 k)) (~~~(BitVec.ofNat 64 (shiftW 64 (trunc true (0x400ab000 : BitVec 64)).toNat .LSL 0)))
    true).2

theorem fA_c {k : Nat} (hk : k < 512) : (fA k).c = decide (0x80 ≤ k) := by
  unfold fA
  rw [cmp_c]
  have ha := a16_toNat hk
  by_cases e : 0x80 ≤ k
  · rw [decide_eq_true e, decide_eq_true (by rw [ha]; show 0x40080000 ≤ 0x40000000 + k * 4096; omega)]
  · rw [decide_eq_false e, decide_eq_false (by rw [ha]; show ¬0x40080000 ≤ 0x40000000 + k * 4096; omega)]

theorem fB_c {k : Nat} (hk : k < 512) : (fB k).c = decide (0xab ≤ k) := by
  unfold fB
  rw [cmp_c]
  have ha := a16_toNat hk
  by_cases e : 0xab ≤ k
  · rw [decide_eq_true e, decide_eq_true (by rw [ha]; show 0x400ab000 ≤ 0x40000000 + k * 4096; omega)]
  · rw [decide_eq_false e, decide_eq_false (by rw [ha]; show ¬0x400ab000 ≤ 0x40000000 + k * 4096; omega)]

def q1 (s0 : State) (k : Nat) : Pt := (pL s0 k).wr 16 (a16 k)
def q2 (s0 : State) (k : Nat) : Pt := (q1 s0 k).wr 17 (dataV k)
def q3 (s0 : State) (k : Nat) : Pt := (q2 s0 k).fl (fA k)

theorem agL {s0 : State} {k : Nat} (hk : k < 512) : Agree (ML s0 k) s0.mem Wb := agree_ML s0 k (Nat.le_of_lt hk)

/-- `add x16, x11, x15, lsl #12`; `orr x17, x16, x13`; `cmp x16, x10`. -/
theorem iter_pre {s0 : State} (h : BootPre s0) {k : Nat} (hk : k < 512) : Triple (At s0 (pL s0 k) (ML s0 k)) 3 (At s0 (q3 s0 k) (ML s0 k)) := by
  have s1 : Triple (At s0 (pL s0 k) (ML s0 k)) 1 (At s0 (q1 s0 k) (ML s0 k)) :=
    at_addShift (w := 0x8b0f3170) (fetchOff h (agL hk) h.mmu (N := 0x400800a4) rfl rfl) rfl (by decide) (Or.inr rfl)
      (Or.inr rfl) (a16_eq hk)
  have s2 : Triple (At s0 (q1 s0 k) (ML s0 k)) 1 (At s0 (q2 s0 k) (ML s0 k)) :=
    at_logShift (w := 0xaa0d0211) (fetchOff h (agL hk) h.mmu (N := 0x400800a8) rfl rfl) rfl (by decide) (Or.inr rfl)
      (Or.inr rfl) (by show a16 k ||| BitVec.ofNat 64 (shiftW 64 (trunc true (0x60000000000707 : BitVec 64)).toNat .LSL 0) = _
                       rw [shift0_lit]; rfl)
  have s3 : Triple (At s0 (q2 s0 k) (ML s0 k)) 1 (At s0 (q3 s0 k) (ML s0 k)) :=
    at_cmpShift (w := 0xeb0a021f) (sf := true) (n := 16) (k := 10) (sh := .LSL) (amt := 0) (x := a16 k)
      (y := 0x40080000) (f := fA k) (fetchOff h (agL hk) h.mmu (N := 0x400800ac) rfl rfl) rfl (Or.inr rfl) (Or.inr rfl) rfl
  exact Triple.seq (Triple.seq s1 s2) s3

/-- `0x400800c0` (the store), with `x17 = V`. -/
def pS (s0 : State) (k : Nat) (V : BitVec 64) : Pt :=
  ⟨0x400800c0, [(17, V), (16, a16 k), (15, BitVec.ofNat 64 k), (14, 0x40000000000787), (13, 0x60000000000707),
    (12, 0x400ab000), (11, 0x40000000), (9, 0x4011a000), (10, 0x40080000), (30, 0x40080040), (20, 0x1), (19, 0x0),
    (0, s0.rX 0)], .some 0x40171000, .none, [], false⟩

def fC (k : Nat) : BitVec.Nzcv := (addWithCarry true (trunc true (BitVec.ofNat 64 (k + 1))) (~~~(0x200 : BitVec 64)) true).2

theorem fC_c {k : Nat} (hk : k < 512) : (fC k).c = decide (512 ≤ k + 1) := by
  unfold fC
  rw [cmpI_c]
  have e : (BitVec.ofNat 64 (k + 1)).toNat = k + 1 := toNat_ofNat_lt (by omega)
  by_cases c : 512 ≤ k + 1
  · rw [decide_eq_true c, decide_eq_true (by rw [e]; show 512 ≤ k + 1; exact c)]
  · rw [decide_eq_false c, decide_eq_false (by rw [e]; show ¬512 ≤ k + 1; exact c)]

theorem l3_addr {k : Nat} (hk : k < 512) :
    (0x4011a000 : BitVec 64) + extendReg true (BitVec.ofNat 64 k) .UXTX 3 = BitVec.ofNat 64 (0x4011a000 + 8 * k) := by
  rw [ext_uxtx hk]
  exact ofNat_add_ofNat _ _

/-- The store, the increment and the compare (`0x400800c0`-`0x400800c8`). -/
theorem iter_tail {s0 : State} (h : BootPre s0) {k : Nat} (hk : k < 512) {V : BitVec 64} (hV : l3v k = V) :
    Triple (At s0 (pS s0 k V) (ML s0 k)) 3 (At s0 (pZ s0 k) (ML s0 (k + 1))) := by
  have s1 : Triple (At s0 (pS s0 k V) (ML s0 k)) 1
      (At s0 (pS s0 k V).adv (writeLE (ML s0 k) (BitVec.ofNat 64 (0x4011a000 + 8 * k)) V.toNat 8)) :=
    at_strReg (w := 0xf82f7931) (A := 0x4011a000 + 8 * k) (b := 0x4011a000) (y := BitVec.ofNat 64 k) (v := V)
      (fetchOff h (agL hk) h.mmu (N := 0x400800c0) rfl rfl) rfl (by decide) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
      (l3_addr hk) (by show 0x4011a000 + 8 * k < 18446744073709551616; omega) (by omega)
      (idT_off .WRITE h.mmu (by show 0x4011a000 + 8 * k < 281474976710656; omega))
  have em : writeLE (ML s0 k) (BitVec.ofNat 64 (0x4011a000 + 8 * k)) V.toNat 8 = ML s0 (k + 1) := by
    show _ = writeLE (ML s0 k) (BitVec.ofNat 64 (L3A + 8 * k)) (l3v k).toNat 8
    rw [hV]
    rfl
  rw [em] at s1
  have ag := agree_ML s0 (k + 1) hk
  have s2 : Triple (At s0 (pS s0 k V).adv (ML s0 (k + 1))) 1
      (At s0 ((pS s0 k V).adv.wr 15 (BitVec.ofNat 64 (k + 1))) (ML s0 (k + 1))) :=
    at_addImm (w := 0x910005ef) (x := BitVec.ofNat 64 k) (fetchOff h ag h.mmu (N := 0x400800c4) rfl rfl) rfl (by decide)
      (by decide) (Or.inr rfl) (inc_eq k hk)
  have s3 : Triple (At s0 ((pS s0 k V).adv.wr 15 (BitVec.ofNat 64 (k + 1))) (ML s0 (k + 1))) 1
      (At s0 (((pS s0 k V).adv.wr 15 (BitVec.ofNat 64 (k + 1))).fl (fC k)) (ML s0 (k + 1))) :=
    at_cmpImm (w := 0xf10801ff) (sf := true) (n := 15) (imm := 0x200) (x := BitVec.ofNat 64 (k + 1)) (f := fC k)
      (fetchOff h ag h.mmu (N := 0x400800c8) rfl rfl) rfl (by decide) (Or.inr rfl) rfl
  refine triple_weaken (Triple.seq (Triple.seq s1 s2) s3) ⟨rfl, ?_, Or.inr rfl, Or.inr rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩

/-! ## The three paths -/

theorem l3v_lo {k : Nat} (h : k < 0x80) : l3v k = dataV k := if_pos h
theorem l3v_mid {k : Nat} (h1 : 0x80 ≤ k) (h2 : k < 0xab) : l3v k = textV k := by
  unfold l3v
  rw [if_neg (by omega), if_pos h2]
theorem l3v_hi {k : Nat} (h : 0xab ≤ k) : l3v k = dataV k := by
  unfold l3v
  rw [if_neg (by omega), if_neg (by omega)]

theorem iter_lo {s0 : State} (h : BootPre s0) {k : Nat} (hk : k < 512) (hl : k < 0x80) :
    Triple (At s0 (pL s0 k) (ML s0 k)) 7 (At s0 (pZ s0 k) (ML s0 (k + 1))) := by
  have b : Triple (At s0 (q3 s0 k) (ML s0 k)) 1 (At s0 ((q3 s0 k).go 0x400800c0) (ML s0 k)) :=
    at_bcondT (w := 0x54000083) (f := fA k) (fetchOff h (agL hk) h.mmu (N := 0x400800b0) rfl rfl) rfl rfl rfl
      (by rw [condLO, fA_c hk, decide_eq_false (by omega)]; rfl) (by decide)
  have b' := triple_weaken b (q := pS s0 k (dataV k)) ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    True.intro⟩, Or.inr rfl, Or.inl rfl, rfl, rfl⟩
  exact Triple.seq (Triple.seq (iter_pre h hk) b') (iter_tail h hk (l3v_lo hl))

theorem iter_hi {s0 : State} (h : BootPre s0) {k : Nat} (hk : k < 512) (hl : 0xab ≤ k) :
    Triple (At s0 (pL s0 k) (ML s0 k)) 9 (At s0 (pZ s0 k) (ML s0 (k + 1))) := by
  have b1 : Triple (At s0 (q3 s0 k) (ML s0 k)) 1 (At s0 (q3 s0 k).adv (ML s0 k)) :=
    at_bcondF (w := 0x54000083) (f := fA k) (fetchOff h (agL hk) h.mmu (N := 0x400800b0) rfl rfl) rfl rfl
      (by rw [condLO, fA_c hk, decide_eq_true (by omega)]; rfl)
  have c : Triple (At s0 (q3 s0 k).adv (ML s0 k)) 1 (At s0 ((q3 s0 k).adv.fl (fB k)) (ML s0 k)) :=
    at_cmpShift (w := 0xeb0c021f) (sf := true) (n := 16) (k := 12) (sh := .LSL) (amt := 0) (x := a16 k)
      (y := 0x400ab000) (f := fB k) (fetchOff h (agL hk) h.mmu (N := 0x400800b4) rfl rfl) rfl (Or.inr rfl) (Or.inr rfl) rfl
  have b2 : Triple (At s0 ((q3 s0 k).adv.fl (fB k)) (ML s0 k)) 1 (At s0 (((q3 s0 k).adv.fl (fB k)).go 0x400800c0) (ML s0 k)) :=
    at_bcondT (w := 0x54000042) (f := fB k) (fetchOff h (agL hk) h.mmu (N := 0x400800b8) rfl rfl) rfl rfl rfl
      (by rw [condHS, fB_c hk, decide_eq_true hl]) (by decide)
  have b2' := triple_weaken b2 (q := pS s0 k (dataV k)) ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, True.intro⟩, Or.inr rfl, Or.inl rfl, rfl, rfl⟩
  exact Triple.seq (Triple.seq (Triple.seq (Triple.seq (iter_pre h hk) b1) c) b2') (iter_tail h hk (l3v_hi hl))

theorem iter_mid {s0 : State} (h : BootPre s0) {k : Nat} (hk : k < 512) (h1 : 0x80 ≤ k) (h2 : k < 0xab) :
    Triple (At s0 (pL s0 k) (ML s0 k)) 10 (At s0 (pZ s0 k) (ML s0 (k + 1))) := by
  have b1 : Triple (At s0 (q3 s0 k) (ML s0 k)) 1 (At s0 (q3 s0 k).adv (ML s0 k)) :=
    at_bcondF (w := 0x54000083) (f := fA k) (fetchOff h (agL hk) h.mmu (N := 0x400800b0) rfl rfl) rfl rfl
      (by rw [condLO, fA_c hk, decide_eq_true h1]; rfl)
  have c : Triple (At s0 (q3 s0 k).adv (ML s0 k)) 1 (At s0 ((q3 s0 k).adv.fl (fB k)) (ML s0 k)) :=
    at_cmpShift (w := 0xeb0c021f) (sf := true) (n := 16) (k := 12) (sh := .LSL) (amt := 0) (x := a16 k)
      (y := 0x400ab000) (f := fB k) (fetchOff h (agL hk) h.mmu (N := 0x400800b4) rfl rfl) rfl (Or.inr rfl) (Or.inr rfl) rfl
  have b2 : Triple (At s0 ((q3 s0 k).adv.fl (fB k)) (ML s0 k)) 1 (At s0 ((q3 s0 k).adv.fl (fB k)).adv (ML s0 k)) :=
    at_bcondF (w := 0x54000042) (f := fB k) (fetchOff h (agL hk) h.mmu (N := 0x400800b8) rfl rfl) rfl rfl
      (by rw [condHS, fB_c hk, decide_eq_false (by omega)])
  have o : Triple (At s0 ((q3 s0 k).adv.fl (fB k)).adv (ML s0 k)) 1
      (At s0 (((q3 s0 k).adv.fl (fB k)).adv.wr 17 (textV k)) (ML s0 k)) :=
    at_logShift (w := 0xaa0e0211) (fetchOff h (agL hk) h.mmu (N := 0x400800bc) rfl rfl) rfl (by decide) (Or.inr rfl)
      (Or.inr rfl) (by show a16 k ||| BitVec.ofNat 64 (shiftW 64 (trunc true (0x40000000000787 : BitVec 64)).toNat .LSL 0) = _
                       rw [shift0_lit]; rfl)
  have o' := triple_weaken o (q := pS s0 k (textV k)) ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, True.intro⟩, Or.inr rfl, Or.inl rfl, rfl, rfl⟩
  exact Triple.seq (Triple.seq (Triple.seq (Triple.seq (Triple.seq (iter_pre h hk) b1) c) b2) o')
    (iter_tail h hk (l3v_mid h1 h2))

/-! ## The `BOOT_L3` loop -/

theorem iter {s0 : State} (h : BootPre s0) {k : Nat} (hk : k < 512) :
    Reach (At s0 (pL s0 k) (ML s0 k)) (At s0 (pZ s0 k) (ML s0 (k + 1))) := by
  by_cases c1 : k < 0x80
  · exact reach_of (iter_lo h hk c1)
  · by_cases c2 : k < 0xab
    · exact reach_of (iter_mid h hk (by omega) c2)
    · exact reach_of (iter_hi h hk (by omega))

/-- `b.lo` back to the head. -/
theorem back {s0 : State} (h : BootPre s0) {k : Nat} (hk : k + 1 < 512) :
    Triple (At s0 (pZ s0 k) (ML s0 (k + 1))) 1 (At s0 (pL s0 (k + 1)) (ML s0 (k + 1))) := by
  have b : Triple (At s0 (pZ s0 k) (ML s0 (k + 1))) 1 (At s0 ((pZ s0 k).go 0x400800a4) (ML s0 (k + 1))) :=
    at_bcondT (w := 0x54fffec3) (f := fC k) (fetchOff h (agree_ML s0 (k + 1) (by omega)) h.mmu (N := 0x400800cc) rfl rfl)
      rfl rfl rfl (by rw [condLO, fC_c (by omega : k < 512), decide_eq_false (by omega)]; rfl) (by decide)
  exact triple_weaken b ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, Or.inr rfl, Or.inl rfl,
    rfl, rfl⟩

/-- `b.lo` falls through after entry 511. -/
theorem exitL {s0 : State} (h : BootPre s0) : Triple (At s0 (pZ s0 511) (ML s0 512)) 1 (At s0 (pb0 s0) (ML s0 512)) := by
  have b : Triple (At s0 (pZ s0 511) (ML s0 512)) 1 (At s0 (pZ s0 511).adv (ML s0 512)) :=
    at_bcondF (w := 0x54fffec3) (f := fC 511) (fetchOff h (agree_ML s0 512 (by decide)) h.mmu (N := 0x400800cc) rfl rfl)
      rfl rfl (by rw [condLO, fC_c (by decide : 511 < 512), decide_eq_true (by decide)]; rfl)
  exact triple_weaken b ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, Or.inr rfl, Or.inl rfl,
    rfl, rfl⟩

theorem l3_upto {s0 : State} (h : BootPre s0) :
    ∀ j, j < 512 → Reach (At s0 (pL s0 0) (ML s0 0)) (At s0 (pL s0 j) (ML s0 j)) := by
  intro j
  induction j with
  | zero => intro _; exact reach_refl _
  | succ j ih =>
    intro hj
    exact reach_trans (reach_trans (ih (by omega)) (iter h (by omega))) (reach_of (back h hj))

/-- The whole `BOOT_L3` loop: 512 iterations, from the head with `x15 = 0`
to the fall-through with every entry written. -/
theorem l3Loop {s0 : State} (h : BootPre s0) : Reach (At s0 (pL s0 0) (ML s0 0)) (At s0 (pb0 s0) (ML s0 512)) :=
  reach_trans (reach_trans (l3_upto h 511 (by decide)) (iter h (by decide))) (reach_of (exitL h))

/-! ## The `.bss` loop -/

/-- The system registers after `__pt_cpu_setup`. -/
def sysOn : List (Nat × BitVec 64) :=
  [(sreg 3 0 12 0 0, 0x40080800), (sreg 3 0 1 0 0, 0x30d81805), (sreg 3 0 2 0 0, 0x40118000),
    (sreg 3 0 2 0 2, 0x80803519), (sreg 3 0 10 2 0, 0xff00), (sreg 3 0 14 1 0, 0x3), (sreg 3 3 14 3 1, 0),
    (sreg 3 3 14 2 1, 0), (sreg 3 0 13 0 4, 0), (sreg 3 3 13 0 3, 0), (sreg 3 3 9 14 0, 0), (sreg 2 0 0 2 2, 0),
    (sreg 3 0 1 0 2, 0x300000)]

/-- The head of the `.bss` loop (`0x400800e8`) before store `i`. -/
def pB (s0 : State) (i : Nat) : Pt :=
  ⟨0x400800e8, [(10, 0x40130260), (9, BitVec.ofNat 64 (BSS0 + 16 * i)), (30, 0x400800d8), (15, 0x200),
    (14, 0x40000000000787), (13, 0x60000000000707), (12, 0x400ab000), (11, 0x40000000), (20, 0x1), (19, 0x0),
    (0, s0.rX 0)], .some 0x40171000, .none, sysOn, true⟩

def fD (i : Nat) : BitVec.Nzcv :=
  (addWithCarry true (trunc true (BitVec.ofNat 64 (BSS0 + 16 * i)))
    (~~~(BitVec.ofNat 64 (shiftW 64 (trunc true (0x40130260 : BitVec 64)).toNat .LSL 0))) true).2

theorem fD_c {i : Nat} (hi : i ≤ NB) : (fD i).c = decide (NB ≤ i) := by
  unfold fD
  rw [cmp_c]
  have e : (BitVec.ofNat 64 (BSS0 + 16 * i)).toNat = BSS0 + 16 * i := toNat_ofNat_lt (by unfold BSS0; unfold NB at hi; omega)
  by_cases c : NB ≤ i
  · rw [decide_eq_true c, decide_eq_true (by rw [e]; unfold NB at c; show 0x40130260 ≤ 0x4011c000 + 16 * i; omega)]
  · rw [decide_eq_false c, decide_eq_false (by rw [e]; unfold NB at c; show ¬0x40130260 ≤ 0x4011c000 + 16 * i; omega)]

theorem onB {s0 : State} : OnRegs (applySys sysOn s0.sys) := onRegs_of rfl rfl rfl

theorem bss_step {s0 : State} (h : BootPre s0) {i : Nat} (hi : i < NB) :
    Triple (At s0 (pB s0 i) (MB s0 i)) 4 (At s0 (pB s0 (i + 1)) (MB s0 (i + 1))) := by
  have hi' : i ≤ NB := Nat.le_of_lt hi
  have ag := agree_MB s0 i hi'
  have km := bootK_mem h i hi'
  unfold NB at hi
  have c : Triple (At s0 (pB s0 i) (MB s0 i)) 1 (At s0 ((pB s0 i).fl (fD i)) (MB s0 i)) :=
    at_cmpShift (w := 0xeb0a013f) (sf := true) (n := 9) (k := 10) (sh := .LSL) (amt := 0)
      (x := BitVec.ofNat 64 (BSS0 + 16 * i)) (y := 0x40130260) (f := fD i)
      (fetchOn h ag onB km (N := 0x400800e8) rfl rfl) rfl (Or.inr rfl) (Or.inr rfl) rfl
  have b : Triple (At s0 ((pB s0 i).fl (fD i)) (MB s0 i)) 1 (At s0 ((pB s0 i).fl (fD i)).adv (MB s0 i)) :=
    at_bcondF (w := 0x54000062) (f := fD i) (fetchOn h ag onB km (N := 0x400800ec) rfl rfl) rfl rfl
      (by rw [condHS, fD_c hi', decide_eq_false (by unfold NB; omega)])
  have st : Triple (At s0 ((pB s0 i).fl (fD i)).adv (MB s0 i)) 1
      (At s0 (((pB s0 i).fl (fD i)).adv.wr 9 (BitVec.ofNat 64 (BSS0 + 16 * i) + 16)) (MB s0 (i + 1))) :=
    at_stpZeroPost (w := 0xa8817d3f) (A := BSS0 + 16 * i) (off := 16) (fetchOn h ag onB km (N := 0x400800f0) rfl rfl) rfl
      (by decide) (Or.inr rfl) (by unfold BSS0; omega) (by unfold BSS0; omega)
      (idT_on onB km (by unfold BSS0; omega) (by unfold BSS0; omega) (by unfold Allowed BSS0; omega))
      (idT_on onB km (by unfold BSS0; omega) (by unfold BSS0; omega) (by unfold Allowed BSS0; omega))
  have e : BitVec.ofNat 64 (BSS0 + 16 * i) + 16 = BitVec.ofNat 64 (BSS0 + 16 * (i + 1)) := by
    rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat_add_ofNat]
    exact congrArg (BitVec.ofNat 64) (by omega)
  rw [e] at st
  have ag' := agree_MB s0 (i + 1) (by unfold NB; omega)
  have km' := bootK_mem h (i + 1) (by unfold NB; omega)
  have j : Triple (At s0 (((pB s0 i).fl (fD i)).adv.wr 9 (BitVec.ofNat 64 (BSS0 + 16 * (i + 1)))) (MB s0 (i + 1))) 1
      (At s0 ((((pB s0 i).fl (fD i)).adv.wr 9 (BitVec.ofNat 64 (BSS0 + 16 * (i + 1)))).go 0x400800e8) (MB s0 (i + 1))) :=
    at_b (w := 0x17fffffd) (fetchOn h ag' onB km' (N := 0x400800f4) rfl rfl) rfl rfl (by decide)
  exact triple_weaken (Triple.seq (Triple.seq (Triple.seq c b) st) j)
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, Or.inr rfl, Or.inl rfl, rfl, rfl⟩

theorem bss_upto {s0 : State} (h : BootPre s0) :
    ∀ i, i ≤ NB → Reach (At s0 (pB s0 0) (MB s0 0)) (At s0 (pB s0 i) (MB s0 i)) := by
  intro i
  induction i with
  | zero => intro _; exact reach_refl _
  | succ i ih =>
    intro hi
    exact reach_trans (ih (by omega)) (reach_of (bss_step h (by omega)))

theorem exitB {s0 : State} (h : BootPre s0) : Triple (At s0 (pB s0 NB) (MB s0 NB)) 2 (At s0 (pc0 s0) (MB s0 NB)) := by
  have ag := agree_MB s0 NB (Nat.le_refl _)
  have km := bootK_mem h NB (Nat.le_refl _)
  have c : Triple (At s0 (pB s0 NB) (MB s0 NB)) 1 (At s0 ((pB s0 NB).fl (fD NB)) (MB s0 NB)) :=
    at_cmpShift (w := 0xeb0a013f) (sf := true) (n := 9) (k := 10) (sh := .LSL) (amt := 0)
      (x := BitVec.ofNat 64 (BSS0 + 16 * NB)) (y := 0x40130260) (f := fD NB)
      (fetchOn h ag onB km (N := 0x400800e8) rfl rfl) rfl (Or.inr rfl) (Or.inr rfl) rfl
  have b : Triple (At s0 ((pB s0 NB).fl (fD NB)) (MB s0 NB)) 1 (At s0 (((pB s0 NB).fl (fD NB)).go 0x400800f8) (MB s0 NB)) :=
    at_bcondT (w := 0x54000062) (f := fD NB) (fetchOn h ag onB km (N := 0x400800ec) rfl rfl) rfl rfl rfl
      (by rw [condHS, fD_c (Nat.le_refl _), decide_eq_true (Nat.le_refl _)]) (by decide)
  exact triple_weaken (Triple.seq c b)
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, Or.inr rfl, Or.inl rfl, rfl, rfl⟩

/-- The whole `.bss` loop: `NB = 0x1426` 16-byte stores, MMU on. -/
theorem bssLoop {s0 : State} (h : BootPre s0) : Reach (At s0 (pB s0 0) (MB s0 0)) (At s0 (pc0 s0) (MB s0 NB)) :=
  reach_trans (bss_upto h NB (Nat.le_refl _)) (reach_of (exitB h))

end PtOs.Boot

/-!
# Symbolic execution of the exception paths

Lemmas for running pt-os's exception vectors and its EL0 entry and exit
code (PHASE2.md 2.5) on a symbolic state, on top of `Arm64.SymExec`:

* `wordAt`, `CodeOk`: a code region (its words in memory, aligned, not
  written, fetched through the identity map) and the fetch of word `k`;
* `Ctx r W s`: the translation context of a path: `s` has the reference
  state `r`'s translation registers and EL, and `r`'s memory outside the
  bytes `W` the path writes;
* `Span`: the bytes `[F + a, F + c)` hold a byte image, grown at either
  end (a trap frame is filled from offset 16 up, then its first 16 bytes);
* step lemmas for the forms `SymExec` lacks: pre- and post-indexed pairs,
  `MOVZ`, `B`, `BL`, `CBNZ`, `ERET` and the `Q` pairs of the SIMD&FP
  extension;
* exception entry: every exception `xstep` takes is the model's
  `takeException` from the state before the step, with the vector
  registers unchanged, and from EL0 it lands at `VBAR_EL1 + 0x400`.
-/

import Arm64.SymExec

namespace Arm64

/-! ## Code regions -/

/-- Word `k` of a list of instruction words (0 past the end). -/
def wordAt : List (BitVec 32) → Nat → BitVec 32
  | [], _ => 0
  | w :: _, 0 => w
  | _ :: ws, n + 1 => wordAt ws n

/-- `p 0 && … && p (n - 1)`, evaluated by `decide`. -/
def forallBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => forallBelow p n && p n

theorem forallBelow_spec (p : Nat → Bool) : ∀ n, forallBelow p n = true → ∀ i, i < n → p i = true := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_succ_le_zero i)
  | succ n ih =>
    intro h i hi
    have h2 : (forallBelow p n && p n) = true := h
    have hl : forallBelow p n = true := by
      cases e : forallBelow p n
      · rw [e] at h2; cases h2
      · rfl
    have hr : p n = true := by
      rw [hl] at h2
      exact h2
    by_cases e : i = n
    · rw [e]; exact hr
    · exact ih hl i (by omega)

theorem ofNat_add_four (A : Nat) : BitVec.ofNat 64 A + 4 = BitVec.ofNat 64 (A + 4) := ofNat_add_ofNat A 4

/-- `codeAt` word by word. -/
theorem codeAt_wordAt (mem : BitVec 64 → BitVec 8) (ws : List (BitVec 32)) :
    ∀ A, codeAt mem (BitVec.ofNat 64 A) ws →
      ∀ k, k < ws.length → readLE mem (BitVec.ofNat 64 (A + 4 * k)) 4 = (wordAt ws k).toNat := by
  induction ws with
  | nil => intro A _ k hk; exact absurd hk (Nat.not_succ_le_zero k)
  | cons w ws ih =>
    intro A h k hk
    cases k with
    | zero =>
      show readLE mem (BitVec.ofNat 64 (A + 4 * 0)) 4 = w.toNat
      rw [Nat.mul_zero, Nat.add_zero]
      exact h.1
    | succ k =>
      have h2 : codeAt mem (BitVec.ofNat 64 (A + 4)) ws := by
        rw [← ofNat_add_four]
        exact h.2
      have e : A + 4 * (k + 1) = A + 4 + 4 * k := by omega
      rw [e]
      have hk' : k + 1 < ws.length + 1 := hk
      exact ih (A + 4) h2 k (by omega)

/-- A code region of the path with reference state `r` and written bytes
`W`: the words `ws` at `A` in `r`'s memory, word-aligned, not in `W`, and
fetched through the identity map. -/
structure CodeOk (r : State) (W : Nat → Prop) (A : Nat) (ws : List (BitVec 32)) : Prop where
  words : ∀ k, k < ws.length → readLE r.mem (BitVec.ofNat 64 (A + 4 * k)) 4 = (wordAt ws k).toNat
  al : A % 4 = 0
  lt : A + 4 * ws.length ≤ 2 ^ 64
  nw : ∀ y, A ≤ y → y < A + 4 * ws.length → ¬ W y
  fetch : ∀ k, k < ws.length → IdAt r W .FETCH (BitVec.ofNat 64 (A + 4 * k))

/-- The translation context of a path: `s` has the translation registers
and the EL of the reference state `r`, and its memory outside the written
bytes `W`. -/
structure Ctx (r : State) (W : Nat → Prop) (s : State) : Prop where
  sctlr : s.sys.SCTLR_EL1 = r.sys.SCTLR_EL1
  tcr : s.sys.TCR_EL1 = r.sys.TCR_EL1
  ttbr0 : s.sys.TTBR0_EL1 = r.sys.TTBR0_EL1
  mair : s.sys.MAIR_EL1 = r.sys.MAIR_EL1
  el : s.PSTATE.EL = r.PSTATE.EL
  mem : Agree s.mem r.mem W

theorem ctx_refl (r : State) (W : Nat → Prop) : Ctx r W r := ⟨rfl, rfl, rfl, rfl, rfl, agree_refl _ _⟩

theorem agree_trans {m1 m2 m3 : BitVec 64 → BitVec 8} {V W : Nat → Prop} (h1 : Agree m1 m2 V) (h2 : Agree m2 m3 W)
    (hsub : ∀ y, V y → W y) : Agree m1 m3 W :=
  fun x hx => (h1 x (fun h => hx (hsub _ h))).trans (h2 x hx)

/-- A later state of a segment entered in `y`: the translation registers and
EL of `y`, memory as `y`'s outside `V ⊆ W`. -/
theorem ctx_step {r y s : State} {V W : Nat → Prop} (hy : Ctx r W y) (h1 : s.sys.SCTLR_EL1 = y.sys.SCTLR_EL1)
    (h2 : s.sys.TCR_EL1 = y.sys.TCR_EL1) (h3 : s.sys.TTBR0_EL1 = y.sys.TTBR0_EL1)
    (h4 : s.sys.MAIR_EL1 = y.sys.MAIR_EL1) (h5 : s.PSTATE.EL = y.PSTATE.EL) (hm : Agree s.mem y.mem V)
    (hsub : ∀ v, V v → W v) : Ctx r W s :=
  ⟨h1.trans hy.sctlr, h2.trans hy.tcr, h3.trans hy.ttbr0, h4.trans hy.mair, h5.trans hy.el,
    agree_trans hm hy.mem hsub⟩

/-- An access the path's context translates to itself. -/
theorem ctx_tr {r s : State} {W : Nat → Prop} (hs : Ctx r W s) {acc : AccType} {va : BitVec 64}
    (h : IdAt r W acc va) : ∃ d, translate s acc va = .ok va d :=
  h s hs.sctlr hs.tcr hs.ttbr0 hs.mair hs.el hs.mem

theorem code_arith (A n k P : Nat) (hk : k < n) (hal : A % 4 = 0) (hlt : A + 4 * n ≤ P) :
    A + 4 * k < P ∧ (A + 4 * k) % 4 = 0 ∧ A + 4 * k + 4 ≤ P ∧
      ∀ y, A + 4 * k ≤ y → y < A + 4 * k + 4 → A ≤ y ∧ y < A + 4 * n :=
  ⟨by omega, by omega, by omega, fun _ h1 h2 => ⟨by omega, by omega⟩⟩

/-- The fetch of word `k` of a code region. -/
theorem code_fetch {r : State} {W : Nat → Prop} {A : Nat} {ws : List (BitVec 32)} (hc : CodeOk r W A ws)
    {s : State} (hs : Ctx r W s) (k : Nat) (hk : k < ws.length) (w : BitVec 32) (hw : wordAt ws k = w)
    (hpc : s.PC = BitVec.ofNat 64 (A + 4 * k)) : fetch (translate s) s = .ok w := by
  obtain ⟨hlt, hal, h4, hy⟩ := code_arith A ws.length k (2 ^ 64) hk hc.al hc.lt
  have ht : (BitVec.ofNat 64 (A + 4 * k)).toNat = A + 4 * k := toNat_ofNat_lt hlt
  apply fetch_of r s W _ w hpc hs.sctlr hs.tcr hs.ttbr0 hs.mair hs.el hs.mem (hc.fetch k hk)
  · rw [ht]; exact hal
  · intro y hy1 hy2
    rw [ht] at hy1 hy2
    obtain ⟨a, b⟩ := hy y hy1 hy2
    exact hc.nw y a b
  · rw [ht]; exact h4
  · rw [hc.words k hk, hw]

/-- The PC after a sequential instruction at word `k`. -/
theorem pc_add4 (p : BitVec 64) (A k k' : Nat) (hk : k + 1 = k') (h : p = BitVec.ofNat 64 (A + 4 * k)) :
    p + 4 = BitVec.ofNat 64 (A + 4 * k') := by
  rw [h, ofNat_add_four, ← hk]
  have e : A + 4 * k + 4 = A + 4 * (k + 1) := by omega
  rw [e]

/-- The PC after a taken branch at word `k`. -/
theorem pc_jump (p off : BitVec 64) (A k A' k' : Nat) (h : p = BitVec.ofNat 64 (A + 4 * k))
    (he : BitVec.ofNat 64 (A + 4 * k) + off = BitVec.ofNat 64 (A' + 4 * k')) : p + off = BitVec.ofNat 64 (A' + 4 * k') := by
  rw [h]
  exact he

/-! ## The PC after a step

A state written as `{ s' with PC := s.PC + 4 }` has its PC syntactically
in terms of the previous state `s`; these lemmas (over variables, so
cheap to check) bridge the `State.next` forms the step lemmas produce. -/

theorem wX_PC (s : State) (t : Nat) (v : BitVec 64) : (s.wX t v).PC = s.PC := by
  unfold State.wX
  by_cases h : t < 31
  · rw [dif_pos h]
  · rw [dif_neg h]

theorem next_wX (s : State) (t : Nat) (v : BitVec 64) : (s.wX t v).next = { s.wX t v with PC := s.PC + 4 } := by
  show ({ s.wX t v with PC := (s.wX t v).PC + 4 } : State) = _
  rw [wX_PC]

theorem next_wX2 (s : State) (t t2 : Nat) (v1 v2 : BitVec 64) :
    ((s.wX t v1).wX t2 v2).next = { (s.wX t v1).wX t2 v2 with PC := s.PC + 4 } := by
  show ({ (s.wX t v1).wX t2 v2 with PC := ((s.wX t v1).wX t2 v2).PC + 4 } : State) = _
  rw [wX_PC, wX_PC]

theorem next_sys (s : State) (r : SysRegs) : ({ s with sys := r } : State).next = { s with sys := r, PC := s.PC + 4 } :=
  rfl

theorem next_spEl0 (s : State) (v : BitVec 64) :
    ({ s with SP_EL0 := v } : State).next = { s with SP_EL0 := v, PC := s.PC + 4 } :=
  rfl

theorem next_post (s : State) (t t2 : Nat) (v1 v2 v : BitVec 64) :
    ({ (s.wX t v1).wX t2 v2 with SP_EL1 := v } : State).next = { (s.wX t v1).wX t2 v2 with SP_EL1 := v, PC := s.PC + 4 } := by
  show ({ ({ (s.wX t v1).wX t2 v2 with SP_EL1 := v } : State) with PC := ((s.wX t v1).wX t2 v2).PC + 4 } : State) = _
  rw [wX_PC, wX_PC]

/-! ## Byte images of a region -/

/-- The bytes `[F + a, F + c)` hold `E a, …, E (c - 1)`. -/
def Span (m : BitVec 64 → BitVec 8) (F a c : Nat) (E : Nat → BitVec 8) : Prop :=
  ∀ j, a ≤ j → j < c → m (BitVec.ofNat 64 (F + j)) = E j

theorem span_empty (m : BitVec 64 → BitVec 8) (F a : Nat) (E : Nat → BitVec 8) : Span m F a a E :=
  fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)

/-- The next `n` bytes written with the image, at the top. -/
theorem span_write {m : BitVec 64 → BitVec 8} {F a c : Nat} {E : Nat → BitVec 8} (hp : Span m F a c E) (v n : Nat)
    (hF : F + c + n ≤ 2 ^ 64) (hv : ∀ j, j < n → BitVec.ofNat 8 (v >>> (8 * j)) = E (c + j)) :
    Span (writeLE m (BitVec.ofNat 64 (F + c)) v n) F a (c + n) E := by
  intro j ha hj
  by_cases hlt : j < c
  · rw [writeLE_out m (F + c) v n _ (by omega) (by rw [toNat_ofNat_lt (A := F + j) (by omega)]; omega)]
    exact hp j ha hlt
  · have e : BitVec.ofNat 64 (F + j) = BitVec.ofNat 64 (F + c) + BitVec.ofNat 64 (j - c) := by
      rw [ofNat_add_ofNat]
      have : F + j = F + c + (j - c) := by omega
      rw [this]
    rw [e, writeLE_at m _ v n (j - c) (by omega) (by omega)]
    have := hv (j - c) (by omega)
    have e2 : c + (j - c) = j := by omega
    rw [e2] at this
    exact this

/-- The `n` bytes below the image written with it, at the bottom. -/
theorem span_front {m : BitVec 64 → BitVec 8} {F a c n : Nat} {E : Nat → BitVec 8} (hp : Span m F (a + n) c E) (v : Nat)
    (hF : F + c ≤ 2 ^ 64) (hn : a + n ≤ c) (hv : ∀ j, j < n → BitVec.ofNat 8 (v >>> (8 * j)) = E (a + j)) :
    Span (writeLE m (BitVec.ofNat 64 (F + a)) v n) F a c E := by
  intro j ha hj
  by_cases hlt : j < a + n
  · have e : BitVec.ofNat 64 (F + j) = BitVec.ofNat 64 (F + a) + BitVec.ofNat 64 (j - a) := by
      rw [ofNat_add_ofNat]
      have : F + j = F + a + (j - a) := by omega
      rw [this]
    rw [e, writeLE_at m _ v n (j - a) (by omega) (by omega)]
    have := hv (j - a) (by omega)
    have e2 : a + (j - a) = j := by omega
    rw [e2] at this
    exact this
  · rw [writeLE_out m (F + a) v n _ (by omega) (by rw [toNat_ofNat_lt (A := F + j) (by omega)]; omega)]
    exact hp j (by omega) hj

/-- A write outside the image keeps it. -/
theorem span_out {m : BitVec 64 → BitVec 8} {F a c : Nat} {E : Nat → BitVec 8} (hp : Span m F a c E) (A v n : Nat)
    (hF : F + c ≤ 2 ^ 64) (hA : A + n ≤ 2 ^ 64) (h : A + n ≤ F + a ∨ F + c ≤ A) :
    Span (writeLE m (BitVec.ofNat 64 A) v n) F a c E := by
  intro j ha hj
  rw [writeLE_out m A v n _ hA (by rw [toNat_ofNat_lt (A := F + j) (by omega)]; omega)]
  exact hp j ha hj

/-- An image outside the bytes another memory may differ in. -/
theorem span_agree {m m' : BitVec 64 → BitVec 8} {F a c : Nat} {E : Nat → BitVec 8} {W : Nat → Prop}
    (hp : Span m F a c E) (hag : Agree m' m W) (hW : ∀ y, F + a ≤ y → y < F + c → ¬ W y) (hF : F + c ≤ 2 ^ 64) :
    Span m' F a c E := by
  intro j ha hj
  rw [hag _ (by rw [toNat_ofNat_lt (A := F + j) (by omega)]; exact hW _ (by omega) (by omega))]
  exact hp j ha hj

/-- Two adjacent images. -/
theorem span_concat {m : BitVec 64 → BitVec 8} {F a b c : Nat} {E : Nat → BitVec 8} (h1 : Span m F a b E)
    (h2 : Span m F b c E) : Span m F a c E := by
  intro j ha hj
  by_cases hb : j < b
  · exact h1 j ha hb
  · exact h2 j (by omega) hj

/-- Reading `n` bytes of the image. -/
theorem readLE_span {m : BitVec 64 → BitVec 8} {F a c : Nat} {E : Nat → BitVec 8} (hp : Span m F a c E) (v o n : Nat)
    (ho : a ≤ o) (hon : o + n ≤ c) (hF : F + c ≤ 2 ^ 64) (hb : ∀ k, k < n → E (o + k) = BitVec.ofNat 8 (v >>> (8 * k))) :
    readLE m (BitVec.ofNat 64 (F + o)) n = v % 2 ^ (8 * n) := by
  have h := readLE_bytes m (F + o) v n (fun k hk => by
    have e : F + o + k = F + (o + k) := Nat.add_assoc _ _ _
    rw [e, hp (o + k) (by omega) (by omega)]
    exact hb k hk) n 0 (by omega)
  rw [Nat.add_zero, Nat.mul_zero, Nat.shiftRight_zero] at h
  exact h

/-! ## Registers and addresses -/

/-- `Xn + off` for a general register `n` holding `B`, as a `Nat` address. -/
theorem addr_reg (s : State) (n B o : Nat) (off : BitVec 64) (hn : n < 31) (hs : s.rX n = BitVec.ofNat 64 B)
    (ho : off = BitVec.ofNat 64 o) : s.rXSP n + off = BitVec.ofNat 64 (B + o) := by
  rw [rXSP_lt s n hn, hs, ho, ofNat_add_ofNat]

theorem rX_lt_mk (s : State) (n : Nat) (h : n < 31) : s.rX n = s.R ⟨n, h⟩ := by
  unfold State.rX
  rw [dif_pos h]

/-! ## Step lemmas -/

theorem wXSP_31_mem (s : State) (m : BitVec 64 → BitVec 8) (v : BitVec 64) (hEL : s.PSTATE.EL = .EL1)
    (hSP : s.PSTATE.SPSel = true) : ({ s with mem := m } : State).wXSP 31 v = { s with mem := m, SP_EL1 := v } :=
  wXSP_31 { s with mem := m } v hEL hSP

/-- `STP Xt, Xt2, [SP, #off]!` (pre-index, 64-bit) at EL1h. -/
theorem exec_stp_pre (tr : Translator) (s : State) (t t2 : Nat) (off a a2 : BitVec 64) (hEL : s.PSTATE.EL = .EL1)
    (hSP : s.PSTATE.SPSel = true) (ha : s.SP_EL1 + off = a) (ha2 : a + BitVec.ofNat 64 8 = a2)
    (hal : a.toNat % 8 = 0) (hal2 : a2.toNat % 8 = 0)
    (ht : ∃ d, tr .WRITE a = .ok a d) (ht2 : ∃ d, tr .WRITE a2 = .ok a2 d) :
    exec false tr (.LDST_PAIR .STORE 3 false t t2 31 off true false) s =
      .ok { s with mem := writeLE (writeLE s.mem a (s.rX t).toNat 8) a2 (s.rX t2).toNat 8, SP_EL1 := a,
                   PC := s.PC + 4 } := by
  have e1 : s.rXSP 31 + off = a := by rw [rXSP_31 s hEL hSP]; exact ha
  have ha2' : a + BitVec.ofNat 64 (2 ^ 3) = a2 := ha2
  show ((memWrite tr s (s.rXSP 31 + off) (2 ^ 3) (storeVal s t (2 ^ 3)) false).bind fun s1 =>
    (memWrite tr s1 (s.rXSP 31 + off + BitVec.ofNat 64 (2 ^ 3)) (2 ^ 3) (storeVal s t2 (2 ^ 3)) false).bind
      fun s2 => Res.ok (State.next (if true = true then s2.wXSP 31 (s.rXSP 31 + off) else s2))) = _
  rw [e1, ha2', memWrite_id tr s a _ _ hal ht]
  show ((memWrite tr { s with mem := writeLE s.mem a (storeVal s t (2 ^ 3)) (2 ^ 3) } a2 (2 ^ 3)
      (storeVal s t2 (2 ^ 3)) false).bind fun s2 => Res.ok (State.next (if true = true then s2.wXSP 31 a else s2))) = _
  rw [memWrite_id tr _ a2 _ _ hal2 ht2]
  show Res.ok (State.next (({ s with mem := writeLE (writeLE s.mem a (storeVal s t 8) 8) a2 (storeVal s t2 8) 8 } : State).wXSP 31 a)) = _
  rw [wXSP_31_mem s _ a hEL hSP, storeVal_8, storeVal_8]
  rfl

/-- `LDP Xt, Xt2, [SP], #off` (post-index, 64-bit) at EL1h. -/
theorem exec_ldp_post (tr : Translator) (s : State) (t t2 : Nat) (off a2 : BitVec 64) (r1 r2 : Nat) (ht31 : t < 31)
    (ht231 : t2 < 31) (hEL : s.PSTATE.EL = .EL1) (hSP : s.PSTATE.SPSel = true)
    (ha2 : s.SP_EL1 + BitVec.ofNat 64 8 = a2) (hal : s.SP_EL1.toNat % 8 = 0) (hal2 : a2.toNat % 8 = 0)
    (ht : ∃ d, tr .READ s.SP_EL1 = .ok s.SP_EL1 d) (ht2 : ∃ d, tr .READ a2 = .ok a2 d)
    (hr1 : readLE s.mem s.SP_EL1 8 = r1) (hr2 : readLE s.mem a2 8 = r2) :
    exec false tr (.LDST_PAIR .LOAD 3 false t t2 31 off true true) s =
      .ok { ((s.wX t (BitVec.ofNat 64 r1)).wX t2 (BitVec.ofNat 64 r2)) with SP_EL1 := s.SP_EL1 + off }.next := by
  have e1 : s.rXSP 31 = s.SP_EL1 := rXSP_31 s hEL hSP
  have ha2' : s.SP_EL1 + BitVec.ofNat 64 (2 ^ 3) = a2 := ha2
  show ((memRead tr s (s.rXSP 31) (2 ^ 3) false).bind fun v1 =>
    (memRead tr s (s.rXSP 31 + BitVec.ofNat 64 (2 ^ 3)) (2 ^ 3) false).bind fun v2 =>
      Res.ok (State.next (if (true && (31 == t || 31 == t2) && 31 != 31) = true
        then (s.wX t (loadExt (2 ^ 3) false (if 3 == 3 || false then 64 else 32) v1)).wX t2
          (loadExt (2 ^ 3) false (if 3 == 3 || false then 64 else 32) v2)
        else ((s.wX t (loadExt (2 ^ 3) false (if 3 == 3 || false then 64 else 32) v1)).wX t2
          (loadExt (2 ^ 3) false (if 3 == 3 || false then 64 else 32) v2)).wXSP 31 (s.rXSP 31 + off)))) = _
  rw [e1, ha2', memRead_id tr s _ _ hal ht, memRead_id tr s a2 _ hal2 ht2]
  have hc : (true && (31 == t || 31 == t2) && 31 != 31) = false := by cases (31 == t || 31 == t2) <;> rfl
  rw [hc]
  show Res.ok (State.next (((s.wX t (loadExt 8 false 64 (readLE s.mem s.SP_EL1 8))).wX t2
    (loadExt 8 false 64 (readLE s.mem a2 8))).wXSP 31 (s.SP_EL1 + off))) = _
  rw [loadExt_8', loadExt_8', hr1, hr2]
  have h1 : ((s.wX t (BitVec.ofNat 64 r1)).wX t2 (BitVec.ofNat 64 r2)).PSTATE.EL = .EL1 := by
    unfold State.wX
    rw [dif_pos ht31, dif_pos ht231]
    exact hEL
  have h2 : ((s.wX t (BitVec.ofNat 64 r1)).wX t2 (BitVec.ofNat 64 r2)).PSTATE.SPSel = true := by
    unfold State.wX
    rw [dif_pos ht31, dif_pos ht231]
    exact hSP
  rw [wXSP_31 _ _ h1 h2]

/-- `MOVZ Xd, #imm` (`MOV Xd, #imm`, `hw = 0`). -/
theorem exec_movz (tr : Translator) (s : State) (d : Nat) (imm : BitVec 16) :
    exec false tr (.MOVE_WIDE true .Z d imm 0) s = .ok (s.wX d (BitVec.ofNat 64 imm.toNat)).next := by
  show Res.ok (State.next (s.wX d (BitVec.ofNat 64 (imm.toNat * 2 ^ 0)))) = _
  rw [Nat.pow_zero, Nat.mul_one]

/-- `B off`. -/
theorem exec_b (tr : Translator) (s : State) (off : BitVec 64) :
    exec false tr (.B false off) s = .ok { s with PC := s.PC + off } := rfl

/-- `BL off`. -/
theorem exec_bl (tr : Translator) (s : State) (off : BitVec 64) :
    exec false tr (.B true off) s = .ok { s.wX 30 (s.PC + 4) with PC := s.PC + off } := rfl

/-- `CBNZ Wt, off`, not taken. -/
theorem exec_cbnzW_zero (tr : Translator) (s : State) (t : Nat) (off : BitVec 64)
    (hz : (trunc false (s.rX t)).toNat = 0) : exec false tr (.CBZ false true t off) s = .ok s.next := by
  show Res.ok (if ((trunc false (s.rX t)).toNat == 0) != true then { s with PC := s.PC + off } else s.next) = _
  rw [hz]
  rfl

/-- `CBNZ Wt, off`, taken. -/
theorem exec_cbnzW_ne (tr : Translator) (s : State) (t : Nat) (off : BitVec 64)
    (hz : (trunc false (s.rX t)).toNat ≠ 0) : exec false tr (.CBZ false true t off) s = .ok { s with PC := s.PC + off } := by
  show Res.ok (if ((trunc false (s.rX t)).toNat == 0) != true then { s with PC := s.PC + off } else s.next) = _
  have e : ((trunc false (s.rX t)).toNat == 0) = false := by
    cases h : ((trunc false (s.rX t)).toNat == 0)
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true _ _ h) hz
  rw [e]
  rfl

/-- `ERET` at EL1. -/
theorem exec_eret (tr : Translator) (s : State) (hEL : s.PSTATE.EL = .EL1) : exec false tr .ERET s = .ok (eret s) := by
  show (match s.PSTATE.EL with
    | .EL0 => Res.exc .UNDEFINED
    | .EL1 => .ok (eret s)) = _
  rw [hEL]

/-! ## `Q` pairs -/

theorem execFp_stpQ (tr : Translator) (x : XState) (t t2 n : Nat) (off a a2 : BitVec 64)
    (ha : x.core.rXSP n + off = a) (ha2 : a + BitVec.ofNat 64 16 = a2) (hal : a.toNat % 16 = 0) (hal2 : a2.toNat % 16 = 0)
    (ht : ∃ d, tr .WRITE a = .ok a d) (ht2 : ∃ d, tr .WRITE a2 = .ok a2 d) :
    execFpPair tr { load := false, q := true, t := t, t2 := t2, n := n, off := off } x =
      .ok ⟨{ x.core with mem := writeLE (writeLE x.core.mem a (x.rQ t).toNat 16) a2 (x.rQ t2).toNat 16,
                         PC := x.core.PC + 4 }, x.V⟩ := by
  show ((memWrite tr x.core (x.core.rXSP n + off) 16 (x.rQ t).toNat false).bind fun s1 =>
    (memWrite tr s1 (x.core.rXSP n + off + BitVec.ofNat 64 16) 16 (x.rQ t2).toNat false).bind fun s2 =>
      Res.ok ({ core := s2.next, V := x.V } : XState)) = _
  rw [ha, ha2, memWrite_id tr x.core a _ _ hal ht]
  show ((memWrite tr { x.core with mem := writeLE x.core.mem a (x.rQ t).toNat 16 } a2 16 (x.rQ t2).toNat false).bind
    fun s2 => Res.ok ({ core := s2.next, V := x.V } : XState)) = _
  rw [memWrite_id tr _ a2 _ _ hal2 ht2]
  rfl

theorem execFp_ldpQ (tr : Translator) (x : XState) (t t2 n : Nat) (off a a2 : BitVec 64) (r1 r2 : Nat)
    (ha : x.core.rXSP n + off = a) (ha2 : a + BitVec.ofNat 64 16 = a2) (hal : a.toNat % 16 = 0) (hal2 : a2.toNat % 16 = 0)
    (ht : ∃ d, tr .READ a = .ok a d) (ht2 : ∃ d, tr .READ a2 = .ok a2 d) (hr1 : readLE x.core.mem a 16 = r1)
    (hr2 : readLE x.core.mem a2 16 = r2) :
    execFpPair tr { load := true, q := true, t := t, t2 := t2, n := n, off := off } x =
      .ok { core := x.core.next, V := ((x.wQ t (BitVec.ofNat 128 r1)).wQ t2 (BitVec.ofNat 128 r2)).V } := by
  show ((memRead tr x.core (x.core.rXSP n + off) 16 false).bind fun v1 =>
    (memRead tr x.core (x.core.rXSP n + off + BitVec.ofNat 64 16) 16 false).bind fun v2 =>
      Res.ok ({ core := x.core.next, V := ((x.wQ t (BitVec.ofNat 128 v1)).wQ t2 (BitVec.ofNat 128 v2)).V } : XState)) = _
  rw [ha, ha2, memRead_id tr x.core a _ hal ht, memRead_id tr x.core a2 _ hal2 ht2, hr1, hr2]
  rfl

/-! ## Loads of known values -/

/-- `LDP Xt, Xt2, [Xn|SP, #off]` loading the 64-bit values `v1`, `v2`. -/
theorem exec_ldpV (tr : Translator) (s : State) (t t2 n : Nat) (off a a2 v1 v2 : BitVec 64)
    (ha : s.rXSP n + off = a) (ha2 : a + BitVec.ofNat 64 8 = a2) (hal : a.toNat % 8 = 0) (hal2 : a2.toNat % 8 = 0)
    (ht : ∃ d, tr .READ a = .ok a d) (ht2 : ∃ d, tr .READ a2 = .ok a2 d) (hr1 : readLE s.mem a 8 = v1.toNat)
    (hr2 : readLE s.mem a2 8 = v2.toNat) :
    exec false tr (.LDST_PAIR .LOAD 3 false t t2 n off false false) s = .ok ((s.wX t v1).wX t2 v2).next := by
  rw [exec_ldpX tr s t t2 n off a a2 v1.toNat v2.toNat ha ha2 hal hal2 ht ht2 hr1 hr2, BitVec.ofNat_toNat,
    BitVec.ofNat_toNat]

/-- `LDR Xt, [Xn|SP, #off]` (`n ≠ t`) loading the 64-bit value `v`. -/
theorem exec_ldrV (tr : Translator) (s : State) (t n : Nat) (off a v : BitVec 64)
    (hnt : (n == t && n != 31) = false) (ha : s.rXSP n + off = a) (hal : a.toNat % 8 = 0)
    (ht : ∃ d, tr .READ a = .ok a d) (hr : readLE s.mem a 8 = v.toNat) :
    exec false tr (.LDST .LOAD 3 false 64 t n (.imm off false false) false) s = .ok (s.wX t v).next := by
  rw [exec_ldrX tr s t n off a v.toNat hnt ha hal ht hr, BitVec.ofNat_toNat]

/-- `LDP Dt, Dt2, [Xn|SP, #off]` loading the 64-bit values `v1`, `v2`. -/
theorem execFp_ldpV (tr : Translator) (x : XState) (t t2 n : Nat) (off a a2 v1 v2 : BitVec 64)
    (ha : x.core.rXSP n + off = a) (ha2 : a + BitVec.ofNat 64 8 = a2) (hal : a.toNat % 8 = 0) (hal2 : a2.toNat % 8 = 0)
    (ht : ∃ d, tr .READ a = .ok a d) (ht2 : ∃ d, tr .READ a2 = .ok a2 d) (hr1 : readLE x.core.mem a 8 = v1.toNat)
    (hr2 : readLE x.core.mem a2 8 = v2.toNat) :
    execFpPair tr { load := true, q := false, t := t, t2 := t2, n := n, off := off } x =
      .ok { core := x.core.next, V := ((x.wD t v1).wD t2 v2).V } := by
  rw [execFp_ldp tr x t t2 n off a a2 v1.toNat v2.toNat ha ha2 hal hal2 ht ht2 hr1 hr2, BitVec.ofNat_toNat,
    BitVec.ofNat_toNat]

/-- `LDP Qt, Qt2, [Xn|SP, #off]` loading the 128-bit values `v1`, `v2`. -/
theorem execFp_ldpQV (tr : Translator) (x : XState) (t t2 n : Nat) (off a a2 : BitVec 64) (v1 v2 : BitVec 128)
    (ha : x.core.rXSP n + off = a) (ha2 : a + BitVec.ofNat 64 16 = a2) (hal : a.toNat % 16 = 0) (hal2 : a2.toNat % 16 = 0)
    (ht : ∃ d, tr .READ a = .ok a d) (ht2 : ∃ d, tr .READ a2 = .ok a2 d) (hr1 : readLE x.core.mem a 16 = v1.toNat)
    (hr2 : readLE x.core.mem a2 16 = v2.toNat) :
    execFpPair tr { load := true, q := true, t := t, t2 := t2, n := n, off := off } x =
      .ok { core := x.core.next, V := ((x.wQ t v1).wQ t2 v2).V } := by
  rw [execFp_ldpQ tr x t t2 n off a a2 v1.toNat v2.toNat ha ha2 hal hal2 ht ht2 hr1 hr2, BitVec.ofNat_toNat,
    BitVec.ofNat_toNat]

/-- `LDP Xt, Xt2, [SP], #off` (post-index) loading the 64-bit values `v1`, `v2`
from `a = SP`. -/
theorem exec_ldp_postV (tr : Translator) (s : State) (t t2 : Nat) (off a a2 v1 v2 : BitVec 64) (ht31 : t < 31)
    (ht231 : t2 < 31) (hEL : s.PSTATE.EL = .EL1) (hSP : s.PSTATE.SPSel = true) (hsp : s.SP_EL1 = a)
    (ha2 : a + BitVec.ofNat 64 8 = a2) (hal : a.toNat % 8 = 0) (hal2 : a2.toNat % 8 = 0)
    (ht : ∃ d, tr .READ a = .ok a d) (ht2 : ∃ d, tr .READ a2 = .ok a2 d)
    (hr1 : readLE s.mem a 8 = v1.toNat) (hr2 : readLE s.mem a2 8 = v2.toNat) :
    exec false tr (.LDST_PAIR .LOAD 3 false t t2 31 off true true) s =
      .ok { ((s.wX t v1).wX t2 v2) with SP_EL1 := s.SP_EL1 + off }.next := by
  rw [← hsp] at ha2 hal ht hr1
  rw [exec_ldp_post tr s t t2 off a2 v1.toNat v2.toNat ht31 ht231 hEL hSP ha2 hal hal2 ht ht2 hr1 hr2,
    BitVec.ofNat_toNat, BitVec.ofNat_toNat]

/-! ## The first step of a segment

A segment is entered in a state whose PC is known only by hypothesis; its
first step is computed on the same state with the PC replaced by its
value, so that every later PC is a literal. -/

theorem core_with_pc (s : State) (pc : BitVec 64) (h : s.PC = pc) : { s with PC := pc } = s := by
  rw [← h]

theorem xstep_exec_at (x : XState) (pc : BitVec 64) (hpc : x.core.PC = pc) (w : BitVec 32) (i : Instr) (s' : State)
    (hf : fetch (translate x.core) x.core = .ok w) (hIL : x.core.PSTATE.IL = false) (hfp : coreWord w = true)
    (hd : decode w = i) (he : exec false (translate x.core) i { x.core with PC := pc } = .ok s') :
    xstep x = .normal ⟨s', x.V⟩ := by
  rw [core_with_pc x.core pc hpc] at he
  exact xstep_exec x w i s' hf hIL hfp hd he

theorem xstep_fp_at (x : XState) (pc : BitVec 64) (hpc : x.core.PC = pc) (w : BitVec 32) (i : FpPair) (x' : XState)
    (hf : fetch (translate x.core) x.core = .ok w) (hIL : x.core.PSTATE.IL = false) (hd : decodeFpPair w = .some i)
    (he : execFpPair (translate x.core) i ⟨{ x.core with PC := pc }, x.V⟩ = .ok x') : xstep x = .normal x' := by
  rw [core_with_pc x.core pc hpc] at he
  exact xstep_fp x w i x' hf hIL hd he

/-! ## Exception entry -/

theorem option_some_inj {α : Type} {a b : α} (h : Option.some a = Option.some b) : a = b := by
  injection h

/-- An exception of `execWord` is the model's exception entry. -/
theorem execWord_exception (fail : Bool) (tr : Translator) (w : BitVec 32) (s s' : State) (e : Exception)
    (h : execWord fail tr w s = .exception e s') : s' = takeException s e := by
  unfold execWord at h
  by_cases hil : s.PSTATE.IL = true
  · rw [if_pos hil] at h
    injection h with h1 h2
    rw [← h1, ← h2]
  · rw [if_neg hil] at h
    cases he : exec fail tr (decode w) s with
    | ok s1 =>
      rw [he] at h
      injection h
    | exc e1 =>
      rw [he] at h
      injection h with h1 h2
      rw [← h1, ← h2]

theorem xstep_fetch_exc (x : XState) (e : Exception) (hf : fetch (translate x.core) x.core = .exc e) :
    xstep x = .exception e ⟨takeException x.core e, x.V⟩ := by
  unfold xstep
  rw [hf]

theorem xstep_core_word (x : XState) (w : BitVec 32) (hf : fetch (translate x.core) x.core = .ok w)
    (hcw : coreWord w = true) : xstep x = XStepResult.ofCore (execWord false (translate x.core) w x.core) x.V := by
  obtain ⟨hw, hs⟩ := coreWord_none hcw
  unfold xstep
  rw [hf]
  show (match decodeFpPair w with
    | .none => xstepSimd x w
    | .some i =>
      if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execFpPair (translate x.core) i x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩) = _
  rw [hw]
  show (match decodeSimd w with
    | .none => XStepResult.ofCore (execWord false (translate x.core) w x.core) x.V
    | .some j =>
      if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execSimd (translate x.core) j x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩) = _
  rw [hs]

/-- A word of the second extension. -/
theorem xstep_simd_word (x : XState) (w : BitVec 32) (j : SimdOp) (hf : fetch (translate x.core) x.core = .ok w)
    (hw : decodeFpPair w = .none) (hs : decodeSimd w = .some j) : xstep x =
      if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execSimd (translate x.core) j x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩ := by
  unfold xstep
  rw [hf]
  show (match decodeFpPair w with
    | .none => xstepSimd x w
    | .some i =>
      if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execFpPair (translate x.core) i x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩) = _
  rw [hw]
  show (match decodeSimd w with
    | .none => XStepResult.ofCore (execWord false (translate x.core) w x.core) x.V
    | .some j =>
      if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execSimd (translate x.core) j x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩) = _
  rw [hs]

theorem xstep_fp_word (x : XState) (w : BitVec 32) (i : FpPair) (hf : fetch (translate x.core) x.core = .ok w)
    (hw : decodeFpPair w = .some i) : xstep x =
      if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execFpPair (translate x.core) i x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩ := by
  unfold xstep
  rw [hf]
  show (match decodeFpPair w with
    | .none => xstepSimd x w
    | .some i =>
      if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execFpPair (translate x.core) i x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩) = _
  rw [hw]

/-- Every exception `xstep` takes is the model's exception entry from the
state before the step, with the vector registers unchanged. -/
theorem xstep_exception (x : XState) (e : Exception) (x' : XState) (h : xstep x = .exception e x') :
    x' = ⟨takeException x.core e, x.V⟩ := by
  cases hf : fetch (translate x.core) x.core with
  | exc e1 =>
    rw [xstep_fetch_exc x e1 hf] at h
    injection h with h1 h2
    rw [← h1, ← h2]
  | ok w =>
    cases hd : decodeFpPair w with
    | none =>
      cases hs : decodeSimd w with
      | none =>
        have hcw : coreWord w = true := by
          unfold coreWord
          rw [hd, hs]
        rw [xstep_core_word x w hf hcw] at h
        cases hw : execWord false (translate x.core) w x.core with
        | normal s1 =>
          rw [hw] at h
          injection h
        | exception e1 s1 =>
          rw [hw] at h
          injection h with h1 h2
          rw [← h1, ← h2, execWord_exception false _ w x.core s1 e1 hw]
      | some j =>
        rw [xstep_simd_word x w j hf hd hs] at h
        by_cases hil : x.core.PSTATE.IL = true
        · rw [if_pos hil] at h
          injection h with h1 h2
          rw [← h1, ← h2]
        · rw [if_neg hil] at h
          cases he : execSimd (translate x.core) j x with
          | ok x1 =>
            rw [he] at h
            injection h
          | exc e1 =>
            rw [he] at h
            injection h with h1 h2
            rw [← h1, ← h2]
    | some i =>
      rw [xstep_fp_word x w i hf hd] at h
      by_cases hil : x.core.PSTATE.IL = true
      · rw [if_pos hil] at h
        injection h with h1 h2
        rw [← h1, ← h2]
      · rw [if_neg hil] at h
        cases he : execFpPair (translate x.core) i x with
        | ok x1 =>
          rw [he] at h
          injection h
        | exc e1 =>
          rw [he] at h
          injection h with h1 h2
          rw [← h1, ← h2]

/-- The vector of a synchronous exception taken from EL0. -/
def vecLowerSync (vbar : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (fld vbar 11 53 * 2048 + 0x400)

/-- The vector of an IRQ taken from EL0. -/
def vecLowerIrq (vbar : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (fld vbar 11 53 * 2048 + (0x400 + 0x80))

/-- The return address an exception records: after an `SVC`, at the
instruction otherwise. -/
def Exception.elr (e : Exception) (pc : BitVec 64) : BitVec 64 :=
  match e with
  | .SVC _ => pc + 4
  | _ => pc

/-- **Exception entry from EL0** (`AArch64.TakeException` to EL1): the
handler starts at `VBAR_EL1 + 0x400` at EL1 on `SP_EL1` (`SPSel = 1`)
with `D`, `A`, `I`, `F` masked and `IL` clear; `ELR_EL1` is the return
address, `SPSR_EL1` the interrupted `PSTATE`, `ESR_EL1` the syndrome,
`FAR_EL1` the faulting address of an abort; the general registers, both
stack pointers, `NZCV`, the other system registers, memory and the TLB are
unchanged. -/
theorem takeException_el0 (s : State) (e : Exception) (hel : s.PSTATE.EL = .EL0) :
    (takeException s e).PC = vecLowerSync s.sys.VBAR_EL1 ∧
    (takeException s e).PSTATE = { s.PSTATE with EL := .EL1, SPSel := true, D := true, A := true, I := true,
      F := true, IL := false } ∧
    (takeException s e).sys.ELR_EL1 = e.elr s.PC ∧
    (takeException s e).sys.SPSR_EL1 = spsrOf s.PSTATE ∧
    (takeException s e).sys.ESR_EL1 = e.esr true ∧
    (takeException s e).R = s.R ∧ (takeException s e).SP_EL0 = s.SP_EL0 ∧ (takeException s e).SP_EL1 = s.SP_EL1 ∧
    (takeException s e).mem = s.mem ∧ (takeException s e).tlb = s.tlb ∧
    (takeException s e).sys.FPCR = s.sys.FPCR ∧ (takeException s e).sys.FPSR = s.sys.FPSR ∧
    (takeException s e).sys.VBAR_EL1 = s.sys.VBAR_EL1 ∧ (takeException s e).sys.TTBR0_EL1 = s.sys.TTBR0_EL1 ∧
    (takeException s e).sys.TCR_EL1 = s.sys.TCR_EL1 ∧ (takeException s e).sys.SCTLR_EL1 = s.sys.SCTLR_EL1 ∧
    (takeException s e).sys.MAIR_EL1 = s.sys.MAIR_EL1 ∧ (takeException s e).sys.TPIDR_EL1 = s.sys.TPIDR_EL1 := by
  have h0 : (s.PSTATE.EL == .EL0) = true := by rw [hel]; rfl
  have hpc : (takeException s e).PC = vecLowerSync s.sys.VBAR_EL1 := by
    show BitVec.ofNat 64 (fld s.sys.VBAR_EL1 11 53 * 2048 +
      (if (s.PSTATE.EL == .EL0) = true then 0x400 else if s.PSTATE.SPSel = true then 0x200 else 0)) = _
    rw [if_pos h0]
    rfl
  have hesr : (takeException s e).sys.ESR_EL1 = e.esr true := by
    show e.esr (s.PSTATE.EL == .EL0) = _
    rw [h0]
  have helr : (takeException s e).sys.ELR_EL1 = e.elr s.PC := by
    cases e <;> rfl
  exact ⟨hpc, rfl, helr, rfl, hesr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **IRQ entry from EL0**: the handler starts at `VBAR_EL1 + 0x480`,
otherwise as `takeException_el0` with `ELR_EL1` the interrupted PC (the
instruction not yet executed) and `ESR_EL1` unchanged. -/
theorem takeInterrupt_el0 (s s' : State) (hel : s.PSTATE.EL = .EL0) (h : takeInterrupt s false = .some s') :
    s'.PC = vecLowerIrq s.sys.VBAR_EL1 ∧
    s'.PSTATE = { s.PSTATE with EL := .EL1, SPSel := true, D := true, A := true, I := true, F := true, IL := false } ∧
    s'.sys.ELR_EL1 = s.PC ∧ s'.sys.SPSR_EL1 = spsrOf s.PSTATE ∧ s'.sys.ESR_EL1 = s.sys.ESR_EL1 ∧
    s'.R = s.R ∧ s'.SP_EL0 = s.SP_EL0 ∧ s'.SP_EL1 = s.SP_EL1 ∧ s'.mem = s.mem ∧ s'.tlb = s.tlb ∧
    s'.sys.FPCR = s.sys.FPCR ∧ s'.sys.FPSR = s.sys.FPSR ∧ s'.sys.VBAR_EL1 = s.sys.VBAR_EL1 ∧
    s'.sys.TTBR0_EL1 = s.sys.TTBR0_EL1 ∧ s'.sys.TCR_EL1 = s.sys.TCR_EL1 ∧ s'.sys.SCTLR_EL1 = s.sys.SCTLR_EL1 ∧
    s'.sys.MAIR_EL1 = s.sys.MAIR_EL1 ∧ s'.sys.TPIDR_EL1 = s.sys.TPIDR_EL1 := by
  unfold takeInterrupt at h
  by_cases hm : (if false = true then s.PSTATE.F else s.PSTATE.I) = true
  · rw [if_pos hm] at h
    cases h
  · rw [if_neg hm] at h
    have e := option_some_inj h
    subst e
    have h0 : (s.PSTATE.EL == .EL0) = true := by rw [hel]; rfl
    have hpc : BitVec.ofNat 64 (fld s.sys.VBAR_EL1 11 53 * 2048 +
        ((if (s.PSTATE.EL == .EL0) = true then 0x400 else if s.PSTATE.SPSel = true then 0x200 else 0) +
          (if false = true then 0x100 else 0x80))) = vecLowerIrq s.sys.VBAR_EL1 := by
      rw [if_pos h0]
      rfl
    exact ⟨hpc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Exception return to EL0 -/

/-- An EL0t `PSTATE` with `D`, `A`, `I`, `F` and `IL` clear and the flags
of `p`. -/
def userPState (p : PState) : PState :=
  { N := p.N, Z := p.Z, C := p.C, V := p.V, D := false, A := false, I := false, F := false, EL := .EL0,
    SPSel := false, IL := false }

/-- The `SPSR_EL1` value of such a `PSTATE`: its flags, mode EL0t, nothing
masked, `IL` clear. -/
theorem spsr_userPState (p : PState) :
    bit (spsrOf (userPState p)) 31 = p.N ∧ bit (spsrOf (userPState p)) 30 = p.Z ∧
    bit (spsrOf (userPState p)) 29 = p.C ∧ bit (spsrOf (userPState p)) 28 = p.V ∧
    bit (spsrOf (userPState p)) 9 = false ∧ bit (spsrOf (userPState p)) 8 = false ∧
    bit (spsrOf (userPState p)) 7 = false ∧ bit (spsrOf (userPState p)) 6 = false ∧
    fld (spsrOf (userPState p)) 0 5 = 0 ∧ bit (spsrOf (userPState p)) 20 = false := by
  show bit (spsrOf (userPState ⟨p.N, p.Z, p.C, p.V, false, false, false, false, .EL0, false, false⟩)) 31 = p.N ∧
    bit (spsrOf (userPState ⟨p.N, p.Z, p.C, p.V, false, false, false, false, .EL0, false, false⟩)) 30 = p.Z ∧
    bit (spsrOf (userPState ⟨p.N, p.Z, p.C, p.V, false, false, false, false, .EL0, false, false⟩)) 29 = p.C ∧
    bit (spsrOf (userPState ⟨p.N, p.Z, p.C, p.V, false, false, false, false, .EL0, false, false⟩)) 28 = p.V ∧
    bit (spsrOf (userPState ⟨p.N, p.Z, p.C, p.V, false, false, false, false, .EL0, false, false⟩)) 9 = false ∧
    bit (spsrOf (userPState ⟨p.N, p.Z, p.C, p.V, false, false, false, false, .EL0, false, false⟩)) 8 = false ∧
    bit (spsrOf (userPState ⟨p.N, p.Z, p.C, p.V, false, false, false, false, .EL0, false, false⟩)) 7 = false ∧
    bit (spsrOf (userPState ⟨p.N, p.Z, p.C, p.V, false, false, false, false, .EL0, false, false⟩)) 6 = false ∧
    fld (spsrOf (userPState ⟨p.N, p.Z, p.C, p.V, false, false, false, false, .EL0, false, false⟩)) 0 5 = 0 ∧
    bit (spsrOf (userPState ⟨p.N, p.Z, p.C, p.V, false, false, false, false, .EL0, false, false⟩)) 20 = false
  cases p.N <;> cases p.Z <;> cases p.C <;> cases p.V <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `ERET` to EL0t (`SPSR_EL1.M = 0`, `IL` clear). -/
theorem eret_el0t (s : State) (hm : fld s.sys.SPSR_EL1 0 5 = 0) (hil : bit s.sys.SPSR_EL1 20 = false) :
    (eret s).PSTATE = { N := bit s.sys.SPSR_EL1 31, Z := bit s.sys.SPSR_EL1 30, C := bit s.sys.SPSR_EL1 29,
      V := bit s.sys.SPSR_EL1 28, D := bit s.sys.SPSR_EL1 9, A := bit s.sys.SPSR_EL1 8,
      I := bit s.sys.SPSR_EL1 7, F := bit s.sys.SPSR_EL1 6, EL := .EL0, SPSel := false, IL := false } := by
  have e1 : (fld s.sys.SPSR_EL1 0 5 == 0 || fld s.sys.SPSR_EL1 0 5 == 4 || fld s.sys.SPSR_EL1 0 5 == 5) = true := by
    rw [hm]
    rfl
  have e2 : (fld s.sys.SPSR_EL1 0 5 == 0) = true := by
    rw [hm]
  have e3 : (fld s.sys.SPSR_EL1 0 5 % 2 == 1) = false := by
    rw [hm]
  show ({ N := bit s.sys.SPSR_EL1 31, Z := bit s.sys.SPSR_EL1 30, C := bit s.sys.SPSR_EL1 29,
          V := bit s.sys.SPSR_EL1 28, D := bit s.sys.SPSR_EL1 9, A := bit s.sys.SPSR_EL1 8,
          I := bit s.sys.SPSR_EL1 7, F := bit s.sys.SPSR_EL1 6,
          EL := if (fld s.sys.SPSR_EL1 0 5 == 0 || fld s.sys.SPSR_EL1 0 5 == 4 || fld s.sys.SPSR_EL1 0 5 == 5) = true
            then (if (fld s.sys.SPSR_EL1 0 5 == 0) = true then .EL0 else .EL1) else s.PSTATE.EL,
          SPSel := if (fld s.sys.SPSR_EL1 0 5 == 0 || fld s.sys.SPSR_EL1 0 5 == 4 || fld s.sys.SPSR_EL1 0 5 == 5) = true
            then fld s.sys.SPSR_EL1 0 5 % 2 == 1 else s.PSTATE.SPSel,
          IL := bit s.sys.SPSR_EL1 20 || !(fld s.sys.SPSR_EL1 0 5 == 0 || fld s.sys.SPSR_EL1 0 5 == 4 ||
            fld s.sys.SPSR_EL1 0 5 == 5) } : PState) = _
  rw [if_pos e1, if_pos e2, e3, e1, hil]
  rfl

/-- `ERET` with `SPSR_EL1` saved from such a `PSTATE` returns to it. -/
theorem eret_userPState (s : State) (p : PState) (h : s.sys.SPSR_EL1 = spsrOf (userPState p)) :
    (eret s).PSTATE = userPState p := by
  obtain ⟨b31, b30, b29, b28, b9, b8, b7, b6, hm, hil⟩ := spsr_userPState p
  rw [eret_el0t s (by rw [h]; exact hm) (by rw [h]; exact hil), h, b31, b30, b29, b28, b9, b8, b7, b6]
  rfl

end Arm64
/-!
# A conservative extension: SIMD&FP register pairs

The model has no SIMD&FP registers, so every SIMD&FP instruction decodes
to `UNDEFINED`. pt-os's context switch (`__pt_switch`) saves and restores
the AAPCS64 callee-saved `d8`–`d15` with `STP`/`LDP Dt1, Dt2, [Xn|SP,
#imm]` (64-bit, signed offset), and its exception vectors save and
restore the whole SIMD&FP register file of user code with `STP`/`LDP Qt1,
Qt2, [Xn|SP, #imm]` (128-bit, signed offset). This file adds exactly
those four instructions on top of the model, without touching it:

* `XState`: the model's `State` plus the vector registers
  `V : Fin 32 → BitVec 128`;
* `decodeFpPair`: the encodings `STP/LDP Dt1, Dt2, [Xn|SP, #imm]`
  (`opc = 01`, `V = 1`, signed offset) and `STP/LDP Qt1, Qt2, [Xn|SP,
  #imm]` (`opc = 10`), `none` for every other word;
* `xstep`: fetch as `step` does; an `FpPair` word executes by the
  Arm ARM's `LDP/STP (SIMD&FP)` pseudocode with the model's own `memRead`/
  `memWrite` (same alignment, translation and fault behaviour as the
  integer pairs, with 8- or 16-byte accesses; a `D` load zero-extends
  into the 128-bit register, a `D` store stores the low 64 bits, `Q`
  accesses move all 128 bits); every other word executes by the model's
  `execWord`, so `xstep` *is* `step` on them (`xstep_of_core`).

Not modelled for these instructions, as for the rest of the model:
`CPACR_EL1.FPEN` traps (pt-os enables FP at EL1 before any switch and
never disables it). `fpPair_words_undefined` and `qPair_words_undefined`
check that the words pt-os uses are `UNDEFINED` in the core model, and
`decodeFpPair_undefined` that every word the extension decodes is, so the
extension only gives meaning to words the model rejects.
-/

import Arm64.Program

namespace Arm64

/-- The model state with the SIMD&FP registers. -/
structure XState where
  core : State
  V : Fin 32 → BitVec 128

/-- `STP`/`LDP Dt, Dt2, [Xn|SP, #off]` (`q = false`) or `STP`/`LDP Qt,
Qt2, [Xn|SP, #off]` (`q = true`). -/
structure FpPair where
  load : Bool
  q : Bool
  t : Nat
  t2 : Nat
  n : Nat
  off : BitVec 64

/-- Bits 31:23 `01 101 1 010` (`opc = 01`: 64-bit, `V = 1`, signed
offset) or `10 101 1 010` (`opc = 10`: 128-bit); bit 22 is `L`. The
offset is `imm7` scaled by 8 or 16. -/
def decodeFpPair (w : BitVec 32) : Option FpPair :=
  if fld w 23 9 == 0xda then
    .some { load := bit w 22, q := false, t := fld w 0 5, t2 := fld w 10 5, n := fld w 5 5,
            off := BitVec.ofNat 64 ((sext64 7 (fld w 15 7)).toNat * 8) }
  else if fld w 23 9 == 0x15a then
    .some { load := bit w 22, q := true, t := fld w 0 5, t2 := fld w 10 5, n := fld w 5 5,
            off := BitVec.ofNat 64 ((sext64 7 (fld w 15 7)).toNat * 16) }
  else .none

namespace XState

/-- `D[t]`: the low 64 bits of `V[t]`. -/
def rD (x : XState) (t : Nat) : BitVec 64 := if h : t < 32 then BitVec.setWidth 64 (x.V ⟨t, h⟩) else 0

/-- `D[t] = v`: the 128-bit register gets `v` zero-extended. -/
def wD (x : XState) (t : Nat) (v : BitVec 64) : XState :=
  if h : t < 32 then { x with V := fun j => if j = ⟨t, h⟩ then BitVec.setWidth 128 v else x.V j } else x

/-- `Q[t]`: the whole 128-bit register. -/
def rQ (x : XState) (t : Nat) : BitVec 128 := if h : t < 32 then x.V ⟨t, h⟩ else 0

/-- `Q[t] = v`. -/
def wQ (x : XState) (t : Nat) (v : BitVec 128) : XState :=
  if h : t < 32 then { x with V := fun j => if j = ⟨t, h⟩ then v else x.V j } else x

end XState

/-- Execute a `D` pair at `x.core.PC`. -/
def execDPair (tr : Translator) (i : FpPair) (x : XState) : Res XState :=
  let s := x.core
  let addr := s.rXSP i.n + i.off
  if i.load then
    (memRead tr s addr 8 false).bind fun v1 =>
    (memRead tr s (addr + BitVec.ofNat 64 8) 8 false).bind fun v2 =>
      .ok { core := s.next, V := ((x.wD i.t (BitVec.ofNat 64 v1)).wD i.t2 (BitVec.ofNat 64 v2)).V }
  else
    (memWrite tr s addr 8 (x.rD i.t).toNat false).bind fun s1 =>
    (memWrite tr s1 (addr + BitVec.ofNat 64 8) 8 (x.rD i.t2).toNat false).bind fun s2 =>
      .ok { core := s2.next, V := x.V }

/-- Execute a `Q` pair at `x.core.PC`: two 16-byte accesses. -/
def execQPair (tr : Translator) (i : FpPair) (x : XState) : Res XState :=
  let s := x.core
  let addr := s.rXSP i.n + i.off
  if i.load then
    (memRead tr s addr 16 false).bind fun v1 =>
    (memRead tr s (addr + BitVec.ofNat 64 16) 16 false).bind fun v2 =>
      .ok { core := s.next, V := ((x.wQ i.t (BitVec.ofNat 128 v1)).wQ i.t2 (BitVec.ofNat 128 v2)).V }
  else
    (memWrite tr s addr 16 (x.rQ i.t).toNat false).bind fun s1 =>
    (memWrite tr s1 (addr + BitVec.ofNat 64 16) 16 (x.rQ i.t2).toNat false).bind fun s2 =>
      .ok { core := s2.next, V := x.V }

/-- Execute an `FpPair` at `x.core.PC`. -/
def execFpPair (tr : Translator) (i : FpPair) (x : XState) : Res XState :=
  match i.q with
  | false => execDPair tr i x
  | true => execQPair tr i x

/-! ## The second extension: SIMD&FP loads, stores and moves

`irq_dispatch`'s vectorized copy (pt-os's `wake_expired`) uses three more
SIMD&FP forms, which the core model decodes as `UNDEFINED` too:

* `LDR`/`STR Qt, [Xn|SP, #imm]` (128-bit, unsigned offset `imm12 · 16`);
* `DUP Dd, Vn.D[i]` (`MOV Dd, Vn.D[i]`: the 64-bit element `i` of `Vn`,
  zero-extended into `Vd`);
* `STP`/`LDP Dt1, Dt2, [Xn|SP], #imm` (post-index) and `[Xn|SP, #imm]!`
  (pre-index), with the base written back.

They execute by the Arm ARM's pseudocode with the model's `memRead` and
`memWrite`, as the pairs do (same alignment, translation and fault
behaviour; `CPACR_EL1.FPEN` traps are not modelled, as for the pairs).
`decodeSimd_undefined` checks that every word this extension decodes is
`UNDEFINED` in the core model, and `xstep` tries it only on words
`decodeFpPair` rejects, so `xstep_conservative` covers both extensions. -/

/-- An instruction of the second extension. -/
inductive SimdOp where
  /-- `LDR`/`STR Qt, [Xn|SP, #off]`. -/
  | ldstQ (load : Bool) (t n : Nat) (off : BitVec 64)
  /-- `DUP Dd, Vn.D[idx]`. -/
  | dupD (d n idx : Nat)
  /-- `LDP`/`STP Dt, Dt2, [Xn|SP], #off` (`post`) or `[Xn|SP, #off]!`. -/
  | dpairWb (load : Bool) (t t2 n : Nat) (off : BitVec 64) (post : Bool)

/-- Bits 31:22 `00 111 1 01 1x` (`LDR`/`STR`, `V = 1`, `size = 00`,
`opc = 1x`: 128-bit, unsigned offset); bits 31:21 `0 1 0 11110000`, bits
15:10 `000001` and `imm5 = x1000` (`DUP`, scalar, 64-bit element); bits
31:23 `01 101 1 001` or `01 101 1 011` (`LDP`/`STP`, 64-bit, post- or
pre-index). -/
def decodeSimd (w : BitVec 32) : Option SimdOp :=
  if fld w 22 10 == 0xf6 || fld w 22 10 == 0xf7 then
    .some (.ldstQ (bit w 22) (fld w 0 5) (fld w 5 5) (BitVec.ofNat 64 (fld w 10 12 * 16)))
  else if fld w 21 11 == 0x2f0 && fld w 10 6 == 1 && fld w 16 4 == 8 then
    .some (.dupD (fld w 0 5) (fld w 5 5) (fld w 20 1))
  else if fld w 23 9 == 0xd9 || fld w 23 9 == 0xdb then
    .some (.dpairWb (bit w 22) (fld w 0 5) (fld w 10 5) (fld w 5 5)
      (BitVec.ofNat 64 ((sext64 7 (fld w 15 7)).toNat * 8)) (fld w 23 9 == 0xd9))
  else .none

/-- Execute an instruction of the second extension at `x.core.PC`. -/
def execSimd (tr : Translator) (j : SimdOp) (x : XState) : Res XState :=
  let s := x.core
  match j with
  | .ldstQ load t n off =>
    let addr := s.rXSP n + off
    if load then
      (memRead tr s addr 16 false).bind fun v => .ok { core := s.next, V := (x.wQ t (BitVec.ofNat 128 v)).V }
    else
      (memWrite tr s addr 16 (x.rQ t).toNat false).bind fun s1 => .ok { core := s1.next, V := x.V }
  | .dupD d n idx =>
    .ok { core := s.next, V := (x.wD d (BitVec.ofNat 64 ((x.rQ n).toNat / 2 ^ (64 * idx)))).V }
  | .dpairWb load t t2 n off post =>
    let base := s.rXSP n
    let addr := if post then base else base + off
    if load then
      (memRead tr s addr 8 false).bind fun v1 =>
      (memRead tr s (addr + BitVec.ofNat 64 8) 8 false).bind fun v2 =>
        .ok { core := (s.wXSP n (base + off)).next, V := ((x.wD t (BitVec.ofNat 64 v1)).wD t2 (BitVec.ofNat 64 v2)).V }
    else
      (memWrite tr s addr 8 (x.rD t).toNat false).bind fun s1 =>
      (memWrite tr s1 (addr + BitVec.ofNat 64 8) 8 (x.rD t2).toNat false).bind fun s2 =>
        .ok { core := (s2.wXSP n (base + off)).next, V := x.V }

/-- A word of the core model: neither extension decodes it. -/
def coreWord (w : BitVec 32) : Bool :=
  match decodeFpPair w with
  | .some _ => false
  | .none =>
    match decodeSimd w with
    | .some _ => false
    | .none => true

theorem coreWord_none {w : BitVec 32} (h : coreWord w = true) : decodeFpPair w = .none ∧ decodeSimd w = .none := by
  unfold coreWord at h
  cases h1 : decodeFpPair w with
  | some i => rw [h1] at h; cases h
  | none =>
    rw [h1] at h
    cases h2 : decodeSimd w with
    | some j => rw [h2] at h; cases h
    | none => exact ⟨rfl, rfl⟩

inductive XStepResult where
  | normal (x : XState)
  | exception (e : Exception) (x : XState)

/-- A `StepResult` of the core with the vector registers unchanged. -/
def XStepResult.ofCore (r : StepResult) (V : Fin 32 → BitVec 128) : XStepResult :=
  match r with
  | .normal s => .normal ⟨s, V⟩
  | .exception e s => .exception e ⟨s, V⟩

/-- The core model's step of a word neither extension decodes, or an
instruction of the second extension. -/
def xstepSimd (x : XState) (w : BitVec 32) : XStepResult :=
  match decodeSimd w with
  | .none => XStepResult.ofCore (execWord false (translate x.core) w x.core) x.V
  | .some j =>
    if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
    else match execSimd (translate x.core) j x with
      | .ok x' => .normal x'
      | .exc e => .exception e ⟨takeException x.core e, x.V⟩

/-- One step: `step`, plus the SIMD&FP pairs and the second extension. -/
def xstep (x : XState) : XStepResult :=
  match fetch (translate x.core) x.core with
  | .exc e => .exception e ⟨takeException x.core e, x.V⟩
  | .ok w =>
    match decodeFpPair w with
    | .none => xstepSimd x w
    | .some i =>
      if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execFpPair (translate x.core) i x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩

/-- `n` steps of `xstep`; an exception ends the run. -/
def xrun : Nat → XState → XStepResult
  | 0, x => .normal x
  | n + 1, x =>
    match xstep x with
    | .normal x' => xrun n x'
    | .exception e x' => .exception e x'

/-- On a word neither extension decodes, `xstep` is the model's `step`. -/
theorem xstep_of_core (x : XState) (w : BitVec 32) (hf : fetch (translate x.core) x.core = .ok w)
    (hw : coreWord w = true) : xstep x = XStepResult.ofCore (step x.core) x.V := by
  obtain ⟨h1, h2⟩ := coreWord_none hw
  unfold xstep step stepWith
  rw [hf]
  show (match decodeFpPair w with
    | .none => xstepSimd x w
    | .some i =>
      if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execFpPair (translate x.core) i x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩) = _
  rw [h1]
  show (match decodeSimd w with
    | .none => XStepResult.ofCore (execWord false (translate x.core) w x.core) x.V
    | .some j =>
      if x.core.PSTATE.IL then .exception .ILLEGAL_STATE ⟨takeException x.core .ILLEGAL_STATE, x.V⟩
      else match execSimd (translate x.core) j x with
        | .ok x' => .normal x'
        | .exc e => .exception e ⟨takeException x.core e, x.V⟩) = _
  rw [h2]

/-- A fetch fault is the model's. -/
theorem xstep_of_fetch_exc (x : XState) (e : Exception) (hf : fetch (translate x.core) x.core = .exc e) :
    xstep x = XStepResult.ofCore (step x.core) x.V := by
  unfold xstep step stepWith
  rw [hf]
  rfl

theorem xrun_zero (x : XState) : xrun 0 x = .normal x := rfl

theorem xrun_succ_of_step {x x' : XState} (n : Nat) (h : xstep x = .normal x') : xrun (n + 1) x = xrun n x' := by
  show (match xstep x with
    | .normal x' => xrun n x'
    | .exception e x' => .exception e x') = xrun n x'
  rw [h]

theorem xrun_add (m n : Nat) (x : XState) :
    xrun (m + n) x = match xrun m x with
      | .normal x' => xrun n x'
      | .exception e x' => .exception e x' := by
  induction m generalizing x with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    rw [Nat.succ_add]
    show (match xstep x with
      | .normal x' => xrun (m + n) x'
      | .exception e x' => .exception e x') = (match (match xstep x with
        | .normal x' => xrun m x'
        | .exception e x' => .exception e x') with
        | .normal x' => xrun n x'
        | .exception e x' => .exception e x')
    cases xstep x with
    | normal x1 => exact ih x1
    | exception e x1 => rfl

/-! ## Hoare triples over `xrun` -/

def XTriple (P : XState → Prop) (n : Nat) (Q : XState → Prop) : Prop :=
  ∀ x, P x → ∃ x', xrun n x = .normal x' ∧ Q x'

theorem XTriple.seq {P Q R : XState → Prop} {m n : Nat} (h1 : XTriple P m Q) (h2 : XTriple Q n R) :
    XTriple P (m + n) R := by
  intro x hx
  obtain ⟨x1, r1, q1⟩ := h1 x hx
  obtain ⟨x2, r2, q2⟩ := h2 x1 q1
  refine ⟨x2, ?_, q2⟩
  rw [xrun_add, r1]
  exact r2

/-! ## The words pt-os uses -/

/-- The eight SIMD&FP words of `__pt_switch` are `UNDEFINED` in the core
model and `FpPair`s here. -/
theorem fpPair_words_undefined :
    decode 0x6d0627e8 = .UNDEFINED ∧ decode 0x6d072fea = .UNDEFINED ∧ decode 0x6d0837ec = .UNDEFINED ∧
    decode 0x6d093fee = .UNDEFINED ∧ decode 0x6d4627e8 = .UNDEFINED ∧ decode 0x6d472fea = .UNDEFINED ∧
    decode 0x6d4837ec = .UNDEFINED ∧ decode 0x6d493fee = .UNDEFINED :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : decodeFpPair 0x6d0627e8 = .some { load := false, q := false, t := 8, t2 := 9, n := 31, off := 0x60 } := rfl
example : decodeFpPair 0x6d4627e8 = .some { load := true, q := false, t := 8, t2 := 9, n := 31, off := 0x60 } := rfl
example : decodeFpPair 0xa90053f3 = .none := rfl
example : decodeFpPair 0xad090400 = .some { load := false, q := true, t := 0, t2 := 1, n := 0, off := 0x120 } := rfl
example : decodeFpPair 0xad587c1e = .some { load := true, q := true, t := 30, t2 := 31, n := 0, off := 0x300 } := rfl
-- `STP Q0, Q1, [SP, #-32]!` (pre-index) is not one of the forms: it stays UNDEFINED.
example : decodeFpPair 0xadbf07e0 = .none := rfl

/-- The 32 `Q`-pair words of pt-os's EL0 trap code (`__pt_el0_sync`,
`__pt_el0_irq`: `stp q0, q1, [x0, #0x120]` … `stp q30, q31, [x0, #0x300]`;
`__pt_eret_to_user`: the same `ldp`s) are `UNDEFINED` in the core model. -/
theorem qPair_words_undefined :
    ∀ k, k < 16 → decode (BitVec.ofNat 32 (0xad090400 + k * 0x10802)) = .UNDEFINED ∧
      decode (BitVec.ofNat 32 (0xad490400 + k * 0x10802)) = .UNDEFINED := by
  intro k hk
  have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
      k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases e with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> exact ⟨rfl, rfl⟩

/-! ## Conservativity -/

theorem fp_bits (t : Nat) (h : t % 512 = 218 ∨ t % 512 = 346) : t / 4 % 16 = 6 ∧ t / 8 % 2 = 1 := by omega

/-- Every word the extension gives a meaning to is `UNDEFINED` in the core
model (bits 31:23 = `0b011011010` or `0b101011010`: a load/store with
`V = 1`). -/
theorem decodeFpPair_undefined (w : BitVec 32) (i : FpPair) (h : decodeFpPair w = .some i) :
    decode w = .UNDEFINED := by
  have hf : fld w 23 9 = 0xda ∨ fld w 23 9 = 0x15a := by
    unfold decodeFpPair at h
    by_cases e : (fld w 23 9 == 0xda) = true
    · exact Or.inl (Nat.eq_of_beq_eq_true _ _ e)
    · rw [if_neg e] at h
      by_cases e2 : (fld w 23 9 == 0x15a) = true
      · exact Or.inr (Nat.eq_of_beq_eq_true _ _ e2)
      · rw [if_neg e2] at h
        exact absurd h (by intro c; injection c)
  have ht : (w.toNat / 2 ^ 23) % 512 = 218 ∨ (w.toNat / 2 ^ 23) % 512 = 346 := hf
  obtain ⟨h1, h2⟩ := fp_bits _ ht
  have e25 : w.toNat / 2 ^ 25 = w.toNat / 2 ^ 23 / 4 := by
    rw [Nat.div_div_eq_div_mul]
  have e26 : w.toNat / 2 ^ 26 = w.toNat / 2 ^ 23 / 8 := by
    rw [Nat.div_div_eq_div_mul]
  have op0 : fld w 25 4 = 6 := by
    show w.toNat / 2 ^ 25 % 2 ^ 4 = 6
    rw [e25]
    exact h1
  have b26 : bit w 26 = true := by
    show decide (w.toNat / 2 ^ 26 % 2 = 1) = true
    rw [e26, h2]
    rfl
  unfold decode
  rw [op0]
  show decodeLdSt w = _
  unfold decodeLdSt
  rw [b26]
  rfl

/-- A load/store word with `V = 1` (`op0 = x110`, bit 26 set) is
`UNDEFINED` in the core model. -/
theorem decode_undef_ldst (w : BitVec 32) (h1 : w.toNat / 2 ^ 25 % 16 = 6 ∨ w.toNat / 2 ^ 25 % 16 = 14)
    (h2 : w.toNat / 2 ^ 26 % 2 = 1) : decode w = .UNDEFINED := by
  have b26 : bit w 26 = true := by
    show decide (w.toNat / 2 ^ 26 % 2 = 1) = true
    rw [h2]
    rfl
  unfold decode
  rcases h1 with h1 | h1
  · have op0 : fld w 25 4 = 6 := h1
    rw [op0]
    show decodeLdSt w = _
    unfold decodeLdSt
    rw [b26]
    rfl
  · have op0 : fld w 25 4 = 14 := h1
    rw [op0]
    show decodeLdSt w = _
    unfold decodeLdSt
    rw [b26]
    rfl

/-- A SIMD data-processing word (`op0 = 1111`) is `UNDEFINED` in the core
model. -/
theorem decode_undef_simd (w : BitVec 32) (h : w.toNat / 2 ^ 25 % 16 = 15) : decode w = .UNDEFINED := by
  have op0 : fld w 25 4 = 15 := h
  unfold decode
  rw [op0]
  rfl

theorem simd_bits (a : Nat) :
    (a % 1024 = 246 ∨ a % 1024 = 247 → a / 8 % 16 = 14 ∧ a / 16 % 2 = 1) ∧
    (a % 2048 = 752 → a / 16 % 16 = 15) ∧
    (a % 512 = 217 ∨ a % 512 = 219 → a / 4 % 16 = 6 ∧ a / 8 % 2 = 1) := by
  refine ⟨fun h => ⟨by omega, by omega⟩, fun h => by omega, fun h => ⟨by omega, by omega⟩⟩

theorem simd_or {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

theorem simd_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · cases h
  · exact ⟨rfl, h⟩

/-- Every word the second extension decodes is `UNDEFINED` in the core
model. -/
theorem decodeSimd_undefined (w : BitVec 32) (j : SimdOp) (h : decodeSimd w = .some j) : decode w = .UNDEFINED := by
  have e22 : w.toNat / 2 ^ 25 = w.toNat / 2 ^ 22 / 8 := by rw [Nat.div_div_eq_div_mul]
  have e22b : w.toNat / 2 ^ 26 = w.toNat / 2 ^ 22 / 16 := by rw [Nat.div_div_eq_div_mul]
  have e21 : w.toNat / 2 ^ 25 = w.toNat / 2 ^ 21 / 16 := by rw [Nat.div_div_eq_div_mul]
  have e23 : w.toNat / 2 ^ 25 = w.toNat / 2 ^ 23 / 4 := by rw [Nat.div_div_eq_div_mul]
  have e23b : w.toNat / 2 ^ 26 = w.toNat / 2 ^ 23 / 8 := by rw [Nat.div_div_eq_div_mul]
  unfold decodeSimd at h
  by_cases c1 : (fld w 22 10 == 0xf6 || fld w 22 10 == 0xf7) = true
  · have hf : w.toNat / 2 ^ 22 % 1024 = 246 ∨ w.toNat / 2 ^ 22 % 1024 = 247 := by
      rcases simd_or c1 with c | c
      · exact Or.inl (Nat.eq_of_beq_eq_true _ _ c)
      · exact Or.inr (Nat.eq_of_beq_eq_true _ _ c)
    obtain ⟨g1, g2⟩ := (simd_bits (w.toNat / 2 ^ 22)).1 hf
    exact decode_undef_ldst w (Or.inr (by rw [e22]; exact g1)) (by rw [e22b]; exact g2)
  · rw [if_neg c1] at h
    by_cases c2 : (fld w 21 11 == 0x2f0 && fld w 10 6 == 1 && fld w 16 4 == 8) = true
    · have hf : w.toNat / 2 ^ 21 % 2048 = 752 := by
        have c2' := (simd_and (simd_and c2).1).1
        exact Nat.eq_of_beq_eq_true _ _ c2'
      exact decode_undef_simd w (by rw [e21]; exact (simd_bits (w.toNat / 2 ^ 21)).2.1 hf)
    · rw [if_neg c2] at h
      by_cases c3 : (fld w 23 9 == 0xd9 || fld w 23 9 == 0xdb) = true
      · have hf : w.toNat / 2 ^ 23 % 512 = 217 ∨ w.toNat / 2 ^ 23 % 512 = 219 := by
          rcases simd_or c3 with c | c
          · exact Or.inl (Nat.eq_of_beq_eq_true _ _ c)
          · exact Or.inr (Nat.eq_of_beq_eq_true _ _ c)
        obtain ⟨g1, g2⟩ := (simd_bits (w.toNat / 2 ^ 23)).2.2 hf
        exact decode_undef_ldst w (Or.inl (by rw [e23]; exact g1)) (by rw [e23b]; exact g2)
      · rw [if_neg c3] at h
        cases h

/-- **The extensions are conservative**: on every state whose fetched
word is not `UNDEFINED` in the core model (or whose fetch faults), `xstep`
is the core model's `step`, with the SIMD&FP registers unchanged. -/
theorem xstep_conservative (x : XState) (w : BitVec 32) (hf : fetch (translate x.core) x.core = .ok w)
    (hd : decode w ≠ .UNDEFINED) : xstep x = XStepResult.ofCore (step x.core) x.V := by
  apply xstep_of_core x w hf
  unfold coreWord
  cases e : decodeFpPair w with
  | some i => exact absurd (decodeFpPair_undefined w i e) hd
  | none =>
    cases e2 : decodeSimd w with
    | none => rfl
    | some j => exact absurd (decodeSimd_undefined w j e2) hd

/-- The 26 SIMD&FP words of `irq_dispatch`'s vectorized copy are of the
second extension (and so `UNDEFINED` in the core model). -/
example : decodeSimd 0x3dc017e0 = .some (.ldstQ true 0 31 (BitVec.ofNat 64 0x50)) := rfl
example : decodeSimd 0x5e180404 = .some (.dupD 4 0 1) := rfl
example : decodeSimd 0x6c841963 = .some (.dpairWb false 3 6 11 (BitVec.ofNat 64 0x40) true) := rfl
example : decodeSimd 0x6d3f0961 = .none := rfl
example : decodeFpPair 0x6d3f0961 = .some { load := false, q := false, t := 1, t2 := 2, n := 11,
  off := BitVec.ofNat 64 ((sext64 7 0x7e).toNat * 8) } := rfl

end Arm64

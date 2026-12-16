/-!
# A call of a checked function, entered in a state

The instantiation of the discipline of `PtOs/Disc.lean` for a call entered
in `z`: its parameters (`envOf`: its `SP`, registers, `TPIDR_EL1`,
`PerCpu::current` and the pointers into its frame), the translation context
it needs (`GC`), its protected set (`protOf`) and layout (`Lay`), the
abstract state at its entry (`entryAS`), and `post_of_disc`: every run of a
checked function that reaches its return address comes back as `RootPost`
says, under A1 and A2 on its own steps and the contracts of its calls
(`CallEntry`, `CallSafe`). `PtOs/DiscCalls.lean` and `PtOs/DiscEl0.lean`
use it for `irq_dispatch` and `schedule_impl`, `PtOs/DiscCompose.lean` for
the functions they call.
-/

import PtOs.Disc

namespace PtOs

open Arm64
open PtOs.Disc

/-! ## A call entered in `z` -/

/-- The parameters of a call entered in `z` with stack bound `D`: its `SP`,
its registers, and (`kTp`, `kCur`) `TPIDR_EL1` and the 8 bytes of
`PerCpu::current` at `TPIDR_EL1 + 8`. -/
def envOf (z : XState) (D : Nat) : Env :=
  ⟨z.core.SP_EL1.toNat, D, fun j => if j = kTp then z.core.sys.TPIDR_EL1 else
    if j = kCur then BitVec.ofNat 64 (readLE z.core.mem (BitVec.ofNat 64 (z.core.sys.TPIDR_EL1.toNat + 8)) 8)
    else if 64 ≤ j then BitVec.ofNat 64 (z.core.SP_EL1.toNat - (j - 64)) else z.core.rX j⟩

theorem envOf_x {z : XState} {D j : Nat} (h : j < 31) : (envOf z D).x j = z.core.rX j := by
  show (if j = kTp then z.core.sys.TPIDR_EL1 else if j = kCur then
    BitVec.ofNat 64 (readLE z.core.mem (BitVec.ofNat 64 (z.core.sys.TPIDR_EL1.toNat + 8)) 8)
    else if 64 ≤ j then BitVec.ofNat 64 (z.core.SP_EL1.toNat - (j - 64)) else z.core.rX j) = _
  rw [if_neg (by unfold kTp; omega), if_neg (by unfold kCur; omega), if_neg (by omega)]

theorem envOf_tp {z : XState} {D : Nat} : (envOf z D).x kTp = z.core.sys.TPIDR_EL1 := by
  show (if kTp = kTp then z.core.sys.TPIDR_EL1 else if kTp = kCur then
    BitVec.ofNat 64 (readLE z.core.mem (BitVec.ofNat 64 (z.core.sys.TPIDR_EL1.toNat + 8)) 8)
    else if 64 ≤ kTp then BitVec.ofNat 64 (z.core.SP_EL1.toNat - (kTp - 64)) else z.core.rX kTp) = _
  rw [if_pos rfl]

/-- The pseudo-registers of the pointers into the frame. -/
theorem envOf_fp {z : XState} {D : Nat} (q : Nat) :
    (envOf z D).x (kFp q) = BitVec.ofNat 64 ((envOf z D).S0 - q) := by
  show (if kFp q = kTp then z.core.sys.TPIDR_EL1 else if kFp q = kCur then
    BitVec.ofNat 64 (readLE z.core.mem (BitVec.ofNat 64 (z.core.sys.TPIDR_EL1.toNat + 8)) 8)
    else if 64 ≤ kFp q then BitVec.ofNat 64 (z.core.SP_EL1.toNat - (kFp q - 64)) else z.core.rX (kFp q)) = _
  rw [if_neg (by unfold kFp kTp; omega), if_neg (by unfold kFp kCur; omega), if_pos (by unfold kFp; omega)]
  show BitVec.ofNat 64 (z.core.SP_EL1.toNat - (64 + q - 64)) = BitVec.ofNat 64 (z.core.SP_EL1.toNat - q)
  rw [Nat.add_sub_cancel_left]

theorem envOf_P {z : XState} {D : Nat} : (envOf z D).P = z.core.sys.TPIDR_EL1.toNat := by
  show ((envOf z D).x kTp).toNat = _
  rw [envOf_tp]

theorem envOf_cur {z : XState} {D : Nat} :
    ((envOf z D).x kCur).toNat = readLE z.core.mem (BitVec.ofNat 64 ((envOf z D).P + 8)) 8 := by
  rw [envOf_P]
  show (if kCur = kTp then z.core.sys.TPIDR_EL1 else if kCur = kCur then
    BitVec.ofNat 64 (readLE z.core.mem (BitVec.ofNat 64 (z.core.sys.TPIDR_EL1.toNat + 8)) 8)
    else if 64 ≤ kCur then BitVec.ofNat 64 (z.core.SP_EL1.toNat - (kCur - 64)) else z.core.rX kCur).toNat = _
  rw [if_neg (by decide), if_pos rfl]
  exact toNat_ofNat_lt (readLE_lt _ 8 _)

/-- The translation context a call needs (`r`, `W`): its code `ws` at `B`
fetched through the identity map; its stack read and written through it
and in `W`; every byte outside `prot` in `W`; `PerCpu::current` in `W`
and read through it; the `PerCpu` written through it; and what the
caller needs (`H`). -/
def GC (e : Env) (B : Nat) (ws : List (BitVec 32)) (prot : Nat → Prop) (H : State → (Nat → Prop) → Prop) (r : State)
    (W : Nat → Prop) : Prop :=
  CodeOk r W B ws ∧
    (∀ a, e.S0 - e.D ≤ a → a < e.S0 → IdAt r W .READ (BitVec.ofNat 64 a) ∧ IdAt r W .WRITE (BitVec.ofNat 64 a) ∧ W a) ∧
    (∀ a, ¬ prot a → W a) ∧ (∀ a, InCell e a → W a) ∧ IdAt r W .READ (BitVec.ofNat 64 (e.P + 8)) ∧
    (∀ a, e.P ≤ a → a < e.P + pcpuSize → IdAt r W .WRITE (BitVec.ofNat 64 a)) ∧ H r W

theorem gok_GC (e : Env) (B : Nat) (ws : List (BitVec 32)) (prot : Nat → Prop) (H : State → (Nat → Prop) → Prop) :
    GOk e prot (GC e B ws prot H) B ws :=
  ⟨fun _ _ h => h.1, fun _ _ h a h1 h2 => (h.2.1 a h1 h2).1, fun _ _ h a h1 h2 => (h.2.1 a h1 h2).2.1,
    fun _ _ h a h1 h2 => (h.2.1 a h1 h2).2.2, fun _ _ h => h.2.2.1, fun _ _ h => h.2.2.2.1, fun _ _ h => h.2.2.2.2.1,
    fun _ _ h => h.2.2.2.2.2.1⟩

/-- The protected set: the stack, the kept bytes, `PerCpu::current` and
`X`. -/
def protOf (e : Env) (keep X : Nat → Prop) (a : Nat) : Prop :=
  (e.S0 - e.D ≤ a ∧ a < e.S0) ∨ keep a ∨ InCell e a ∨ X a

/-- The layout a call relies on: the kept bytes off the stack, the stack
bound, `SP` 8-aligned; the `PerCpu` 8-aligned and off the stack, the kept
bytes and `X`. -/
structure Lay (e : Env) (keep X : Nat → Prop) : Prop where
  ks : ∀ a, keep a → ¬ (e.S0 - e.D ≤ a ∧ a < e.S0)
  dle : e.D ≤ e.S0
  al : e.S0 % 8 = 0
  pstk : ∀ a, e.P ≤ a → a < e.P + pcpuSize → ¬ (e.S0 - e.D ≤ a ∧ a < e.S0)
  pkeep : ∀ a, e.P ≤ a → a < e.P + pcpuSize → ¬ keep a
  pX : ∀ a, e.P ≤ a → a < e.P + pcpuSize → ¬ X a
  pal : e.P % 8 = 0
  plt : e.P + pcpuSize ≤ 2 ^ 64

theorem prot_lay {e : Env} {keep X : Nat → Prop} (hlt : e.S0 < 2 ^ 64) (h : Lay e keep X)
    (hfp : ∀ q, e.x (kFp q) = BitVec.ofNat 64 (e.S0 - q)) : Prot e (protOf e keep X) keep := by
  have hin : ∀ a, InCell e a → e.P ≤ a ∧ a < e.P + pcpuSize := fun a hc => ⟨by have := hc.1; omega,
    by have := hc.2; unfold pcpuSize; omega⟩
  refine ⟨fun a h1 h2 => Or.inl ⟨h1, h2⟩, fun a hk => Or.inr (Or.inl hk), h.ks, h.dle, hlt, h.al,
    fun a hc => Or.inr (Or.inr (Or.inl hc)), fun a h1 h2 hc hp => ?_, fun a hc => h.pstk a (hin a hc).1 (hin a hc).2,
    fun a hc => h.pkeep a (hin a hc).1 (hin a hc).2, h.pal, h.plt, hfp⟩
  rcases hp with hs | hk | hc' | hx
  · exact h.pstk a h1 h2 hs
  · exact h.pkeep a h1 h2 hk
  · exact hc hc'
  · exact h.pX a h1 h2 hx

/-- The abstract state at a function's entry: `SP = SP₀`, `x19`–`x30`
their own entry values, no slot, `PerCpu::current` its entry value, no
register derived from `SP`. -/
def entryAS : AS := ⟨0, [(19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27),
  (28, 28), (29, 29), (30, 30)], [], true, []⟩

theorem look_entry {j k : Nat} (h : look entryAS.regs j = .some k) : k = j ∧ j < 31 := by
  have hl : ∀ (l : List (Nat × Nat)), (∀ p, look l p = .none ∨ (look l p = .some p ∧ p < 31)) →
      look l j = .some k → k = j ∧ j < 31 := by
    intro l hl h
    rcases hl j with h1 | ⟨h1, h2⟩
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h; exact ⟨rfl, h2⟩
  apply hl entryAS.regs _ h
  intro p
  show look [(19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28),
    (29, 29), (30, 30)] p = .none ∨ _
  by_cases h19 : p = 19
  · subst h19; exact Or.inr ⟨rfl, by decide⟩
  by_cases h20 : p = 20
  · subst h20; exact Or.inr ⟨rfl, by decide⟩
  by_cases h21 : p = 21
  · subst h21; exact Or.inr ⟨rfl, by decide⟩
  by_cases h22 : p = 22
  · subst h22; exact Or.inr ⟨rfl, by decide⟩
  by_cases h23 : p = 23
  · subst h23; exact Or.inr ⟨rfl, by decide⟩
  by_cases h24 : p = 24
  · subst h24; exact Or.inr ⟨rfl, by decide⟩
  by_cases h25 : p = 25
  · subst h25; exact Or.inr ⟨rfl, by decide⟩
  by_cases h26 : p = 26
  · subst h26; exact Or.inr ⟨rfl, by decide⟩
  by_cases h27 : p = 27
  · subst h27; exact Or.inr ⟨rfl, by decide⟩
  by_cases h28 : p = 28
  · subst h28; exact Or.inr ⟨rfl, by decide⟩
  by_cases h29 : p = 29
  · subst h29; exact Or.inr ⟨rfl, by decide⟩
  by_cases h30 : p = 30
  · subst h30; exact Or.inr ⟨rfl, by decide⟩
  refine Or.inl ?_
  have ne : ∀ q, q ≠ p → (q == p) = false := fun q hq => by
    cases e : (q == p)
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true _ _ e) hq
  rw [look_cons, if_neg (by rw [ne 19 (Ne.symm h19)]; exact Bool.false_ne_true), look_cons,
    if_neg (by rw [ne 20 (Ne.symm h20)]; exact Bool.false_ne_true), look_cons,
    if_neg (by rw [ne 21 (Ne.symm h21)]; exact Bool.false_ne_true), look_cons,
    if_neg (by rw [ne 22 (Ne.symm h22)]; exact Bool.false_ne_true), look_cons,
    if_neg (by rw [ne 23 (Ne.symm h23)]; exact Bool.false_ne_true), look_cons,
    if_neg (by rw [ne 24 (Ne.symm h24)]; exact Bool.false_ne_true), look_cons,
    if_neg (by rw [ne 25 (Ne.symm h25)]; exact Bool.false_ne_true), look_cons,
    if_neg (by rw [ne 26 (Ne.symm h26)]; exact Bool.false_ne_true), look_cons,
    if_neg (by rw [ne 27 (Ne.symm h27)]; exact Bool.false_ne_true), look_cons,
    if_neg (by rw [ne 28 (Ne.symm h28)]; exact Bool.false_ne_true), look_cons,
    if_neg (by rw [ne 29 (Ne.symm h29)]; exact Bool.false_ne_true), look_cons,
    if_neg (by rw [ne 30 (Ne.symm h30)]; exact Bool.false_ne_true)]
  rfl

/-- The parameters of a call of `Fc` entered in `z`. -/
def envF (Fc : Fn) (z : XState) : Env := envOf z Fc.D

/-- Its protected set. -/
def protF (Fc : Fn) (keep X : Nat → Prop) (z : XState) : Nat → Prop := protOf (envF Fc z) keep X

/-- Its translation context. -/
def GF (Fc : Fn) (keep X : Nat → Prop) (H : State → (Nat → Prop) → Prop) (z : XState) :
    State → (Nat → Prop) → Prop :=
  GC (envF Fc z) Fc.B Fc.ws (protF Fc keep X z) H

/-- The abstract state at the entry describes the entry state. -/
theorem gam_entry {Fc : Fn} {keep X : Nat → Prop} {H : State → (Nat → Prop) → Prop} {z : XState}
    (hel : z.core.PSTATE.EL = .EL1) (hsp : z.core.PSTATE.SPSel = true) (hil : z.core.PSTATE.IL = false)
    (hctx : ∃ r W, Ctx r W z.core ∧ GF Fc keep X H z r W) :
    Gam (envF Fc z) (GF Fc keep X H z) keep z.core.mem entryAS z.core := by
  refine ⟨?_, Nat.zero_le _, fun j k hk => ?_, fun o k hk => ?_, hel, hsp, hil, hctx, fun _ _ => rfl, envOf_tp.symm,
    fun _ => envOf_cur.symm⟩
  · show z.core.SP_EL1 = BitVec.ofNat 64 (z.core.SP_EL1.toNat - 0)
    rw [Nat.sub_zero, BitVec.ofNat_toNat]
  · obtain ⟨e1, hj⟩ := look_entry hk
    rw [e1]
    exact (envOf_x hj).symm
  · cases hk

theorem prot_F {Fc : Fn} {keep X : Nat → Prop} {z : XState} (hlay : Lay (envF Fc z) keep X) :
    Prot (envF Fc z) (protF Fc keep X z) keep :=
  prot_lay z.core.SP_EL1.isLt hlay envOf_fp

/-- **The discipline of a call**, for a function with a checked
certificate (`hchk`) entered in `z` (`PC = B`, EL1h): every run that
reaches its return address `x30` — the first time, its own steps
satisfying A1 and A2, its calls their contracts — comes back as
`RootPost` says (`SP`, `x19`–`x29`, `TPIDR_EL1` and `PerCpu::current` as
at the entry, EL1h, the translation context, the kept bytes unchanged). -/
theorem post_of_disc {Fc : Fn} {keep X : Nat → Prop} {H : State → (Nat → Prop) → Prop} {z : XState}
    (hchk : checkList Fc Fc.cert = true) (h0 : lookAS Fc.cert Fc.B = .some entryAS)
    (hRB : ∀ pc a, lookAS Fc.cert pc = .some a → BitVec.ofNat 64 pc ≠ z.core.rX 30)
    (hz : z.core.PC = BitVec.ofNat 64 Fc.B) (hel : z.core.PSTATE.EL = .EL1) (hsp : z.core.PSTATE.SPSel = true)
    (hil : z.core.PSTATE.IL = false) (hlay : Lay (envF Fc z) keep X)
    (hctx : ∃ r W, Ctx r W z.core ∧ GF Fc keep X H z r W)
    (hcon : Contracts (envF Fc z) (GF Fc keep X H z) keep z.core.mem Fc (fun _ => False) (z.core.rX 30)) :
    ∀ (n : Nat) (y : XState), xrun n z = .normal y →
      Along (fun x x' => x.core.PC ≠ z.core.rX 30 ∧ BodySafe (GF Fc keep X H z) (protF Fc keep X z) Fc x x') n z →
      y.core.PC = z.core.rX 30 →
      RootPost (envF Fc z) (GF Fc keep X H z) keep z.core.mem (z.core.rX 30) y.core := by
  intro n y hr hal' hyR
  exact disc_returns rfl (gok_GC _ _ _ _ _) (prot_F hlay) hchk hcon (envOf_x (by decide)).symm hRB h0 hz
    (gam_entry hel hsp hil hctx) n y hr hal' hyR

/-- What a call of a checked function `Fc` entered in `z` assumes of its
entry (`keep`: the bytes it keeps; `X`: what else it must not write; `H`:
what its caller needs mapped): its return address is none of its
instructions, the layout, the translation context, and the contracts of
its callees. -/
structure CallEntry (Fc : Fn) (keep X : Nat → Prop) (H : State → (Nat → Prop) → Prop) (z : XState) : Prop where
  rb : ∀ pc a, lookAS Fc.cert pc = .some a → BitVec.ofNat 64 pc ≠ z.core.rX 30
  lay : Lay (envF Fc z) keep X
  ctx : ∃ r W, Ctx r W z.core ∧ GF Fc keep X H z r W
  con : Contracts (envF Fc z) (GF Fc keep X H z) keep z.core.mem Fc (fun _ => False) (z.core.rX 30)

/-- The steps of the call entered in `z` satisfy A1 (at the stores
`Fc.a1`) and A2 until it returns. -/
def CallSafe (Fc : Fn) (keep X : Nat → Prop) (H : State → (Nat → Prop) → Prop) (z : XState) (n : Nat) : Prop :=
  Along (fun x x' => x.core.PC ≠ z.core.rX 30 ∧ BodySafe (GF Fc keep X H z) (protF Fc keep X z) Fc x x') n z

end PtOs

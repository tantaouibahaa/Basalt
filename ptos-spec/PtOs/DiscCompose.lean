/-!
# Composing the disciplines of a function and of the functions it calls

`PtOs/Disc.lean` checks a function's calling-convention discipline under
contracts for the functions it calls (`Contracts`: each call satisfies a
`CalleeI`). Here a callee that has its own checked certificate discharges
its contract in the caller: `kidCall_of_obl` and `kidTail_of_obl` build the
`CalleeI` of a call (or tail call) of a checked function from the
obligations of that call (`Obl`), which are exactly what the callee's own
discipline needs:

* **its A1 and A2**, on its own steps until it returns, against its own
  protected set: its stack, the caller's kept bytes, **the caller's frame
  outside the out-parameters of the call** (`keepIn`), `PerCpu::current`
  and `X`. A store of the callee through a pointer the caller passed in
  may write the windows of the out-parameters and nothing else of the
  caller's frame;
* **the obligations of its own calls**, recursively (a call of another
  checked function), or their contracts (a function without a certificate:
  the context switch, an indirect call, a sink).

The out-parameters (`Fn.outs`) are the refinement of provenance: a call may
pass a pointer into the caller's frame, and the callee's contract allows it
to write only the window it was given (`PostC.stk`). `gam_after` keeps the
caller's slots outside the windows (`killWins`), which the check computes
(`afterCall`); here the callee's composed contract provides `PostC.stk` from
its `RootPost`: its kept bytes include the caller's frame outside the
windows.

The stack: a function's stack bound `Fn.D` covers the frames of the calls it
makes (`Fn.dc`, checked at each call: `a.d + dc t ≤ D`), so a callee's
stack lies inside its caller's, which the caller's context maps. The code:
every context implies a fixed `K` (the code of the closure mapped). The
return addresses: each activation avoids those of the calls it runs in
(`avIn`); the descendant ranges (`inR`) show that none is the address of an
instruction of the callee or of its own callees.
-/

import PtOs.DiscEntry

namespace PtOs

open Arm64
open PtOs.Disc

/-! ## Address ranges -/

/-- `x` lies in one of the ranges `[b, e)`. -/
def inR : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | r :: l, x => (decide (r.1 ≤ x) && decide (x < r.2)) || inR l x

/-- Some element satisfies `p`. -/
def anyL {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: l => p x || anyL p l

/-- No range of `l1` meets a range of `l2`. -/
def disjR (l1 l2 : List (Nat × Nat)) : Bool :=
  allL (fun (r1 : Nat × Nat) => allL (fun (r2 : Nat × Nat) => decide (r1.2 ≤ r2.1) || decide (r2.2 ≤ r1.1)) l2) l1

/-- Every range of `l1` lies in a range of `l2`. -/
def subR (l1 l2 : List (Nat × Nat)) : Bool :=
  allL (fun (r1 : Nat × Nat) => anyL (fun (r2 : Nat × Nat) => decide (r2.1 ≤ r1.1) && decide (r1.2 ≤ r2.2)) l2) l1

theorem disjR_one {r1 : Nat × Nat} {l2 : List (Nat × Nat)} {x : Nat}
    (h : allL (fun (r2 : Nat × Nat) => decide (r1.2 ≤ r2.1) || decide (r2.2 ≤ r1.1)) l2 = true) (h1 : r1.1 ≤ x ∧ x < r1.2)
    (h2 : inR l2 x = true) : False := by
  induction l2 with
  | nil => cases h2
  | cons r2 l ih =>
    obtain ⟨g1, g2⟩ := band_true h
    rcases bor_true h2 with h3 | h3
    · obtain ⟨h4, h5⟩ := band_true h3
      have h6 := of_decide_eq_true h4
      have h7 := of_decide_eq_true h5
      rcases bor_true g1 with h8 | h8
      · have := of_decide_eq_true h8
        omega
      · have := of_decide_eq_true h8
        omega
    · exact ih g2 h3

theorem disjR_sound {l1 l2 : List (Nat × Nat)} {x : Nat} (h : disjR l1 l2 = true) (h1 : inR l1 x = true)
    (h2 : inR l2 x = true) : False := by
  induction l1 with
  | nil => cases h1
  | cons r1 l ih =>
    obtain ⟨g1, g2⟩ := band_true h
    rcases bor_true h1 with h3 | h3
    · obtain ⟨h4, h5⟩ := band_true h3
      exact disjR_one g1 ⟨of_decide_eq_true h4, of_decide_eq_true h5⟩ h2
    · exact ih g2 h3

theorem subR_one {r1 : Nat × Nat} {l2 : List (Nat × Nat)} {x : Nat}
    (h : anyL (fun (r2 : Nat × Nat) => decide (r2.1 ≤ r1.1) && decide (r1.2 ≤ r2.2)) l2 = true) (h1 : r1.1 ≤ x ∧ x < r1.2) :
    inR l2 x = true := by
  induction l2 with
  | nil => cases h
  | cons r2 l ih =>
    rcases bor_true h with h3 | h3
    · obtain ⟨h4, h5⟩ := band_true h3
      have h6 := of_decide_eq_true h4
      have h7 := of_decide_eq_true h5
      show ((decide (r2.1 ≤ x) && decide (x < r2.2)) || inR l x) = true
      rw [decide_eq_true (by omega : r2.1 ≤ x), decide_eq_true (by omega : x < r2.2)]
      rfl
    · show ((decide (r2.1 ≤ x) && decide (x < r2.2)) || inR l x) = true
      rw [ih h3]
      cases (decide (r2.1 ≤ x) && decide (x < r2.2)) <;> rfl

theorem subR_sound {l1 l2 : List (Nat × Nat)} {x : Nat} (h : subR l1 l2 = true) (h1 : inR l1 x = true) :
    inR l2 x = true := by
  induction l1 with
  | nil => cases h1
  | cons r1 l ih =>
    obtain ⟨g1, g2⟩ := band_true h
    rcases bor_true h1 with h3 | h3
    · obtain ⟨h4, h5⟩ := band_true h3
      exact subR_one g1 ⟨of_decide_eq_true h4, of_decide_eq_true h5⟩
    · exact ih g2 h3

/-- The code of a function. -/
def codeR (Fc : Fn) : List (Nat × Nat) := [(Fc.B, Fc.B + 4 * Fc.ws.length)]

/-- An instruction of a checked certificate is one of the function's words. -/
theorem cert_code {Fc : Fn} (hchk : checkList Fc Fc.cert = true) {pc : Nat} {a : AS}
    (hl : lookAS Fc.cert pc = .some a) : inR (codeR Fc) pc = true := by
  have h1 : checkOne Fc pc a = true := lookAS_allL hchk hl
  unfold checkOne at h1
  cases hw : wordIn Fc.B Fc.ws pc with
  | none => rw [hw] at h1; cases h1
  | some w =>
    obtain ⟨k, hk, hpk, _⟩ := wordIn_some hw
    show ((decide (Fc.B ≤ pc) && decide (pc < Fc.B + 4 * Fc.ws.length)) || inR [] pc) = true
    rw [decide_eq_true (by omega : Fc.B ≤ pc), decide_eq_true (by omega : pc < Fc.B + 4 * Fc.ws.length)]
    rfl

/-! ## The context of a callee -/

/-- What a callee entered in `c` keeps: what its caller keeps, and the
caller's frame (`[SP, S0)` at the call) outside the windows `win` of the
out-parameters. -/
def keepIn (keep : Nat → Prop) (S0 : Nat) (win : List (Nat × Nat)) (c : XState) (v : Nat) : Prop :=
  keep v ∨ (c.core.SP_EL1.toNat ≤ v ∧ v < S0 ∧ ¬ InWin win c.core v)

/-- **The obligations of an activation** (`keep`, `X`, `H`, the avoid set
`Av`, the entry `c`). -/
def ObT : Type :=
  (Nat → Prop) → (Nat → Prop) → (State → (Nat → Prop) → Prop) → (BitVec 64 → Prop) → XState → Prop

/-- **The obligations of the calls a checked function `g` makes** in an
activation entered in `c`: for each call (or tail call), the obligations of
the callee if it is checked too (`kid t`), its contract otherwise. -/
def Kids (g : Fn) (kid : Option Nat → Option ObT) : ObT := fun keep X H Av c =>
  (∀ pc a t c0 c', CallAt (envF g c) (GF g keep X H c) keep c.core.mem g pc a t c0 c' →
    (match kid t with
    | .some ob => ob (keepIn keep (envF g c).S0 (g.outs pc) c') X (GF g keep X H c) (avIn (c.core.rX 30) Av) c'
    | .none => ∃ I, CalleeI (envF g c) (GF g keep X H c) keep (avIn (c.core.rX 30) Av) (g.rets t) (g.sw t)
        (g.outs pc) c' I)) ∧
  (∀ pc a t c0 c', TailAt (envF g c) (GF g keep X H c) keep c.core.mem g pc a t c0 c' →
    (match kid (.some t) with
    | .some ob => ob keep X (GF g keep X H c) Av c'
    | .none => ∃ I, CalleeI (envF g c) (GF g keep X H c) keep Av (g.rets (.some t)) (g.sw (.some t)) [] c' I))

/-- **The obligations of a call of the checked function `g`** entered in
`c`: A1 and A2 on its own steps until it returns (against its own protected
set, which includes what it keeps: its caller's kept bytes and frame
outside the out-parameters), and those of the calls it makes (`Kids`). -/
def Obl (g : Fn) (kid : Option Nat → Option ObT) : ObT := fun keep X H Av c =>
  (∀ n, AlongTo (c.core.rX 30) (fun x x' => BodySafe (GF g keep X H c) (protF g keep X c) g x x') n c) ∧
  Kids g kid keep X H Av c

/-- The obligations `ob` of the function called at `t` yield its contract
in every activation of `Pf` (laid out, its context implying `K`, avoiding
`DP`, the descendants of `Pf`). -/
def KidCall (Pf : Fn) (K : State → (Nat → Prop) → Prop) (DP : List (Nat × Nat)) (t : Option Nat) (ob : ObT) : Prop :=
  ∀ keep X H Av zp pc a c0 c, Lay (envF Pf zp) keep X → (∀ r W, H r W → K r W) →
    (∀ p : BitVec 64, avIn (zp.core.rX 30) Av p → inR DP p.toNat = false) →
    CallAt (envF Pf zp) (GF Pf keep X H zp) keep zp.core.mem Pf pc a t c0 c →
    ob (keepIn keep (envF Pf zp).S0 (Pf.outs pc) c) X (GF Pf keep X H zp) (avIn (zp.core.rX 30) Av) c →
    ∃ I, CalleeI (envF Pf zp) (GF Pf keep X H zp) keep (avIn (zp.core.rX 30) Av) (Pf.rets t) (Pf.sw t) (Pf.outs pc) c I

/-- The same for a tail call of `t`. -/
def KidTail (Pf : Fn) (K : State → (Nat → Prop) → Prop) (DP : List (Nat × Nat)) (t : Nat) (ob : ObT) : Prop :=
  ∀ keep X H Av zp pc a c0 c, Lay (envF Pf zp) keep X → (∀ r W, H r W → K r W) →
    (∀ p : BitVec 64, avIn (zp.core.rX 30) Av p → inR DP p.toNat = false) →
    TailAt (envF Pf zp) (GF Pf keep X H zp) keep zp.core.mem Pf pc a t c0 c →
    ob keep X (GF Pf keep X H zp) Av c →
    ∃ I, CalleeI (envF Pf zp) (GF Pf keep X H zp) keep Av (Pf.rets (.some t)) (Pf.sw (.some t)) [] c I

/-- The obligations of the callee at `t`, from a list. -/
def lookOb : List (Nat × ObT) → Nat → Option ObT
  | [], _ => .none
  | p :: l, t => if p.1 == t then .some p.2 else lookOb l t

/-- The callees with obligations of their own (the checked ones), by
address. -/
def kidOf (l : List (Nat × ObT)) : Option Nat → Option ObT
  | .some t => lookOb l t
  | .none => .none

/-- `P` holds of every entry. -/
def AllOb (P : Nat → ObT → Prop) : List (Nat × ObT) → Prop
  | [] => True
  | p :: l => P p.1 p.2 ∧ AllOb P l

theorem lookOb_all {P : Nat → ObT → Prop} {l : List (Nat × ObT)} (h : AllOb P l) {t : Nat} {ob : ObT}
    (hl : lookOb l t = .some ob) : P t ob := by
  induction l with
  | nil => cases hl
  | cons p l ih =>
    have hl' : (if p.1 == t then Option.some p.2 else lookOb l t) = Option.some ob := hl
    by_cases e : (p.1 == t) = true
    · rw [if_pos e] at hl'
      cases hl'
      have e1 : p.1 = t := Nat.eq_of_beq_eq_true _ _ e
      rw [← e1]
      exact h.1
    · rw [if_neg e] at hl'
      exact ih h.2 hl'

theorem kc_of_list {g : Fn} {K : State → (Nat → Prop) → Prop} {D : List (Nat × Nat)} {l : List (Nat × ObT)}
    (h : AllOb (fun a ob => KidCall g K D (.some a) ob) l) : ∀ t ob, kidOf l t = .some ob → KidCall g K D t ob := by
  intro t ob hl
  cases t with
  | none => cases hl
  | some t => exact lookOb_all h hl

theorem kt_of_list {g : Fn} {K : State → (Nat → Prop) → Prop} {D : List (Nat × Nat)} {l : List (Nat × ObT)}
    (h : AllOb (fun a ob => KidTail g K D a ob) l) : ∀ t ob, kidOf l (.some t) = .some ob → KidTail g K D t ob :=
  fun _ _ hl => lookOb_all h hl

/-- **The contracts of a function's calls from their obligations.** -/
theorem contracts_of_obl {g : Fn} {kid : Option Nat → Option ObT} {K : State → (Nat → Prop) → Prop}
    {Dg : List (Nat × Nat)}
    (hkc : ∀ t ob, kid t = .some ob → KidCall g K Dg t ob)
    (hkt : ∀ t ob, kid (.some t) = .some ob → KidTail g K Dg t ob)
    {keep X : Nat → Prop} {H : State → (Nat → Prop) → Prop} {Av : BitVec 64 → Prop} {c : XState}
    (hlay : Lay (envF g c) keep X) (hK : ∀ r W, H r W → K r W)
    (hJ : ∀ p : BitVec 64, avIn (c.core.rX 30) Av p → inR Dg p.toNat = false)
    (hob : Kids g kid keep X H Av c) :
    Contracts (envF g c) (GF g keep X H c) keep c.core.mem g Av (c.core.rX 30) := by
  obtain ⟨hc, ht⟩ := hob
  refine ⟨fun pc a t c0 c' hca => ?_, fun pc a t c0 c' hta => ?_⟩
  · have h1 := hc pc a t c0 c' hca
    cases hk : kid t with
    | none => rw [hk] at h1; exact h1
    | some ob =>
      rw [hk] at h1
      exact hkc t ob hk keep X H Av c pc a c0 c' hlay hK hJ hca h1
  · have h1 := ht pc a t c0 c' hta
    cases hk : kid (.some t) with
    | none => rw [hk] at h1; exact h1
    | some ob =>
      rw [hk] at h1
      exact hkt t ob hk keep X H Av c pc a c0 c' hlay hK hJ hta h1

/-! ## The callee's own run -/

/-- **The run of a checked function from its entry**, under its own
obligations: an invariant of its states until it returns, which comes back
as `RootPost` says and stays away from `Av`. -/
theorem run_of_disc {g : Fn} {keep X : Nat → Prop} {H : State → (Nat → Prop) → Prop} {Av : BitVec 64 → Prop}
    {c : XState} (hchk : checkList g g.cert = true) (h0 : lookAS g.cert g.B = .some entryAS)
    (hz : c.core.PC = BitVec.ofNat 64 g.B) (hel : c.core.PSTATE.EL = .EL1) (hsp : c.core.PSTATE.SPSel = true)
    (hil : c.core.PSTATE.IL = false) (hlay : Lay (envF g c) keep X)
    (hctx : ∃ r W, Ctx r W c.core ∧ GF g keep X H c r W)
    (hRB : ∀ pc a, lookAS g.cert pc = .some a → BitVec.ofNat 64 pc ≠ c.core.rX 30)
    (hAv : ∀ pc a, lookAS g.cert pc = .some a → ¬ Av (BitVec.ofNat 64 pc))
    (hcon : Contracts (envF g c) (GF g keep X H c) keep c.core.mem g Av (c.core.rX 30))
    (hsafe : ∀ n, AlongTo (c.core.rX 30) (fun x x' => BodySafe (GF g keep X H c) (protF g keep X c) g x x') n c) :
    ∃ I : XState → Prop, I c ∧
      (∀ y y', I y → y.core.PC ≠ c.core.rX 30 → xstep y = .normal y' → I y') ∧
      (∀ y, I y → y.core.PC = c.core.rX 30 → RootPost (envF g c) (GF g keep X H c) keep c.core.mem (c.core.rX 30) y.core) ∧
      (∀ y, I y → y.core.PC ≠ c.core.rX 30 → ¬ Av y.core.PC) := by
  refine ⟨fun y => Inv (envF g c) (GF g keep X H c) keep c.core.mem g Av (c.core.rX 30) y ∧
    ∀ n, AlongTo (c.core.rX 30) (fun x x' => BodySafe (GF g keep X H c) (protF g keep X c) g x x') n y,
    ⟨Or.inl ⟨g.B, entryAS, h0, hz, gam_entry hel hsp hil hctx⟩, hsafe⟩, fun y y' hy hne hx => ?_,
    fun y hy hyR => inv_done (envOf_x (by decide)).symm hRB hy.1 hyR,
    fun y hy hne => inv_away hAv hy.1 hne⟩
  obtain ⟨hi, hs⟩ := hy
  have h1 : ∀ n, BodySafe (GF g keep X H c) (protF g keep X c) g y y' ∧
      AlongTo (c.core.rX 30) (fun x x' => BodySafe (GF g keep X H c) (protF g keep X c) g x x') n y' := by
    intro n
    exact hs (n + 1) hne y' hx
  exact ⟨inv_step rfl (gok_GC _ _ _ _ _) (prot_F hlay) hchk hcon (envOf_x (by decide)).symm hi hne hx (h1 0).1,
    fun n => (h1 n).2⟩

/-! ## The callee's entry, from the caller's -/

/-- **The callee's layout**: its stack inside the caller's (`d + D ≤
D_caller`), what it keeps within what the caller keeps and the caller's
frame. -/
theorem lay_gen {Pf h : Fn} {keep keep' X : Nat → Prop} {zp c : XState} {d : Nat}
    (hlay : Lay (envF Pf zp) keep X) (hS : (envF h c).S0 = (envF Pf zp).S0 - d)
    (hP : (envF h c).P = (envF Pf zp).P) (hD : d + h.D ≤ Pf.D) (hal : d % 8 = 0)
    (hk : ∀ v, keep' v → keep v ∨ ((envF Pf zp).S0 - d ≤ v ∧ v < (envF Pf zp).S0)) : Lay (envF h c) keep' X := by
  have hdP : (envF Pf zp).D = Pf.D := rfl
  have hdh : (envF h c).D = h.D := rfl
  have hle := hlay.dle
  refine ⟨fun v hv hin => ?_, by omega, by have := hlay.al; omega, fun v h1 h2 hin => ?_, fun v h1 h2 hk' => ?_,
    fun v h1 h2 => ?_, by rw [hP]; exact hlay.pal, by rw [hP]; exact hlay.plt⟩
  · rcases hk v hv with hk' | ⟨h1, h2⟩
    · exact hlay.ks v hk' ⟨by omega, by omega⟩
    · omega
  · rw [hP] at h1 h2
    exact hlay.pstk v h1 h2 ⟨by omega, by omega⟩
  · rw [hP] at h1 h2
    rcases hk v hk' with hk'' | ⟨h3, h4⟩
    · exact hlay.pkeep v h1 h2 hk''
    · exact hlay.pstk v h1 h2 ⟨by omega, h4⟩
  · rw [hP] at h1 h2
    exact hlay.pX v h1 h2

/-- **The callee's translation context**, from the caller's. -/
theorem ctx_gen {Pf h : Fn} {keep keep' X : Nat → Prop} {H : State → (Nat → Prop) → Prop} {zp c : XState} {d : Nat}
    {K : State → (Nat → Prop) → Prop} (hK : ∀ r W, H r W → K r W) (hKh : ∀ r W, K r W → CodeOk r W h.B h.ws)
    (hlay : Lay (envF Pf zp) keep X) (hgood : ∃ r W, Ctx r W c.core ∧ GF Pf keep X H zp r W)
    (hS : (envF h c).S0 = (envF Pf zp).S0 - d) (hP : (envF h c).P = (envF Pf zp).P) (hD : d + h.D ≤ Pf.D)
    (hkk : ∀ v, keep v → keep' v) :
    ∃ r W, Ctx r W c.core ∧ GF h keep' X (GF Pf keep X H zp) c r W := by
  have hle := hlay.dle
  have hdP : (envF Pf zp).D = Pf.D := rfl
  have hdh : (envF h c).D = h.D := rfl
  obtain ⟨r, W, hcx, hG⟩ := hgood
  refine ⟨r, W, hcx, ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hG
  refine ⟨hKh r W (hK r W g7), fun v h1 h2 => g2 v (by omega) (by omega), fun v hv => ?_, fun v hv => ?_, ?_,
    fun v h1 h2 => ?_, ⟨g1, g2, g3, g4, g5, g6, g7⟩⟩
  · by_cases hst : (envF Pf zp).S0 - (envF Pf zp).D ≤ v ∧ v < (envF Pf zp).S0
    · exact (g2 v hst.1 hst.2).2.2
    · exact g3 v (fun hp => by
        rcases hp with hp | hp | hp | hp
        · exact hst hp
        · exact hv (Or.inr (Or.inl (hkk v hp)))
        · exact hv (Or.inr (Or.inr (Or.inl (by unfold InCell; rw [hP]; exact hp))))
        · exact hv (Or.inr (Or.inr (Or.inr hp))))
  · exact g4 v (by unfold InCell at hv ⊢; rw [hP] at hv; exact hv)
  · rw [hP]
    exact g5
  · rw [hP] at h1 h2
    exact g6 v h1 h2

/-- The callee's `SP` and `PerCpu` at a call. -/
theorem call_env {Pf h : Fn} {keep X : Nat → Prop} {H : State → (Nat → Prop) → Prop} {zp : XState} {pc : Nat} {a : AS}
    {t : Option Nat} {c0 c : XState}
    (hc : CallAt (envF Pf zp) (GF Pf keep X H zp) keep zp.core.mem Pf pc a t c0 c) :
    (envF h c).S0 = (envF Pf zp).S0 - a.d ∧ (envF h c).P = (envF Pf zp).P ∧
      ∃ r W, Ctx r W c.core ∧ GF Pf keep X H zp r W := by
  obtain ⟨_, _, hsp, _, hm, hps, hsys⟩ := hc.nxt
  have hS := zp.core.SP_EL1.isLt
  obtain ⟨r, W, hcx, hG⟩ := hc.gam.good
  refine ⟨?_, ?_, r, W, ⟨by rw [hsys]; exact hcx.sctlr, by rw [hsys]; exact hcx.tcr, by rw [hsys]; exact hcx.ttbr0,
    by rw [hsys]; exact hcx.mair, by rw [hps]; exact hcx.el, by rw [hm]; exact hcx.mem⟩, hG⟩
  · show c.core.SP_EL1.toNat = _
    rw [hsp, hc.gam.sp]
    exact toNat_ofNat_lt (by show zp.core.SP_EL1.toNat - a.d < 2 ^ 64; omega)
  · rw [envOf_P, envOf_P, hsys, hc.gam.tp, envOf_tp]

/-- The callee's `SP` and `PerCpu` at a tail call. -/
theorem tail_env {Pf h : Fn} {keep X : Nat → Prop} {H : State → (Nat → Prop) → Prop} {zp : XState} {pc : Nat} {a : AS}
    {t : Nat} {c0 c : XState}
    (hc : TailAt (envF Pf zp) (GF Pf keep X H zp) keep zp.core.mem Pf pc a t c0 c) :
    (envF h c).S0 = (envF Pf zp).S0 - 0 ∧ (envF h c).P = (envF Pf zp).P ∧ c.core.rX 30 = zp.core.rX 30 := by
  have hS := zp.core.SP_EL1.isLt
  obtain ⟨hsp, hcs⟩ := exit_regs hc.gam1 hc.ex
  refine ⟨?_, ?_, ?_⟩
  · show c.core.SP_EL1.toNat = _
    rw [hsp]
    exact toNat_ofNat_lt (by show zp.core.SP_EL1.toNat - 0 < 2 ^ 64; omega)
  · rw [envOf_P, envOf_P, hc.gam1.tp, envOf_tp]
  · rw [hcs 30 (by decide) (by decide)]
    exact envOf_x (by decide)

/-! ## A call of a checked function discharges its contract -/

/-- The return address of a call is an instruction of the caller. -/
theorem ret_code {Pf : Fn} {e : Env} {G : State → (Nat → Prop) → Prop} {keep : Nat → Prop}
    {m0 : BitVec 64 → BitVec 8} {pc : Nat} {a : AS} {t : Option Nat} {c0 c : XState}
    (hchk : checkList Pf Pf.cert = true) (hc : CallAt e G keep m0 Pf pc a t c0 c) (hrt : Pf.rets t = true)
    (hlt : Pf.B + 4 * Pf.ws.length < 2 ^ 64) :
    c.core.rX 30 = BitVec.ofNat 64 (pc + 4) ∧ inR (codeR Pf) (pc + 4) = true ∧ pc + 4 < 2 ^ 64 := by
  obtain ⟨w, hw, ht⟩ := hc.word
  obtain ⟨hle, _, _, _⟩ := check_call hchk hc.look hw ht hrt
  unfold leIn at hle
  cases hl : lookAS Pf.cert (pc + 4) with
  | none => rw [hl] at hle; cases hle
  | some b =>
    have hin := cert_code hchk hl
    refine ⟨hc.nxt.2.1, hin, ?_⟩
    have h1 : ((decide (Pf.B ≤ pc + 4) && decide (pc + 4 < Pf.B + 4 * Pf.ws.length)) || inR [] (pc + 4)) = true := hin
    rcases bor_true h1 with h2 | h2
    · have := of_decide_eq_true (band_true h2).2
      omega
    · cases h2

/-- The instructions of a checked function lie in its descendant ranges,
and their addresses do not wrap around. -/
theorem cert_in {h : Fn} {Dh : List (Nat × Nat)} (hchk : checkList h h.cert = true) (hcode : subR (codeR h) Dh = true)
    (hlth : h.B + 4 * h.ws.length < 2 ^ 64) {pc : Nat} {a : AS} (hl : lookAS h.cert pc = .some a) :
    inR Dh (BitVec.ofNat 64 pc).toNat = true := by
  have h1 := cert_code hchk hl
  have h2 : ((decide (h.B ≤ pc) && decide (pc < h.B + 4 * h.ws.length)) || inR [] pc) = true := h1
  rcases bor_true h2 with h3 | h3
  · rw [toNat_ofNat_lt (by have := of_decide_eq_true (band_true h3).2; omega)]
    exact subR_sound hcode h1
  · cases h3

/-- The run of a checked callee, from its obligations, in the caller's
terms: `CalleeI`. -/
theorem calleeI_of_run {Pf h : Fn} {keep keep' X : Nat → Prop} {H : State → (Nat → Prop) → Prop} {zp c : XState}
    {d : Nat} {Av : BitVec 64 → Prop} {rets sw : Bool} {win : List (Nat × Nat)} {I : XState → Prop}
    (hS : (envF h c).S0 = (envF Pf zp).S0 - d) (hP : (envF h c).P = (envF Pf zp).P)
    (hSP : c.core.SP_EL1.toNat = (envF Pf zp).S0 - d)
    (hkk : ∀ v, keep v → keep' v)
    (hst : ∀ v, c.core.SP_EL1.toNat ≤ v → v < (envF Pf zp).S0 → ¬ InWin win c.core v → keep' v)
    (hrt : rets = true) (hsw : sw = false) (hI0 : I c)
    (hIs : ∀ y y', I y → y.core.PC ≠ c.core.rX 30 → xstep y = .normal y' → I y')
    (hId : ∀ y, I y → y.core.PC = c.core.rX 30 →
      RootPost (envF h c) (GF h keep' X (GF Pf keep X H zp) c) keep' c.core.mem (c.core.rX 30) y.core)
    (hIa : ∀ y, I y → y.core.PC ≠ c.core.rX 30 → ¬ Av y.core.PC) :
    CalleeI (envF Pf zp) (GF Pf keep X H zp) keep Av rets sw win c I := by
  refine ⟨hI0, hIs, fun y hy hyR => ?_, hIa⟩
  have hp := hId y hy hyR
  rw [hrt, hsw]
  refine ⟨rfl, ⟨hp.pc, ?_, fun j h1 h2 => ?_, hp.el, hp.spsel, hp.il, ?_, fun v hv => hp.keep v (hkk _ hv),
    fun v h1 h2 h3 => hp.keep v (hst _ h1 h2 h3), ?_, fun _ => ?_, fun hs => by cases hs⟩⟩
  · rw [hp.sp]
    exact BitVec.ofNat_toNat _
  · rw [hp.cs j h1 h2]
    exact envOf_x (by omega)
  · obtain ⟨r, W, hcx, hG⟩ := hp.good
    exact ⟨r, W, hcx, hG.2.2.2.2.2.2⟩
  · rw [hp.tp]
    exact envOf_tp
  · have h1 := hp.cell
    rw [envOf_cur] at h1
    have hP' : (envOf c h.D).P = (envF Pf zp).P := hP
    have hP'' : (envF h c).P = (envF Pf zp).P := hP
    rw [hP', hP''] at h1
    exact h1

/-- **A call of a checked function `h` from `Pf` discharges its contract**
under the obligations of the call (`Obl h kid`), given the obligations of
`h`'s own callees discharge theirs (`hkc`, `hkt`). The facts about the two
functions (`hdc`: `Pf`'s stack bound for the call is `h`'s; `h` returns and
is not the context switch; the ranges: `h`'s code inside its descendant
ranges `Dh`, those inside `Pf`'s `DP`, `Pf`'s code outside `Dh`; `h`'s code
mapped in every context, `hKh`) are checked by evaluation. -/
theorem kidCall_of_obl {h Pf : Fn} {kid : Option Nat → Option ObT} {K : State → (Nat → Prop) → Prop}
    {Dh DP : List (Nat × Nat)}
    (hchk : checkList h h.cert = true) (h0 : lookAS h.cert h.B = .some entryAS) (hchkP : checkList Pf Pf.cert = true)
    (hdc : Pf.dc (.some h.B) = h.D) (hrt : Pf.rets (.some h.B) = true) (hsw : Pf.sw (.some h.B) = false)
    (hKh : ∀ r W, K r W → CodeOk r W h.B h.ws) (hcode : subR (codeR h) Dh = true) (hsub : subR Dh DP = true)
    (hsep : disjR (codeR Pf) Dh = true) (hlt : Pf.B + 4 * Pf.ws.length < 2 ^ 64) (hlth : h.B + 4 * h.ws.length < 2 ^ 64)
    (hkc : ∀ t ob, kid t = .some ob → KidCall h K Dh t ob)
    (hkt : ∀ t ob, kid (.some t) = .some ob → KidTail h K Dh t ob) :
    KidCall Pf K DP (.some h.B) (Obl h kid) := by
  intro keep X H Av zp pc a c0 c hlay hK hJ hc hob
  obtain ⟨hR, hRin, hR64⟩ := ret_code hchkP hc hrt hlt
  obtain ⟨w, hw, ht⟩ := hc.word
  obtain ⟨_, _, hD, hal⟩ := check_call hchkP hc.look hw ht hrt
  rw [hdc] at hD
  obtain ⟨hpc1, _, hsp, _, _, hps, _⟩ := hc.nxt
  have hg0 := hc.gam
  obtain ⟨hS, hP, hgood⟩ := call_env (h := h) hc
  have hSP : c.core.SP_EL1.toNat = (envF Pf zp).S0 - a.d := hS
  have hlay' : Lay (envF h c) (keepIn keep (envF Pf zp).S0 (Pf.outs pc) c) X :=
    lay_gen hlay hS hP hD hal (fun v hv => by
      rcases hv with hv | ⟨h1, h2, _⟩
      · exact Or.inl hv
      · exact Or.inr ⟨by rw [← hSP]; exact h1, h2⟩)
  have hctx := ctx_gen (keep' := keepIn keep (envF Pf zp).S0 (Pf.outs pc) c) hK hKh hlay hgood hS hP hD
    (fun v hv => Or.inl hv)
  have hJh : ∀ p : BitVec 64, avIn (c.core.rX 30) (avIn (zp.core.rX 30) Av) p → inR Dh p.toNat = false := by
    intro p hp
    cases hd : inR Dh p.toNat
    · rfl
    · exfalso
      rcases hp with hp | hp
      · rw [hp, hR, toNat_ofNat_lt hR64] at hd
        exact disjR_sound hsep hRin hd
      · have h1 := hJ p hp
        rw [subR_sound hsub hd] at h1
        cases h1
  have hcon := contracts_of_obl hkc hkt hlay' (fun r W (hG : GF Pf keep X H zp r W) => hK r W hG.2.2.2.2.2.2) hJh hob.2
  have hRB : ∀ pc' a', lookAS h.cert pc' = .some a' → BitVec.ofNat 64 pc' ≠ c.core.rX 30 := by
    intro pc' a' hl he
    have h1 := hJh (BitVec.ofNat 64 pc') (Or.inl he)
    rw [cert_in hchk hcode hlth hl] at h1
    cases h1
  have hAv : ∀ pc' a', lookAS h.cert pc' = .some a' → ¬ avIn (zp.core.rX 30) Av (BitVec.ofNat 64 pc') := by
    intro pc' a' hl he
    have h1 := hJh (BitVec.ofNat 64 pc') (Or.inr he)
    rw [cert_in hchk hcode hlth hl] at h1
    cases h1
  obtain ⟨I, hI0, hIs, hId, hIa⟩ := run_of_disc hchk h0 hpc1 (by rw [hps]; exact hg0.el) (by rw [hps]; exact hg0.spsel)
    (by rw [hps]; exact hg0.il) hlay' hctx hRB hAv hcon hob.1
  exact ⟨I, calleeI_of_run (keep' := keepIn keep (envF Pf zp).S0 (Pf.outs pc) c) hS hP hSP (fun v hv => Or.inl hv) (fun v h1 h2 h3 => Or.inr ⟨h1, h2, h3⟩) hrt hsw
    hI0 hIs hId hIa⟩

/-- **A tail call of a checked function `h` from `Pf` discharges its
contract** (the same, the caller's frame being empty). -/
theorem kidTail_of_obl {h Pf : Fn} {kid : Option Nat → Option ObT} {K : State → (Nat → Prop) → Prop}
    {Dh DP : List (Nat × Nat)}
    (hchk : checkList h h.cert = true) (h0 : lookAS h.cert h.B = .some entryAS) (hchkP : checkList Pf Pf.cert = true)
    (hdc : Pf.dc (.some h.B) = h.D) (hsw : Pf.sw (.some h.B) = false)
    (hKh : ∀ r W, K r W → CodeOk r W h.B h.ws) (hcode : subR (codeR h) Dh = true) (hsub : subR Dh DP = true)
    (hsep : disjR (codeR Pf) Dh = true) (hlth : h.B + 4 * h.ws.length < 2 ^ 64)
    (hkc : ∀ t ob, kid t = .some ob → KidCall h K Dh t ob)
    (hkt : ∀ t ob, kid (.some t) = .some ob → KidTail h K Dh t ob) :
    KidTail Pf K DP h.B (Obl h kid) := by
  intro keep X H Av zp pc a c0 c hlay hK hJ hta hob
  obtain ⟨w, hw, ht⟩ := hta.word
  have hlo : leIn Pf.cert h.B a = false := by
    unfold leIn
    cases hb : lookAS Pf.cert h.B with
    | none => rfl
    | some b =>
      exfalso
      exact disjR_sound hsep (cert_code hchkP hb) (subR_sound hcode (cert_code hchk h0))
  obtain ⟨_, hrt, _, hD⟩ := check_tail hchkP hta.look hw ht hlo
  rw [hdc] at hD
  obtain ⟨hS, hP, hR⟩ := tail_env (h := h) hta
  have hSP : c.core.SP_EL1.toNat = (envF Pf zp).S0 - 0 := hS
  have hlay' : Lay (envF h c) keep X := lay_gen hlay hS hP (by omega) (by omega) (fun v hv => Or.inl hv)
  have hctx := ctx_gen (keep' := keep) hK hKh hlay hta.gam1.good hS hP (by omega) (fun v hv => hv)
  have hJh : ∀ p : BitVec 64, avIn (c.core.rX 30) Av p → inR Dh p.toNat = false := by
    intro p hp
    cases hd : inR Dh p.toNat
    · rfl
    · exfalso
      have h1 := hJ p (by rw [← hR]; exact hp)
      rw [subR_sound hsub hd] at h1
      cases h1
  have hcon := contracts_of_obl hkc hkt hlay' (fun r W (hG : GF Pf keep X H zp r W) => hK r W hG.2.2.2.2.2.2) hJh hob.2
  have hRB : ∀ pc' a', lookAS h.cert pc' = .some a' → BitVec.ofNat 64 pc' ≠ c.core.rX 30 := by
    intro pc' a' hl he
    have h1 := hJh (BitVec.ofNat 64 pc') (Or.inl he)
    rw [cert_in hchk hcode hlth hl] at h1
    cases h1
  have hAv : ∀ pc' a', lookAS h.cert pc' = .some a' → ¬ Av (BitVec.ofNat 64 pc') := by
    intro pc' a' hl he
    have h1 := hJh (BitVec.ofNat 64 pc') (Or.inr he)
    rw [cert_in hchk hcode hlth hl] at h1
    cases h1
  have hg1 := hta.gam1
  obtain ⟨I, hI0, hIs, hId, hIa⟩ := run_of_disc hchk h0 hta.pc1 hg1.el hg1.spsel hg1.il hlay' hctx hRB hAv hcon hob.1
  exact ⟨I, calleeI_of_run (keep' := keep) hS hP hSP (fun v hv => hv) (fun v h1 h2 _ => by omega) hrt hsw hI0 hIs hId hIa⟩

end PtOs

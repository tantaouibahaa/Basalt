/-!
# The untyped iota of an auxiliary recursor, and why typing it stops the collapse

`IsDefEq.iota` is typed only when the recursor's `RecInfo.prop` is set.
An auxiliary recursor of a nested block used to keep the block's flag
(`restoreKind`), but its rules fire on the constructors of the external
inductive `J` it copies, and the iota rule does not look at the levels of
the major premise's constructor. When `J`'s level may be zero, `J`'s
constructors at level `0` are proofs, so proof irrelevance equated two
different ones, untyped congruence put them under the auxiliary
recursor, and untyped iota followed by typed beta computed each side to a
different minor premise: replay accepted a closed proof of
`∀ p : Prop, p` (PR 58).

The declarations, which both kernels and the reference checker accept
(the test elaborates them from Basalt source, exports and converts them
into `NCBase`):

```lean
inductive Two (α : Sort u) : Sort u where   -- may be a proposition
  | a : Two α
  | b : Two α
inductive T where                            -- level 1
  | mk : Two T → T
def M1 : T → Type := fun _ => Prop
def M2 : Two T → Type := fun _ => Prop
def MK : (x : Two T) → M2 x → M1 (T.mk x) := fun _ _ => ((p : Prop) → p → p)
def MA : M2 (@Two.a T) := (p : Prop) → p → p
def MB : M2 (@Two.b T) := (p : Prop) → p
```

`restoreKind` now gives an auxiliary recursor the flag
`ri.prop || J may be a proposition` (`auxProp`), so `T.rec_1`'s flag is
set (`env_facts`, `recOK_sound`) and its iota is typed. This file is the
regression record. Proof irrelevance still equates `Two.a.{0} P` and
`Two.b.{0} P` (`majA_majB`, `P := ∀ p : Prop, p`), congruence still puts
them under `T.rec_1.{1} M1 M2 MK MA MB`, and the five beta steps of the
right-hand sides are still typed (`rhsA_beta`, `rhsB_beta`); but iota
now contracts each redex only given a type for it (`iota_rec1`), so the
attack proves `MA ≡ MB` only from typings of both redexes
(`minors_eq_typed`), and `bad` is a theorem of replay only under the same
hypotheses (`replays_bad_typed`). Those hypotheses are false given
injectivity: a typed major premise of `T.rec_1` has type `Two.{1} T`, and
`Two.a.{0} P` has type `Two.{0} P`, so typing a redex needs
`Two.{0} P ≡ Two.{1} T`, which spine injectivity refutes
(`attack_blocked`, from `InjWF env 0`, open for the full judgment). The
statements `minors_eq`, `idProp_falseP`, `idProof_false`
and `replays_bad` are gone: their proofs used iota on an untyped redex,
which is no longer a step of the judgment. The reference checker still
rejects `bad` (`checker_rejects_bad`), and still accepts the
declarations (`decls_ok`).
-/

import Selfcheck.Sound
import Selfcheck.InjReplay

namespace NestedCollapse

open Selfcheck

def one : Level := .succ .zero

/-- `Two.{u} : Sort u → Sort u` (40), constructors `Two.a`, `Two.b` (73, 74). -/
def twoType : Expr := .pi (.sort (.param 0)) (.sort (.param 0))
def twoCtorType : Expr := .pi (.sort (.param 0)) (.app (.const 40 [.param 0]) (.bvar 0))
/-- `T` (76), `T.mk : Two.{1} T → T` (109). -/
def tT : Expr := .const 76 []
def twoT : Expr := .app (.const 40 [one]) tT
def mkType : Expr := .pi twoT tT
/-- The motives `M1 := fun _ : T => Prop` (111), `M2 := fun _ : Two T => Prop` (112). -/
def m1Type : Expr := .pi tT (.sort one)
def m2Type : Expr := .pi twoT (.sort one)
/-- `∀ p : Prop, p → p` and `∀ p : Prop, p`. -/
def idProp : Expr := .pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
def falseP : Expr := .pi (.sort .zero) (.bvar 0)
/-- The minors: `MK : (x : Two T) → M2 x → M1 (T.mk x)` (113), `MA : M2 Two.a` (114), `MB : M2 Two.b` (115). -/
def mkMType : Expr := .pi twoT (.pi (.app (.const 112 []) (.bvar 0)) (.app (.const 111 []) (.app (.const 109 []) (.bvar 1))))
def maType : Expr := .app (.const 112 []) (.app (.const 73 [one]) tT)
def mbType : Expr := .app (.const 112 []) (.app (.const 74 [one]) tT)

/-- `Two`, `T` (with its auxiliary recursor `T.rec_1`), the motives and the
minors, as the test exports and converts them from Basalt source
(`NCBase`). -/
def decls : List Decl := NCBase.decls

theorem decls_ok : accepts 1000000 .nil decls = true := by decide

def F : Nat := 1000000

/-- The environment replay builds. -/
def env : Env := Option.getD (checkDecls F .nil decls) .nil

theorem decls_replay : Replays .nil decls env := checkDecls_valid decls_ok

/-! ## Reading the environment -/

def findTV (e : Env) (c L : Nat) (T : Expr) : Bool :=
  match Env.find e c with
  | .some ci => Nat.beq ci.lparams L && Expr.beq ci.type T
  | .none => false

theorem findTV_sound {e : Env} {c L : Nat} {T : Expr} (h : findTV e c L T = true) :
    ∃ ci, Env.find e c = .some ci ∧ ci.lparams = L ∧ ci.type = T := by
  unfold findTV at h
  cases hf : Env.find e c with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    obtain ⟨h1, h2⟩ := band_true h
    exact ⟨ci, rfl, Nat.eq_of_beq_eq_true _ _ h1, Expr.beq_eq _ _ h2⟩

def findVal (e : Env) (c L : Nat) (v : Expr) : Bool :=
  match Env.find e c with
  | .some ci =>
    Nat.beq ci.lparams L &&
      (match ci.value with
       | .some w => Expr.beq w v
       | .none => false)
  | .none => false

theorem findVal_sound {e : Env} {c L : Nat} {v : Expr} (h : findVal e c L v = true) :
    ∃ ci, Env.find e c = .some ci ∧ ci.lparams = L ∧ ci.value = .some v := by
  unfold findVal at h
  cases hf : Env.find e c with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    obtain ⟨h1, h2⟩ := band_true h
    cases hv : ci.value with
    | none => rw [hv] at h2; cases h2
    | some w =>
      rw [hv] at h2
      rw [Expr.beq_eq w v h2] at hv
      exact ⟨ci, rfl, Nat.eq_of_beq_eq_true _ _ h1, hv⟩

def findNone (e : Env) (c : Nat) : Bool :=
  match Env.find e c with
  | .some _ => false
  | .none => true

theorem findNone_sound {e : Env} {c : Nat} (h : findNone e c = true) : Env.find e c = .none := by
  unfold findNone at h
  cases hf : Env.find e c with
  | none => rfl
  | some ci => rw [hf] at h; cases h

/-- A recursor with the given counts, `prop = true` (its iota is typed),
and a rule for `k` with `cnp` parameters, `cnf` fields and right-hand
side `rhs`. -/
def recOKri (np nm nmi ni k cnp cnf : Nat) (rhs : Expr) (ri : RecInfo) : Bool :=
  Nat.beq ri.nparams np && Nat.beq ri.nmotives nm && Nat.beq ri.nminors nmi && Nat.beq ri.nindices ni &&
    ri.prop &&
    (match findRule ri.rules k with
     | .some r => Nat.beq r.nparams cnp && Nat.beq r.nfields cnf && Expr.beq r.rhs rhs
     | .none => false)

def recOKk (np nm nmi ni k cnp cnf : Nat) (rhs : Expr) : ConstKind → Bool
  | .recursor ri => recOKri np nm nmi ni k cnp cnf rhs ri
  | _ => false

/-- A recursor with `L` levels, the given counts, `prop = true`, and a
rule for `k` with `cnp` parameters, `cnf` fields and right-hand side `rhs`. -/
def recOK (e : Env) (c L np nm nmi ni k cnp cnf : Nat) (rhs : Expr) : Bool :=
  match Env.find e c with
  | .some ci => Nat.beq ci.lparams L && recOKk np nm nmi ni k cnp cnf rhs ci.kind
  | .none => false

theorem recOK_sound {e : Env} {c L np nm nmi ni k cnp cnf : Nat} {rhs : Expr}
    (h : recOK e c L np nm nmi ni k cnp cnf rhs = true) :
    ∃ ci ri rule, Env.find e c = .some ci ∧ ci.kind = .recursor ri ∧ ci.lparams = L ∧
      ri.nparams = np ∧ ri.nmotives = nm ∧ ri.nminors = nmi ∧ ri.nindices = ni ∧ ri.prop = true ∧
      findRule ri.rules k = .some rule ∧ rule.nparams = cnp ∧ rule.nfields = cnf ∧ rule.rhs = rhs := by
  unfold recOK at h
  cases hf : Env.find e c with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    obtain ⟨h0, hk0⟩ := band_true h
    cases hk : ci.kind with
    | recursor ri =>
      rw [hk] at hk0
      have hri : recOKri np nm nmi ni k cnp cnf rhs ri = true := hk0
      unfold recOKri at hri
      obtain ⟨h1, h7⟩ := band_true hri
      obtain ⟨h1, h6⟩ := band_true h1
      obtain ⟨h1, h5⟩ := band_true h1
      obtain ⟨h1, h4⟩ := band_true h1
      obtain ⟨h2, h3⟩ := band_true h1
      cases hr : findRule ri.rules k with
      | none => rw [hr] at h7; cases h7
      | some r =>
        rw [hr] at h7
        obtain ⟨g1, g3⟩ := band_true h7
        obtain ⟨g1, g2⟩ := band_true g1
        exact ⟨ci, ri, r, rfl, hk, Nat.eq_of_beq_eq_true _ _ h0, Nat.eq_of_beq_eq_true _ _ h2,
          Nat.eq_of_beq_eq_true _ _ h3, Nat.eq_of_beq_eq_true _ _ h4, Nat.eq_of_beq_eq_true _ _ h5,
          h6, hr, Nat.eq_of_beq_eq_true _ _ g1, Nat.eq_of_beq_eq_true _ _ g2, Expr.beq_eq _ _ g3⟩
    | _ => rw [hk] at hk0; cases hk0

/-! ## `T.rec_1` -/

/-- The binder types of `T.rec_1`'s right-hand sides (motives, the minor
for `T.mk`, the minors for `Two.a`, `Two.b`). -/
def rb1 : Expr := .pi tT (.sort (.param 0))
def rb2 : Expr := .pi twoT (.sort (.param 0))
def rb3 : Expr := .pi twoT (.pi (.app (.bvar 1) (.bvar 0)) (.app (.bvar 3) (.app (.const 109 []) (.bvar 1))))
def rb4 : Expr := .app (.bvar 1) (.app (.const 73 [one]) tT)
def rb5 : Expr := .app (.bvar 2) (.app (.const 74 [one]) tT)
def rhsOf (body : Expr) : Expr := .lam rb1 (.lam rb2 (.lam rb3 (.lam rb4 (.lam rb5 body))))

theorem env_ok :
    (recOK env 77 1 0 2 3 0 73 1 0 (rhsOf (.bvar 1)) && recOK env 77 1 0 2 3 0 74 1 0 (rhsOf (.bvar 0)) &&
      findTV env 40 1 twoType && findTV env 73 1 twoCtorType && findTV env 74 1 twoCtorType &&
      findTV env 111 0 m1Type && findTV env 112 0 m2Type && findTV env 113 0 mkMType &&
      findTV env 114 0 maType && findTV env 115 0 mbType &&
      findVal env 114 0 idProp && findVal env 115 0 falseP && findNone env 116) = true := by
  decide


theorem env_facts :
    recOK env 77 1 0 2 3 0 73 1 0 (rhsOf (.bvar 1)) = true ∧ recOK env 77 1 0 2 3 0 74 1 0 (rhsOf (.bvar 0)) = true ∧
      findTV env 40 1 twoType = true ∧ findTV env 73 1 twoCtorType = true ∧ findTV env 74 1 twoCtorType = true ∧
      findTV env 111 0 m1Type = true ∧ findTV env 112 0 m2Type = true ∧ findTV env 113 0 mkMType = true ∧
      findTV env 114 0 maType = true ∧ findTV env 115 0 mbType = true ∧
      findVal env 114 0 idProp = true ∧ findVal env 115 0 falseP = true ∧ findNone env 116 = true := by
  obtain ⟨h, h13⟩ := band_true env_ok
  obtain ⟨h, h12⟩ := band_true h
  obtain ⟨h, h11⟩ := band_true h
  obtain ⟨h, h10⟩ := band_true h
  obtain ⟨h, h9⟩ := band_true h
  obtain ⟨h, h8⟩ := band_true h
  obtain ⟨h, h7⟩ := band_true h
  obtain ⟨h, h6⟩ := band_true h
  obtain ⟨h, h5⟩ := band_true h
  obtain ⟨h, h4⟩ := band_true h
  obtain ⟨h, h3⟩ := band_true h
  obtain ⟨h1, h2⟩ := band_true h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-! ## The derivation -/

/-- A constant without levels has its declared type. -/
theorem const0 {c : Nat} {T : Expr} (h : findTV env c 0 T = true) :
    HasType env 0 .nil (.const c []) (Expr.instL [] T) := by
  obtain ⟨ci, hf, hl, ht⟩ := findTV_sound h
  have : HasType env 0 .nil (.const c []) (Expr.instL [] ci.type) := HasType.const hf (by rw [hl]; rfl) rfl
  rw [ht] at this
  exact this

/-- A constant with one level, at `Prop`. -/
theorem const1 {c : Nat} {T : Expr} (h : findTV env c 1 T = true) :
    HasType env 0 .nil (.const c [.zero]) (Expr.instL [.zero] T) := by
  obtain ⟨ci, hf, hl, ht⟩ := findTV_sound h
  have : HasType env 0 .nil (.const c [.zero]) (Expr.instL [.zero] ci.type) := HasType.const hf (by rw [hl]; rfl) rfl
  rw [ht] at this
  exact this

theorem IsDefEq.apps_head {e : Env} {U : Nat} {Γ : Ctx} : (xs : List Expr) → (f g : Expr) →
    IsDefEq e U Γ f g → IsDefEq e U Γ (Expr.apps f xs) (Expr.apps g xs) := by
  intro xs
  induction xs with
  | nil => intro f g h; exact h
  | cons x xs ih => intro f g h; exact ih (.app f x) (.app g x) (IsDefEq.app h (IsDefEq.refl x))

def cM1 : Expr := .const 111 []
def cM2 : Expr := .const 112 []
def cMK : Expr := .const 113 []
def cMA : Expr := .const 114 []
def cMB : Expr := .const 115 []
def args : List Expr := [cM1, cM2, cMK, cMA, cMB]

/-- `∀ p : Prop, p` is a proposition. -/
theorem falseP_prop : HasType env 0 .nil falseP (.sort .zero) := by
  have h1 : HasType env 0 .nil (.sort .zero) (.sort one) := HasType.sort rfl
  have h2 : HasType env 0 [LocalDecl.mk (.sort .zero) .none] (.bvar 0) (.sort .zero) := HasType.bvar rfl
  exact HasType.conv (HasType.pi h1 h2) (IsDefEq.sort (fun _ => rfl))

/-- `Two.{0} (∀ p, p)` is a proposition with the two proofs `Two.a`, `Two.b`. -/
def twoP : Expr := .app (.const 40 [.zero]) falseP
def majA : Expr := .app (.const 73 [.zero]) falseP
def majB : Expr := .app (.const 74 [.zero]) falseP

theorem twoP_prop : HasType env 0 .nil twoP (.sort .zero) := by
  obtain ⟨_, _, h40, _⟩ := env_facts
  exact HasType.app (const1 h40) falseP_prop

theorem majA_ty : HasType env 0 .nil majA twoP := by
  obtain ⟨_, _, _, h73, _⟩ := env_facts
  exact HasType.app (const1 h73) falseP_prop

theorem majB_ty : HasType env 0 .nil majB twoP := by
  obtain ⟨_, _, _, _, h74, _⟩ := env_facts
  exact HasType.app (const1 h74) falseP_prop

theorem majA_majB : IsDefEq env 0 .nil majA majB := IsDefEq.proofIrrel twoP_prop majA_ty majB_ty

/-- `T.rec_1.{1} M1 M2 MK MA MB` applied to `Two.a`, `Two.b`. -/
def redex (maj : Expr) : Expr := .app (Expr.apps (.const 77 [one]) args) maj

/-- `T.rec_1`'s flag is set: its iota is typed. -/
theorem rec1_prop : ∃ ci ri, Env.find env 77 = .some ci ∧ ci.kind = .recursor ri ∧ ri.prop = true := by
  obtain ⟨hA, _⟩ := env_facts
  obtain ⟨ci, ri, _, hf, hk, _, _, _, _, _, hp, _⟩ := recOK_sound hA
  exact ⟨ci, ri, hf, hk, hp⟩

/-- Iota for `T.rec_1`, now typed: the major premise is a constructor of
`Two` with one argument, at any level, and the redex must have a type. -/
theorem iota_rec1 {k : Nat} {body T : Expr} (h : recOK env 77 1 0 2 3 0 k 1 0 (rhsOf body) = true)
    (ht : HasType env 0 .nil (redex (.app (.const k [.zero]) falseP)) T) :
    IsDefEq env 0 .nil (redex (.app (.const k [.zero]) falseP)) (Expr.apps (Expr.instL [one] (rhsOf body)) args) := by
  obtain ⟨ci, ri, rule, hf, hk, hl, h1, h2, h3, h4, _, hr, g1, g2, g3⟩ := recOK_sound h
  have hiota := IsDefEq.iota (env := env) (U := 0) (Γ := .nil) (ls := [one]) (ls' := [.zero]) (args := args)
    (cargs := [falseP]) (T := T) hf hk (by rw [hl]; rfl) (by rw [h1, h2, h3, h4]; rfl) hr
    (by rw [g1, g2]; rfl) (fun _ => ht)
  have ea : iotaArgs ri rule.nparams args [falseP] = args := by
    show ltake (ri.nparams + ri.nmotives + ri.nminors) args ++ ldrop rule.nparams [falseP] = args
    rw [h1, h2, h3, g1]
    rfl
  rw [ea, g3] at hiota
  exact hiota

/-- The instantiated right-hand sides, after each typed beta step. -/
def rb3' : Expr := .pi twoT (.pi (.app (.bvar 1) (.bvar 0)) (.app cM1 (.app (.const 109 []) (.bvar 1))))

theorem rhsA_beta : IsDefEq env 0 .nil (Expr.apps (Expr.instL [one] (rhsOf (.bvar 1))) args) cMA := by
  obtain ⟨_, _, _, _, _, h111, h112, h113, h114, h115, _⟩ := env_facts
  have hM1 : HasType env 0 .nil cM1 m1Type := const0 h111
  have hM2 : HasType env 0 .nil cM2 m2Type := const0 h112
  have hMK : HasType env 0 .nil cMK mkMType := const0 h113
  have hMA : HasType env 0 .nil cMA maType := const0 h114
  have hMB : HasType env 0 .nil cMB mbType := const0 h115
  have s1 : IsDefEq env 0 .nil (.app (Expr.instL [one] (rhsOf (.bvar 1))) cM1)
      (.lam m2Type (.lam rb3' (.lam rb4 (.lam rb5 (.bvar 1))))) :=
    @IsDefEq.beta env 0 .nil m1Type (.lam m2Type (.lam rb3 (.lam rb4 (.lam rb5 (.bvar 1))))) cM1 hM1
  have s2 : IsDefEq env 0 .nil (.app (.lam m2Type (.lam rb3' (.lam rb4 (.lam rb5 (.bvar 1))))) cM2)
      (.lam mkMType (.lam maType (.lam mbType (.bvar 1)))) :=
    @IsDefEq.beta env 0 .nil m2Type (.lam rb3' (.lam rb4 (.lam rb5 (.bvar 1)))) cM2 hM2
  have s3 : IsDefEq env 0 .nil (.app (.lam mkMType (.lam maType (.lam mbType (.bvar 1)))) cMK)
      (.lam maType (.lam mbType (.bvar 1))) :=
    @IsDefEq.beta env 0 .nil mkMType (.lam maType (.lam mbType (.bvar 1))) cMK hMK
  have s4 : IsDefEq env 0 .nil (.app (.lam maType (.lam mbType (.bvar 1))) cMA) (.lam mbType cMA) :=
    @IsDefEq.beta env 0 .nil maType (.lam mbType (.bvar 1)) cMA hMA
  have s5 : IsDefEq env 0 .nil (.app (.lam mbType cMA) cMB) cMA :=
    @IsDefEq.beta env 0 .nil mbType cMA cMB hMB
  exact IsDefEq.trans (IsDefEq.apps_head [cM2, cMK, cMA, cMB] _ _ s1)
    (IsDefEq.trans (IsDefEq.apps_head [cMK, cMA, cMB] _ _ s2)
      (IsDefEq.trans (IsDefEq.apps_head [cMA, cMB] _ _ s3)
        (IsDefEq.trans (IsDefEq.apps_head [cMB] _ _ s4) s5)))

theorem rhsB_beta : IsDefEq env 0 .nil (Expr.apps (Expr.instL [one] (rhsOf (.bvar 0))) args) cMB := by
  obtain ⟨_, _, _, _, _, h111, h112, h113, h114, h115, _⟩ := env_facts
  have hM1 : HasType env 0 .nil cM1 m1Type := const0 h111
  have hM2 : HasType env 0 .nil cM2 m2Type := const0 h112
  have hMK : HasType env 0 .nil cMK mkMType := const0 h113
  have hMA : HasType env 0 .nil cMA maType := const0 h114
  have hMB : HasType env 0 .nil cMB mbType := const0 h115
  have s1 : IsDefEq env 0 .nil (.app (Expr.instL [one] (rhsOf (.bvar 0))) cM1)
      (.lam m2Type (.lam rb3' (.lam rb4 (.lam rb5 (.bvar 0))))) :=
    @IsDefEq.beta env 0 .nil m1Type (.lam m2Type (.lam rb3 (.lam rb4 (.lam rb5 (.bvar 0))))) cM1 hM1
  have s2 : IsDefEq env 0 .nil (.app (.lam m2Type (.lam rb3' (.lam rb4 (.lam rb5 (.bvar 0))))) cM2)
      (.lam mkMType (.lam maType (.lam mbType (.bvar 0)))) :=
    @IsDefEq.beta env 0 .nil m2Type (.lam rb3' (.lam rb4 (.lam rb5 (.bvar 0)))) cM2 hM2
  have s3 : IsDefEq env 0 .nil (.app (.lam mkMType (.lam maType (.lam mbType (.bvar 0)))) cMK)
      (.lam maType (.lam mbType (.bvar 0))) :=
    @IsDefEq.beta env 0 .nil mkMType (.lam maType (.lam mbType (.bvar 0))) cMK hMK
  have s4 : IsDefEq env 0 .nil (.app (.lam maType (.lam mbType (.bvar 0))) cMA) (.lam mbType (.bvar 0)) :=
    @IsDefEq.beta env 0 .nil maType (.lam mbType (.bvar 0)) cMA hMA
  have s5 : IsDefEq env 0 .nil (.app (.lam mbType (.bvar 0)) cMB) cMB :=
    @IsDefEq.beta env 0 .nil mbType (.bvar 0) cMB hMB
  exact IsDefEq.trans (IsDefEq.apps_head [cM2, cMK, cMA, cMB] _ _ s1)
    (IsDefEq.trans (IsDefEq.apps_head [cMK, cMA, cMB] _ _ s2)
      (IsDefEq.trans (IsDefEq.apps_head [cMA, cMB] _ _ s3)
        (IsDefEq.trans (IsDefEq.apps_head [cMB] _ _ s4) s5)))

/-- The attack with typed iota: proof irrelevance equates `Two.a.{0} P`
and `Two.b.{0} P`, congruence puts them under `T.rec_1`, and iota and
typed beta compute each side to its minor, but only for redexes that have
types. -/
theorem minors_eq_typed {TA TB : Expr} (hA : HasType env 0 .nil (redex majA) TA)
    (hB : HasType env 0 .nil (redex majB) TB) : IsDefEq env 0 .nil cMA cMB := by
  obtain ⟨eA, eB, _⟩ := env_facts
  have c : IsDefEq env 0 .nil (redex majA) (redex majB) := IsDefEq.app (IsDefEq.refl _) majA_majB
  exact IsDefEq.trans (IsDefEq.symm (IsDefEq.trans (iota_rec1 eA hA) rhsA_beta))
    (IsDefEq.trans c (IsDefEq.trans (iota_rec1 eB hB) rhsB_beta))

/-! ## The redexes have no type, given injectivity

`T.rec_1`'s major premise has type `Two.{1} T`, and `Two.a.{0} P`,
`Two.b.{0} P` have type `Two.{0} P`. Inverting a typing of either redex
against `T.rec_1`'s telescope (Π-injectivity and uniqueness of types at
each argument) gives `Two.{0} P ≡ Two.{1} T`, which spine injectivity
refutes (`0 ≉ 1`). So, given `InjWF` (open for the full judgment), the
hypotheses of `minors_eq_typed` and `replays_bad_typed` never hold. -/

/-- `T.rec_1 : Π (m1 : T → Sort u) (m2 : Two.{1} T → Sort u) MK MA MB (t : Two.{1} T), m2 t`. -/
def recType1 : Expr := .pi rb1 (.pi rb2 (.pi rb3 (.pi rb4 (.pi rb5 (.pi twoT (.app (.bvar 4) (.bvar 0)))))))

/-- An inductive type with no value. -/
def indNoVal (e : Env) (c : Nat) : Bool :=
  match Env.find e c with
  | .some ci =>
    (match ci.value with
     | .some _ => false
     | .none =>
       (match ci.kind with
        | .induct _ _ _ _ _ _ => true
        | _ => false))
  | .none => false

theorem indNoVal_sound {e : Env} {c : Nat} (hq : c ≠ WK.quotLift ∧ c ≠ WK.quotInd) (h : indNoVal e c = true) :
    Inert e c ∧ IndHead e c := by
  unfold indNoVal at h
  cases hf : Env.find e c with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    dsimp only at h
    cases hv : ci.value with
    | some _ => rw [hv] at h; cases h
    | none =>
      rw [hv] at h
      cases hk : ci.kind with
      | induct np ni all cs r p =>
        refine ⟨⟨fun ci' hf' => ?_, fun _ => hq⟩, ⟨ci, np, ni, all, cs, r, p, hf, hk⟩⟩
        rw [hf] at hf'
        cases hf'
        exact ⟨hv, fun ri e => by rw [hk] at e; cases e⟩
      | _ => rw [hk] at h; cases h

theorem env_rec1 : (findTV env 77 1 recType1 && indNoVal env 40) = true := by decide

/-- Inverting an application spine against a telescope that is a
Π-type at each argument (`HasType.inv_spine_gen` without its condition on
the telescope's end, which a recursor's type does not meet). -/
theorem inv_spine_pis {e : Env} {U : Nat} (hc : Env.Closed e) (hI : InjWF e U) (hsh : Env.StructShape e)
    {Γ : Ctx} (hΓ : CtxWF e U Γ) {Z : Expr} {ls : List Level} :
    ∀ (rest pre : List Expr) (f T : Expr),
    (∀ (n : Nat), n < List.length pre + List.length rest → Expr.isPi (Expr.telDrop n Z) = true) →
    HasType e U Γ f (Expr.instSeqAt 0 pre (Expr.instL ls (Expr.telDrop (List.length pre) Z))) →
    HasType e U Γ (Expr.apps f rest) T →
    ∀ (k : Nat) (x : Expr), List.get? rest k = .some x → ∃ (A B : Expr),
      Expr.telDrop (List.length pre + k) Z = .pi A B ∧
      HasType e U Γ x (Expr.instSeqAt 0 (pre ++ ltake k rest) (Expr.instL ls A)) := by
  intro rest
  induction rest with
  | nil => intro pre f T _ _ _ k x hk; cases hk
  | cons x rest ih =>
    intro pre f T hZ hf h
    obtain ⟨T1, h1⟩ := HasType.inv_head rest (.app f x) T h
    obtain ⟨A1, B1, hf1, hx1, _⟩ := HasType.inv_app h1
    have u := HasType.unique hc hI hsh hΓ hf hf1
    have hp := hZ (List.length pre) (by
      show List.length pre < List.length pre + (List.length rest + 1)
      omega)
    cases hT : Expr.telDrop (List.length pre) Z with
    | pi DA DB =>
      rw [hT, pj_instSeqAt_pi0] at u
      rw [hT, pj_instSeqAt_pi0] at hf
      obtain ⟨hA, _⟩ := hI.pi Γ hΓ _ _ _ _ u
      have hx : HasType e U Γ x (Expr.instSeqAt 0 pre (Expr.instL ls DA)) := HasType.conv hx1 (IsDefEq.symm hA)
      have happ := HasType.app hf hx
      have e1 : List.length (pre ++ .cons x .nil) = List.length pre + 1 := by rw [List.length_append]; rfl
      have hf' : HasType e U Γ (.app f x)
          (Expr.instSeqAt 0 (pre ++ .cons x .nil) (Expr.instL ls (Expr.telDrop (List.length (pre ++ .cons x .nil)) Z))) := by
        rw [e1, pj_telDrop_succ hT, Expr.instSeqAt_append]
        exact happ
      have hZ' : ∀ (n : Nat), n < List.length (pre ++ .cons x .nil) + List.length rest →
          Expr.isPi (Expr.telDrop n Z) = true := by
        intro n hn
        rw [e1] at hn
        exact hZ n (by
          show n < List.length pre + (List.length rest + 1)
          omega)
      have r2 := ih (pre ++ .cons x .nil) (.app f x) T hZ' hf' h
      intro k y hk
      cases k with
      | zero =>
        cases hk
        refine ⟨DA, DB, by rw [Nat.add_zero]; exact hT, ?_⟩
        show HasType e U Γ x (Expr.instSeqAt 0 (pre ++ List.nil) (Expr.instL ls DA))
        rw [List.append_nil]
        exact hx
      | succ k =>
        obtain ⟨A, B, hd, hy⟩ := r2 k y hk
        have e2 : List.length (pre ++ .cons x .nil) + k = List.length pre + (k + 1) := by
          rw [e1]
          omega
        rw [e2] at hd
        rw [List.append_assoc] at hy
        exact ⟨A, B, hd, hy⟩
    | _ => rw [hT] at hp; cases hp

/-- A proof of `Two.{0} P` is not a major premise of `T.rec_1`, given
injectivity: the redex has no type. -/
theorem redex_untyped (hI : InjWF env 0) {maj T : Expr} (hm : HasType env 0 .nil maj twoP)
    (h : HasType env 0 .nil (redex maj) T) : False := by
  obtain ⟨g1, g2⟩ := band_true env_rec1
  obtain ⟨ci, hf, hl, ht⟩ := findTV_sound g1
  have hq : 40 ≠ WK.quotLift ∧ 40 ≠ WK.quotInd := ⟨by decide, by decide⟩
  obtain ⟨i40, d40⟩ := indNoVal_sound hq g2
  have hc : Env.Closed env := Replays.closed_nil decls_replay
  have hsh : Env.StructShape env := Replays.structShape decls_replay
  have h0 : HasType env 0 .nil (.const 77 [one])
      (Expr.instSeqAt 0 .nil (Expr.instL [one] (Expr.telDrop (List.length (List.nil : List Expr)) recType1))) := by
    have := HasType.const (env := env) (U := 0) (Γ := .nil) (ls := [one]) hf (by rw [hl]; rfl) rfl
    rw [ht] at this
    exact this
  have hZ : ∀ (n : Nat), n < List.length (List.nil : List Expr) + List.length [cM1, cM2, cMK, cMA, cMB, maj] →
      Expr.isPi (Expr.telDrop n recType1) = true := by
    intro n hn
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          cases n with
          | zero => rfl
          | succ n =>
            cases n with
            | zero => rfl
            | succ n =>
              cases n with
              | zero => rfl
              | succ n =>
                have hn' : n + 6 < 6 := hn
                exact absurd hn' (by omega)
  have h' : HasType env 0 .nil (Expr.apps (.const 77 [one]) [cM1, cM2, cMK, cMA, cMB, maj]) T := h
  obtain ⟨A, B, hd, hx⟩ :=
    inv_spine_pis hc hI hsh CtxWF.nil [cM1, cM2, cMK, cMA, cMB, maj] .nil (.const 77 [one]) T hZ h0 h' 5 maj rfl
  have e5 : Expr.telDrop (List.length (List.nil : List Expr) + 5) recType1 = .pi twoT (.app (.bvar 4) (.bvar 0)) := rfl
  rw [e5] at hd
  cases hd
  have hx' : HasType env 0 .nil maj twoT := hx
  have u : IsDefEq env 0 .nil (Expr.apps (.const 40 [.zero]) [falseP]) (Expr.apps (.const 40 [one]) [tT]) :=
    HasType.unique hc hI hsh CtxWF.nil hm hx'
  obtain ⟨_, hls, _⟩ := hI.spine .nil CtxWF.nil 40 40 [.zero] [one] [falseP] [tT] i40 i40 d40 d40 u
  cases hls with
  | cons hq0 _ =>
    have h01 : Level.eval (fun _ => 0) Level.zero = Level.eval (fun _ => 0) one := hq0 (fun _ => 0)
    cases h01

/-- The attack is blocked, given injectivity: neither redex has a type. -/
theorem attack_blocked (hI : InjWF env 0) {TA TB : Expr} :
    ¬ HasType env 0 .nil (redex majA) TA ∧ ¬ HasType env 0 .nil (redex majB) TB :=
  ⟨fun h => redex_untyped hI majA_ty h, fun h => redex_untyped hI majB_ty h⟩

/-- `fun (p : Prop) (h : p) => h`. -/
def idProof : Expr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))

theorem Replays.snoc {e e' e'' : Env} {d : Decl} : (ds : List Decl) → Replays e ds e' → DeclOK e' d e'' →
    Replays e (ds ++ [d]) e'' := by
  intro ds
  induction ds generalizing e with
  | nil => intro h hd; cases h; exact Replays.cons hd Replays.nil
  | cons d0 ds ih =>
    intro h hd
    cases h with
    | cons h0 hr => exact Replays.cons h0 (ih hr hd)

/-- The declarations, then `theorem bad : ∀ p : Prop, p := fun p h => h`. -/
def badDecls : List Decl := decls ++ [.thm 116 0 falseP idProof]

/-- Replay accepts `bad` only given types for the two redexes: delta
turns `MA ≡ MB` into `(∀ p : Prop, p → p) ≡ ∀ p : Prop, p`, and
`fun p h => h` then proves `∀ p : Prop, p`. -/
theorem replays_bad_typed {TA TB : Expr} (hA : HasType env 0 .nil (redex majA) TA)
    (hB : HasType env 0 .nil (redex majB) TB) :
    Replays .nil badDecls ((116, ConstInfo.mk 0 falseP (.some idProof) .thm) :: env) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h114, h115, h116⟩ := env_facts
  obtain ⟨ca, fa, la, va⟩ := findVal_sound h114
  obtain ⟨cb, fb, lb, vb⟩ := findVal_sound h115
  have da : IsDefEq env 0 .nil cMA (Expr.instL [] idProp) := IsDefEq.delta fa va (by rw [la]; rfl)
  have db : IsDefEq env 0 .nil cMB (Expr.instL [] falseP) := IsDefEq.delta fb vb (by rw [lb]; rfl)
  have da' : IsDefEq env 0 .nil cMA idProp := da
  have db' : IsDefEq env 0 .nil cMB falseP := db
  have e : IsDefEq env 0 .nil idProp falseP :=
    IsDefEq.trans (IsDefEq.symm da') (IsDefEq.trans (minors_eq_typed hA hB) db')
  have h1 : HasType env 0 .nil (.sort .zero) (.sort one) := HasType.sort rfl
  have h2 : HasType env 0 [LocalDecl.mk (.sort .zero) .none] (.bvar 0) (.sort .zero) := HasType.bvar rfl
  have h3 : HasType env 0 [LocalDecl.mk (.bvar 0) .none, LocalDecl.mk (.sort .zero) .none] (.bvar 0) (.bvar 1) :=
    HasType.bvar rfl
  have h : HasType env 0 .nil idProof idProp := HasType.lam h1 (HasType.lam h2 h3)
  exact Replays.snoc decls decls_replay (DeclOK.thm (findNone_sound h116) falseP_prop (HasType.conv h e))

/-- The reference checker rejects `bad`. -/
theorem checker_rejects_bad : accepts F .nil badDecls = false := by decide

end NestedCollapse

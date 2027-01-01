/-!
# A model of every file of definitions

`defs_model`: every environment that replay builds from definitions,
theorems and opaque constants, without axioms and inductive types, has a
model: each constant stands for the set of its value. With
`Sound.lean`'s `no_false`, no such file proves `∀ p : Prop, p`
(`defs_consistent`), given a `SetTheory`.
-/

import Selfcheck.Model.Sound
import Selfcheck.CtorShape
import Selfcheck.NatSound

namespace Selfcheck.Model

universe u

/-! ## Known terms -/

/-- The bound variables of a term are below `k` and its constants are in
the environment, those that a string literal stands for included. -/
inductive Known (env : Env) : Nat → Expr → Prop where
  | bvar {k i : Nat} : i < k → Known env k (.bvar i)
  | sort {k : Nat} {l : Level} : Known env k (.sort l)
  | const {k c : Nat} {ls : List Level} : (∃ ci, Env.find env c = .some ci) → Known env k (.const c ls)
  | app {k : Nat} {f a : Expr} : Known env k f → Known env k a → Known env k (.app f a)
  | lam {k : Nat} {A b : Expr} : Known env k A → Known env (k + 1) b → Known env k (.lam A b)
  | pi {k : Nat} {A b : Expr} : Known env k A → Known env (k + 1) b → Known env k (.pi A b)
  | letE {k : Nat} {A v b : Expr} : Known env k A → Known env k v → Known env (k + 1) b → Known env k (.letE A v b)
  | lit {k n : Nat} : Known env k (.lit n)
  | str {k : Nat} {s : List Nat} : Known env k (strExpand s) → Known env k (.str s)
  | proj {k s i : Nat} {e : Expr} : Known env k e → Known env k (.proj s i e)

theorem get?_lt {α : Type} : (l : List α) → (k : Nat) → (x : α) → List.get? l k = .some x → k < List.length l := by
  intro l
  induction l with
  | nil => intro k x h; cases k <;> cases h
  | cons a l ih =>
    intro k x h
    cases k with
    | zero => show 0 < List.length l + 1; omega
    | succ k =>
      have h1 := ih k x h
      show k + 1 < List.length l + 1
      omega

theorem known_of {env : Env} {U : Nat} {Γ : Ctx} {e A : Expr} (h : HasType env U Γ e A) : Known env (List.length Γ) e :=
  @HasType.rec env U (fun Γ e _ _ => Known env (List.length Γ) e) (fun _ _ _ _ => True)
    (fun h => .bvar (get?_lt _ _ _ h)) (fun _ => .sort) (fun h _ _ => .const ⟨_, h⟩) (fun _ _ h1 h2 => .app h1 h2)
    (fun _ _ h1 h2 => .lam h1 h2) (fun _ _ h1 h2 => .pi h1 h2) (fun _ _ _ h1 h2 h3 => .letE h1 h2 h3) (fun _ => .lit)
    (fun _ _ _ _ _ _ _ _ h _ _ => .proj h) (fun _ h => .str h) (fun _ _ ih _ => ih)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ => trivial) (fun _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ => trivial) trivial
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ => trivial) (fun _ => trivial) trivial (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) Γ e A h

section
variable {T : SetTheory.{u}}

/-- `C`'s constants, and strings as their expansions. Literals and
projections, which need an inductive type, are `∅`. -/
def base (C : Nat → List Nat → T.V) : Consts T := ⟨C, fun _ => T.empty, fun _ => T.empty, fun _ _ _ => T.empty⟩

def mk (C : Nat → List Nat → T.V) : Consts T :=
  ⟨C, fun _ => T.empty, fun s => interp (base C) (fun _ => 0) (strExpand s) (fun _ => T.empty), fun _ _ _ => T.empty⟩

theorem interp_charList (C : Nat → List Nat → T.V) (σ : Nat → Nat) (s : List Nat) :
    ∀ ρ, interp (base C) (fun _ => 0) (charList s) (fun _ => T.empty) = interp (mk C) σ (charList s) ρ := by
  induction s with
  | nil => intro ρ; rfl
  | cons c cs ih =>
    intro ρ
    exact congrArg (T.app (interp (mk C) σ (.app (.app (.const WK.listCons (.cons .zero .nil)) (.const WK.char .nil)) (charOf c)) ρ))
      (ih ρ)

theorem mk_str (C : Nat → List Nat → T.V) (s : List Nat) (σ : Nat → Nat) (ρ : Nat → T.V) :
    (mk C).str s = interp (mk C) σ (strExpand s) ρ :=
  congrArg (T.app (C WK.stringMk .nil)) (interp_charList C σ s ρ)

/-- The set of a known term depends only on the constants in the
environment and the variables below `k`. -/
theorem interp_known {env : Env} {C C' : Nat → List Nat → T.V} (hC : ∀ c ci, Env.find env c = .some ci → C c = C' c)
    {k : Nat} {e : Expr} (h : Known env k e) :
    ∀ (σ : Nat → Nat) (ρ ρ' : Nat → T.V), (∀ i, i < k → ρ i = ρ' i) → interp (mk C) σ e ρ = interp (mk C') σ e ρ' := by
  have hp : ∀ (k : Nat) (ρ ρ' : Nat → T.V) (x : T.V), (∀ i, i < k → ρ i = ρ' i) → ∀ i, i < k + 1 → push x ρ i = push x ρ' i := by
    intro k ρ ρ' x h i hi
    cases i with
    | zero => rfl
    | succ i => exact h i (by omega)
  induction h with
  | bvar hi => intro σ ρ ρ' h; exact h _ hi
  | sort => intro σ ρ ρ' h; rfl
  | const hc =>
    intro σ ρ ρ' h
    obtain ⟨ci, hci⟩ := hc
    exact congrArg (fun f => f _) (hC _ ci hci)
  | app _ _ ih1 ih2 =>
    intro σ ρ ρ' h
    exact (congrArg (fun x => T.app x _) (ih1 σ ρ ρ' h)).trans (congrArg (T.app _) (ih2 σ ρ ρ' h))
  | lam _ _ ih1 ih2 =>
    intro σ ρ ρ' h
    exact (congrArg (fun x => T.lam x _) (ih1 σ ρ ρ' h)).trans (congrArg (T.lam _) (funext (fun x => ih2 σ _ _ (hp _ _ _ x h))))
  | pi _ _ ih1 ih2 =>
    intro σ ρ ρ' h
    exact (congrArg (fun x => T.pi x _) (ih1 σ ρ ρ' h)).trans (congrArg (T.pi _) (funext (fun x => ih2 σ _ _ (hp _ _ _ x h))))
  | letE _ _ _ _ ih2 ih3 =>
    intro σ ρ ρ' h
    exact ih3 σ _ _ (fun i hi => (congrArg (fun x => push x ρ i) (ih2 σ ρ ρ' h)).trans (hp _ _ _ _ h i hi))
  | lit => intro σ ρ ρ' h; rfl
  | str _ ih =>
    intro σ ρ ρ' h
    exact (mk_str C _ σ ρ).trans ((ih σ ρ ρ' h).trans (mk_str C' _ σ ρ').symm)
  | proj _ _ => intro σ ρ ρ' h; rfl

/-! ## Environments of definitions -/

/-- Not an inductive type, a constructor, a recursor or `Quot`. -/
def plainKind : ConstKind → Prop
  | .ax => True
  | .defn => True
  | .thm => True
  | .opq => True
  | _ => False

/-- Every constant is plain, and its type and value are known. -/
structure PlainEnv (env : Env) : Prop where
  kind : ∀ c ci, Env.find env c = .some ci → plainKind ci.kind
  type : ∀ c ci, Env.find env c = .some ci → Known env 0 ci.type
  value : ∀ c ci v, Env.find env c = .some ci → ci.value = .some v → Known env 0 v

theorem plain_noNat {env : Env} (h : ∀ c ci, Env.find env c = .some ci → plainKind ci.kind) : natStd env = false := by
  cases hn : Env.find env WK.nat with
  | none => unfold natStd; rw [hn]
  | some n =>
    cases hz : Env.find env WK.natZero with
    | none => unfold natStd; rw [hn, hz]
    | some z =>
      cases hs : Env.find env WK.natSucc with
      | none => unfold natStd; rw [hn, hz, hs]
      | some s =>
        have hk := h _ _ hn
        obtain ⟨lp, ty, vl, kd⟩ := n
        unfold natStd
        rw [hn, hz, hs]
        cases kd with
        | induct _ _ _ _ _ _ => exact hk.elim
        | ax => rfl
        | defn => rfl
        | thm => rfl
        | opq => rfl
        | ctor _ _ _ _ => exact hk.elim
        | recursor _ => exact hk.elim
        | quot _ => exact hk.elim

theorem plain_noQuot {env : Env} (h : ∀ c ci, Env.find env c = .some ci → plainKind ci.kind) : quotOn env = false := by
  cases hq : quotOn env with
  | false => rfl
  | true =>
    obtain ⟨ci, hf, hk⟩ := quotOn_find hq
    have hp := h _ _ hf
    rw [hk] at hp
    exact hp.elim

theorem plain_noStruct {env : Env} (h : ∀ c ci, Env.find env c = .some ci → plainKind ci.kind) (S : Nat) :
    Env.structInfo env S = .none := by
  cases hq : Env.structInfo env S with
  | none => rfl
  | some x =>
    obtain ⟨np, c, r⟩ := x
    obtain ⟨ci, _, _, _, hf, hk⟩ := structInfo_find hq
    have hp := h _ _ hf
    rw [hk] at hp
    exact hp.elim

theorem plain_noCtor {env : Env} (h : ∀ c ci, Env.find env c = .some ci → plainKind ci.kind) (c : Nat) :
    Env.ctorOf env c = .none := by
  cases hq : Env.ctorOf env c with
  | none => rfl
  | some x =>
    obtain ⟨I, np, nf⟩ := x
    obtain ⟨ci, _, hf, hk⟩ := ctorOf_kind hq
    have hp := h _ _ hf
    rw [hk] at hp
    exact hp.elim

/-- A new constant `c`, before the others. -/
theorem find_cons (env : Env) (c c' : Nat) (ci : ConstInfo) :
    Env.find (.cons (c, ci) env) c' = if Nat.beq c c' then .some ci else Env.find env c' := rfl

theorem known_mono {env env' : Env} (h : ∀ c ci, Env.find env c = .some ci → ∃ ci', Env.find env' c = .some ci') {k : Nat} {e : Expr}
    (he : Known env k e) : Known env' k e := by
  induction he with
  | bvar hi => exact .bvar hi
  | sort => exact .sort
  | const hc => obtain ⟨ci, hci⟩ := hc; exact .const (h _ ci hci)
  | app _ _ h1 h2 => exact .app h1 h2
  | lam _ _ h1 h2 => exact .lam h1 h2
  | pi _ _ h1 h2 => exact .pi h1 h2
  | letE _ _ _ h1 h2 h3 => exact .letE h1 h2 h3
  | lit => exact .lit
  | str _ h => exact .str h
  | proj _ h => exact .proj h

/-- An environment of definitions with a model. -/
def HasModel (T : SetTheory.{u}) (env : Env) : Prop := PlainEnv env ∧ ∃ C : Nat → List Nat → T.V, EnvOk (mk C) env

theorem model_nil : HasModel T .nil := by
  have hf : ∀ c ci, Env.find .nil c = .some ci → False := fun c ci h => by cases h
  exact ⟨⟨fun c ci h => (hf c ci h).elim, fun c ci h => (hf c ci h).elim, fun c ci v h _ => (hf c ci h).elim⟩, fun _ _ => T.empty,
    ⟨rfl, rfl, fun _ => rfl, fun c ci _ h _ => (hf c ci h).elim, fun _ => rfl, fun c ci _ _ h _ => (hf c ci h).elim,
      fun c ci _ _ _ h _ _ => (hf c ci h).elim, fun s σ ρ => mk_str _ s σ ρ⟩⟩

theorem beq_same (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- A new constant with a value of its type stands for that value. -/
theorem model_cons {env : Env} (h : HasModel T env) {c L : Nat} {A v : Expr} {l : Level} (hc : Env.find env c = .none)
    (hA : HasType env L .nil A (.sort l)) (hv : HasType env L .nil v A) {k : ConstKind} (hk : plainKind k) {o : Option Expr}
    (ho : ∀ w, o = .some w → w = v) : HasModel T (.cons (c, ConstInfo.mk L A o k) env) := by
  obtain ⟨hp, C, ok⟩ := h
  have old : ∀ {c' ci}, Env.find env c' = .some ci → Env.find (.cons (c, ConstInfo.mk L A o k) env) c' = .some ci := by
    intro c' ci h'
    rw [find_cons]
    cases hb : Nat.beq c c' with
    | false => exact h'
    | true =>
      rw [← Nat.eq_of_beq_eq_true _ _ hb, hc] at h'
      cases h'
  have split : ∀ {c' ci}, Env.find (.cons (c, ConstInfo.mk L A o k) env) c' = .some ci →
      (c' = c ∧ ci = ConstInfo.mk L A o k) ∨ (c' ≠ c ∧ Env.find env c' = .some ci) := by
    intro c' ci h'
    rw [find_cons] at h'
    cases hb : Nat.beq c c' with
    | true =>
      rw [hb] at h'
      exact Or.inl ⟨(Nat.eq_of_beq_eq_true _ _ hb).symm, (Option.some.inj h').symm⟩
    | false =>
      rw [hb] at h'
      refine Or.inr ⟨fun e => ?_, h'⟩
      rw [e, beq_same c] at hb
      cases hb
  have kA : Known env 0 A := known_of hA
  have kv : Known env 0 v := known_of hv
  have mono : ∀ {j e}, Known env j e → Known (.cons (c, ConstInfo.mk L A o k) env) j e := fun h => known_mono (fun _ ci h => ⟨ci, old h⟩) h
  have hkind : ∀ c' ci, Env.find (.cons (c, ConstInfo.mk L A o k) env) c' = .some ci → plainKind ci.kind := by
    intro c' ci h'
    rcases split h' with ⟨_, e⟩ | ⟨_, h2⟩
    · rw [e]; exact hk
    · exact hp.kind _ _ h2
  let C' : Nat → List Nat → T.V := fun c' ls => if c' = c then interp (mk C) (lv ls) v (fun _ => T.empty) else C c' ls
  have new : ∀ ls, C' c ls = interp (mk C) (lv ls) v (fun _ => T.empty) := fun ls => if_pos rfl
  have same : ∀ c' ci, Env.find env c' = .some ci → C c' = C' c' := by
    intro c' ci h'
    funext ls
    refine (if_neg (fun e => ?_)).symm
    rw [e, hc] at h'
    cases h'
  have eqv : ∀ {e}, Known env 0 e → ∀ σ ρ ρ', interp (mk C) σ e ρ = interp (mk C') σ e ρ' :=
    fun h σ ρ ρ' => interp_known same h σ ρ ρ' (fun i hi => absurd hi (Nat.not_succ_le_zero i))
  refine ⟨⟨hkind, fun c' ci h' => ?_, fun c' ci w h' hw => ?_⟩, C', ⟨plain_noNat hkind, plain_noQuot hkind, plain_noStruct hkind,
    fun c' ci ri h' e => ?_, plain_noCtor hkind, fun c' ci ls ρ h' hl => ?_, fun c' ci w ls ρ h' hw hl => ?_, mk_str C'⟩⟩
  · rcases split h' with ⟨_, e⟩ | ⟨_, h2⟩
    · rw [e]; exact mono kA
    · exact mono (hp.type _ _ h2)
  · rcases split h' with ⟨_, e⟩ | ⟨_, h2⟩
    · rw [e] at hw
      rw [ho w hw]
      exact mono kv
    · exact mono (hp.value _ _ _ h2 hw)
  · have h2 := hkind _ _ h'
    rw [e] at h2
    exact h2.elim
  · rcases split h' with ⟨ec, e⟩ | ⟨_, h2⟩
    · rw [e, ec]
      show T.mem (C' c ls) (interp (mk C') (lv ls) A ρ)
      rw [new, ← eqv kA (lv ls) (fun _ => T.empty) ρ]
      exact interp_sound ok hv _ _ (sat_nil _ _)
    · show T.mem (C' c' ls) _
      rw [← same _ _ h2, ← eqv (hp.type _ _ h2) (lv ls) ρ ρ]
      exact ok.typ _ _ _ _ h2 hl
  · rcases split h' with ⟨ec, e⟩ | ⟨_, h2⟩
    · rw [e] at hw
      rw [ho w hw, ec]
      show C' c ls = _
      rw [new]
      exact eqv kv _ _ _
    · show C' c' ls = _
      rw [← same _ _ h2, ← eqv (hp.value _ _ _ h2 hw) (lv ls) ρ ρ]
      exact ok.val _ _ _ _ _ h2 hw hl

/-- A definition, a theorem or an opaque constant. -/
def isDef : Decl → Prop
  | .defn _ _ _ _ => True
  | .thm _ _ _ _ => True
  | .opq _ _ _ _ => True
  | _ => False

theorem model_decl {env env' : Env} {d : Decl} (h : DeclOK env d env') (hd : isDef d) (hm : HasModel T env) : HasModel T env' := by
  cases h with
  | ax _ _ => exact hd.elim
  | defn hc hA hv => exact model_cons hm hc hA hv trivial (fun w e => (Option.some.inj e).symm)
  | thm hc hA hv => exact model_cons hm hc hA hv trivial (fun w e => (Option.some.inj e).symm)
  | opq hc hA hv => exact model_cons hm hc hA hv trivial (fun w e => by cases e)
  | ind _ => exact hd.elim
  | nindMutual _ _ _ => exact hd.elim
  | nind _ => exact hd.elim
  | quot _ => exact hd.elim

/-- **Every file of definitions has a model.** -/
theorem defs_model {env env' : Env} {ds : List Decl} (h : Replays env ds env') (hm : HasModel T env)
    (hd : ∀ i d, List.get? ds i = .some d → isDef d) : HasModel T env' := by
  induction h with
  | nil => exact hm
  | cons h1 _ ih => exact ih (model_decl h1 (hd 0 _ rfl) hm) (fun i d hi => hd (i + 1) d hi)

/-- **Consistency of stage M1**: given a set theory, no file of
definitions, theorems and opaque constants proves `∀ p : Prop, p`. -/
theorem defs_consistent (T : SetTheory.{u}) {env : Env} {ds : List Decl} (h : Replays .nil ds env)
    (hd : ∀ i d, List.get? ds i = .some d → isDef d) {U : Nat} {e : Expr} (he : HasType env U .nil e falseE) : False := by
  obtain ⟨_, C, ok⟩ := defs_model (T := T) h model_nil hd
  exact no_false ok he

end

end Selfcheck.Model

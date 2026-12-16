/-!
# Classical logic

`import Classical` adds Lean's axiom of choice,
`Classical.choice : Nonempty α → α`, and what Lean's core library derives
from it: the law of excluded middle `Classical.em` (Diaconescu's theorem,
from `choice`, `propext` and `funext`), `Classical.propDecidable` (every
proposition is decidable: a `scoped` instance of low priority, active after
`open Classical`), `Classical.byCases`, `Classical.byContradiction`,
`Classical.not_not` and the choice functions `Classical.choose` and
`Classical.epsilon`.

This is the only module of the standard library with an axiom beyond the
Prelude's `propext` and `Quot.sound`: files that do not import it depend
on those two only, and `basalt-replay` lists `Classical.choice` exactly
for the exports that include this module. With it imported, `by_cases`
and `by_contra` work on propositions without a `Decidable` instance, as in
Lean.
-/

universe u v

axiom Classical.choice {α : Sort u} : Nonempty α → α

namespace Classical

/-- An element satisfying `p`, with its proof, from `∃ x, p x`. -/
noncomputable def indefiniteDescription {α : Sort u} (p : α → Prop) (h : ∃ x, p x) : {x // p x} :=
  choice (match h with
    | ⟨x, px⟩ => ⟨⟨x, px⟩⟩)

/-- An element satisfying `p`, from `∃ x, p x`. -/
noncomputable def choose {α : Sort u} {p : α → Prop} (h : ∃ x, p x) : α :=
  (indefiniteDescription p h).val

theorem choose_spec {α : Sort u} {p : α → Prop} (h : ∃ x, p x) : p (choose h) :=
  (indefiniteDescription p h).property

/-- Choices from equal predicates are equal (the core of Diaconescu's
theorem): `choose` depends only on the predicate. -/
theorem choose_congr {α : Sort u} {p q : α → Prop} (e : p = q) :
    ∀ (hp : ∃ x, p x) (hq : ∃ x, q x), choose hp = choose hq :=
  Eq.rec (motive := fun q _ => ∀ (hp : ∃ x, p x) (hq : ∃ x, q x), choose hp = choose hq)
    (fun _ _ => rfl) e

/-- The law of excluded middle (Diaconescu's theorem). -/
theorem em (p : Prop) : p ∨ ¬p :=
  have exU : ∃ x : Prop, x = True ∨ p := ⟨True, Or.inl rfl⟩
  have exV : ∃ x : Prop, x = False ∨ p := ⟨False, Or.inl rfl⟩
  have u_def : choose exU = True ∨ p := choose_spec exU
  have v_def : choose exV = False ∨ p := choose_spec exV
  have not_uv_or_p : choose exU ≠ choose exV ∨ p :=
    Or.elim u_def
      (fun hut => Or.elim v_def
        (fun hvf => Or.inl (fun e => Eq.mp (Eq.trans (Eq.symm hut) (Eq.trans e hvf)) True.intro))
        Or.inr)
      Or.inr
  have p_implies_uv : p → choose exU = choose exV := fun hp =>
    have hpred : (fun x : Prop => x = True ∨ p) = (fun x : Prop => x = False ∨ p) :=
      funext (fun _ => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩)
    choose_congr hpred exU exV
  Or.elim not_uv_or_p (fun hne => Or.inr (fun hp => hne (p_implies_uv hp))) Or.inl

theorem exists_true_of_nonempty {α : Sort u} (h : Nonempty α) : ∃ _ : α, True :=
  match h with
  | ⟨x⟩ => ⟨x, True.intro⟩

noncomputable def inhabited_of_nonempty {α : Sort u} (h : Nonempty α) : Inhabited α :=
  ⟨choice h⟩

noncomputable def inhabited_of_exists {α : Sort u} {p : α → Prop} (h : ∃ x, p x) : Inhabited α :=
  inhabited_of_nonempty (match h with
    | ⟨w, _⟩ => ⟨w⟩)

/-- Every proposition is decidable (classically). A low-priority `scoped`
instance, as in Lean: active after `open Classical`, and tried after the
other instances. -/
noncomputable scoped instance (priority := low) propDecidable (a : Prop) : Decidable a :=
  choice (Or.elim (em a) (fun h => ⟨Decidable.isTrue h⟩) (fun h => ⟨Decidable.isFalse h⟩))

noncomputable def decidableInhabited (a : Prop) : Inhabited (Decidable a) :=
  ⟨propDecidable a⟩

noncomputable def typeDecidableEq (α : Sort u) : DecidableEq α :=
  fun a b => propDecidable (a = b)

noncomputable def typeDecidable (α : Sort u) : PSum α (α → False) :=
  match propDecidable (Nonempty α) with
  | Decidable.isTrue hp => PSum.inl (@Inhabited.default _ (inhabited_of_nonempty hp))
  | Decidable.isFalse hn => PSum.inr (fun a => hn ⟨a⟩)

noncomputable def strongIndefiniteDescription {α : Sort u} (p : α → Prop) (h : Nonempty α) :
    {x : α // (∃ y : α, p y) → p x} :=
  match propDecidable (∃ x : α, p x) with
  | Decidable.isTrue hp => ⟨choose hp, fun _ => choose_spec hp⟩
  | Decidable.isFalse hn => ⟨choice h, fun he => absurd he hn⟩

/-- Hilbert's epsilon: an element satisfying `p` if there is one. -/
noncomputable def epsilon {α : Sort u} [h : Nonempty α] (p : α → Prop) : α :=
  (strongIndefiniteDescription p h).val

theorem epsilon_spec_aux {α : Sort u} (h : Nonempty α) (p : α → Prop) : (∃ y, p y) → p (@epsilon α h p) :=
  (strongIndefiniteDescription p h).property

theorem epsilon_spec {α : Sort u} {p : α → Prop} (hex : ∃ y, p y) : p (@epsilon α (match hex with
    | ⟨x, _⟩ => ⟨x⟩) p) :=
  epsilon_spec_aux _ p hex

theorem epsilon_singleton {α : Sort u} (x : α) : @epsilon α ⟨x⟩ (fun y => y = x) = x :=
  @epsilon_spec α (fun y => y = x) ⟨x, rfl⟩

/-- The axiom of choice, in its functional form. -/
theorem axiomOfChoice {α : Sort u} {β : α → Sort v} {r : (x : α) → β x → Prop} (h : ∀ x, ∃ y, r x y) :
    ∃ (f : (x : α) → β x), ∀ x, r x (f x) :=
  ⟨fun x => choose (h x), fun x => choose_spec (h x)⟩

theorem skolem {α : Sort u} {b : α → Sort v} {p : (x : α) → b x → Prop} :
    (∀ x, ∃ y, p x y) ↔ ∃ (f : (x : α) → b x), ∀ x, p x (f x) :=
  ⟨axiomOfChoice, fun ⟨f, hw⟩ x => ⟨f x, hw x⟩⟩

theorem propComplete (a : Prop) : a = True ∨ a = False :=
  Or.elim (em a) (fun t => Or.inl (eq_true t)) (fun f => Or.inr (eq_false f))

/-- Case analysis on any proposition. -/
theorem byCases {p q : Prop} (hpq : p → q) (hnpq : ¬p → q) : q :=
  Or.elim (em p) hpq hnpq

/-- Proof by contradiction. -/
theorem byContradiction {p : Prop} (h : ¬p → False) : p :=
  Or.elim (em p) (fun hp => hp) (fun hn => False.elim (h hn))

theorem not_not {a : Prop} : ¬¬a ↔ a :=
  ⟨fun h => byContradiction h, fun h hn => hn h⟩

theorem of_not_not {a : Prop} : ¬¬a → a := not_not.mp

theorem not_forall {α : Sort u} {p : α → Prop} : (¬∀ x, p x) ↔ ∃ x, ¬p x :=
  ⟨fun h => byContradiction (fun hne => h (fun x => byContradiction (fun hpx => hne ⟨x, hpx⟩))),
   fun ⟨x, hx⟩ h => hx (h x)⟩

theorem not_and_iff_or_not_not {a b : Prop} : ¬(a ∧ b) ↔ ¬a ∨ ¬b :=
  ⟨fun h => Or.elim (em a) (fun ha => Or.inr (fun hb => h ⟨ha, hb⟩)) Or.inl,
   fun h hab => Or.elim h (fun hna => hna hab.1) (fun hnb => hnb hab.2)⟩

theorem not_imp_iff_and_not {a b : Prop} : ¬(a → b) ↔ a ∧ ¬b :=
  ⟨fun h => ⟨byContradiction (fun hna => h (fun ha => absurd ha hna)), fun hb => h (fun _ => hb)⟩,
   fun ⟨ha, hnb⟩ h => hnb (h ha)⟩

theorem or_iff_not_imp_left {a b : Prop} : a ∨ b ↔ (¬a → b) :=
  ⟨fun h hna => Or.elim h (fun ha => absurd ha hna) (fun hb => hb),
   fun h => Or.elim (em a) Or.inl (fun hna => Or.inr (h hna))⟩

theorem or_iff_not_imp_right {a b : Prop} : a ∨ b ↔ (¬b → a) :=
  ⟨fun h hnb => Or.elim h (fun ha => ha) (fun hb => absurd hb hnb),
   fun h => Or.elim (em b) Or.inr (fun hnb => Or.inl (h hnb))⟩

end Classical

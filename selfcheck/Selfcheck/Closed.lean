/-!
# Replayed environments are closed

`Env.Closed env` (`Weakening.lean`) is the hypothesis of weakening,
substitution and context conversion: every constant's type, value and
iota right-hand sides are closed terms. This file discharges it for every
environment built by replay (`Replays.closed`):

* a term typed in `Γ` has no loose bound variable `≥ |Γ|`
  (`HasType.closed`), so `AX`/`DEF`/`THM`/`OPQ` add closed constants;
* an inductive block's types, constructors and recursor types are typed in
  the empty context; an iota rule's right-hand side
  `fun prefix fields => body` is closed because its body is typed under
  the prefix and the fields (`GenOK.rules`), the prefix is the recursor
  type's telescope, and the fields are the constructor type's
  (`IndOK.closed`);
* restoration (nested blocks) keeps terms closed once the templates of the
  auxiliary types are closed below the block's parameters
  (`restore_closed`), and they are: each auxiliary type records
  `fun params => J Ds` (`AuxD.closed`), which is typed in the empty
  context (`NestedGenOK.occs`), and the elimination builds it from exactly
  the block's parameter binders (`elimNested_auxOK`).
-/

import Selfcheck.Metatheory

namespace Selfcheck

/-! ## Lists -/

theorem get?_some_lt {α : Type} : (l : List α) → (i : Nat) → (x : α) → List.get? l i = .some x →
    i < List.length l := by
  intro l
  induction l with
  | nil => intro i x h; cases h
  | cons y ys ih =>
    intro i x h
    cases i with
    | zero => show 0 < List.length ys + 1; omega
    | succ i =>
      have := ih i x h
      show i + 1 < List.length ys + 1
      omega

theorem get?_append_left {α : Type} : (xs ys : List α) → (i : Nat) → (x : α) → List.get? xs i = .some x →
    List.get? (xs ++ ys) i = .some x := by
  intro xs
  induction xs with
  | nil => intro ys i x h; cases h
  | cons y xs ih =>
    intro ys i x h
    cases i with
    | zero => exact h
    | succ i => exact ih ys i x h

theorem get?_append_inv {α : Type} : (xs ys : List α) → (i : Nat) → (x : α) → List.get? (xs ++ ys) i = .some x →
    List.get? xs i = .some x ∨ ∃ j, i = j + List.length xs ∧ List.get? ys j = .some x := by
  intro xs
  induction xs with
  | nil => intro ys i x h; exact Or.inr ⟨i, by show i = i + 0; omega, h⟩
  | cons y xs ih =>
    intro ys i x h
    cases i with
    | zero => exact Or.inl h
    | succ i =>
      cases ih ys i x h with
      | inl h1 => exact Or.inl h1
      | inr h2 =>
        obtain ⟨j, hj, hg⟩ := h2
        exact Or.inr ⟨j, by show i + 1 = j + (List.length xs + 1); omega, hg⟩

theorem length_pushTele : (Γ : Ctx) → (As : List Expr) → List.length (pushTele Γ As) = List.length Γ + List.length As := by
  intro Γ As
  induction As generalizing Γ with
  | nil => rfl
  | cons A As ih =>
    show List.length (pushTele (.cons (LocalDecl.mk A .none) Γ) As) = _
    rw [ih]
    show List.length Γ + 1 + List.length As = List.length Γ + (List.length As + 1)
    omega

/-! ## Typed terms are closed -/

section
variable {env : Env} {U : Nat}

/-- A term typed in `Γ` has no loose bound variable `≥ |Γ|`. -/
def ClT (Γ : Ctx) (e : Expr) : Prop := Expr.closedN (List.length Γ) e = true

theorem cl_bvar {Γ : Ctx} {i : Nat} {d : LocalDecl} (h : List.get? Γ i = .some d) : ClT Γ (.bvar i) := by
  have := get?_some_lt Γ i d h
  exact Nat.ble_eq_true_of_le _ _ this

theorem cl_app {Γ : Ctx} {f a A B : Expr} (_ : HasType env U Γ f (.pi A B)) (_ : HasType env U Γ a A)
    (ihf : ClT Γ f) (iha : ClT Γ a) : ClT Γ (.app f a) := by
  have h1 : Expr.closedN (List.length Γ) f = true := ihf
  have h2 : Expr.closedN (List.length Γ) a = true := iha
  show (Expr.closedN _ f && Expr.closedN _ a) = true
  rw [h1, h2]
  rfl

theorem cl_lam {Γ : Ctx} {A b B : Expr} {u : Level}
    (_ : HasType env U Γ A (.sort u)) (_ : HasType env U (LocalDecl.mk A .none :: Γ) b B)
    (ihA : ClT Γ A) (ihb : ClT (LocalDecl.mk A .none :: Γ) b) : ClT Γ (.lam A b) := by
  have h1 : Expr.closedN (List.length Γ) A = true := ihA
  show (Expr.closedN _ A && Expr.closedN (List.length Γ + 1) b) = true
  rw [h1]
  exact ihb

theorem cl_pi {Γ : Ctx} {A B : Expr} {u v : Level}
    (_ : HasType env U Γ A (.sort u)) (_ : HasType env U (LocalDecl.mk A .none :: Γ) B (.sort v))
    (ihA : ClT Γ A) (ihB : ClT (LocalDecl.mk A .none :: Γ) B) : ClT Γ (.pi A B) := by
  have h1 : Expr.closedN (List.length Γ) A = true := ihA
  show (Expr.closedN _ A && Expr.closedN (List.length Γ + 1) B) = true
  rw [h1]
  exact ihB

theorem cl_letE {Γ : Ctx} {T v b B : Expr} {u : Level}
    (_ : HasType env U Γ T (.sort u)) (_ : HasType env U Γ v T)
    (_ : HasType env U (LocalDecl.mk T (.some v) :: Γ) b B)
    (ihT : ClT Γ T) (ihv : ClT Γ v) (ihb : ClT (LocalDecl.mk T (.some v) :: Γ) b) : ClT Γ (.letE T v b) := by
  have h1 : Expr.closedN (List.length Γ) T = true := ihT
  have h2 : Expr.closedN (List.length Γ) v = true := ihv
  show (Expr.closedN _ T && Expr.closedN _ v && Expr.closedN (List.length Γ + 1) b) = true
  rw [h1, h2]
  exact ihb

theorem cl_proj {Γ : Ctx} {e : Expr} {S i np c : Nat} {r : Bool} {ls : List Level}
    {ps : List Expr} {ci : ConstInfo} {l : Level} {t T : Expr} {needs : List Expr}
    (_ : HasType env U Γ e (Expr.apps (.const S ls) ps))
    (_ : Env.structInfo env S = .some (np, (c, r))) (_ : Env.find env c = .some ci)
    (_ : List.length ps = np)
    (_ : instParams (Expr.instL ls ci.type) ps = .some t)
    (_ : projWalk S e 0 i t = .some (T, needs))
    (_ : HasType env U Γ (Expr.apps (.const S ls) ps) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (k : Nat) (A : Expr), List.get? needs k = .some A →
      HasType env U Γ A (.sort .zero))
    (ihe : ClT Γ e) (_ : ClT Γ (Expr.apps (.const S ls) ps))
    (_ : ∀ (_ : Level.alwaysZero l = true) (k : Nat) (A : Expr) (_ : List.get? needs k = .some A), ClT Γ A) :
    ClT Γ (.proj S i e) := ihe

end

/-- A term typed in `Γ` is closed below `|Γ|`. -/
theorem HasType.closed {env : Env} {U : Nat} {Γ : Ctx} {e T : Expr} (h : HasType env U Γ e T) :
    Expr.closedN (List.length Γ) e = true :=
  @HasType.rec env U (fun Γ e _ _ => ClT Γ e) (fun _ _ _ _ => True)
    (fun h => cl_bvar h) (fun _ => rfl) (fun _ _ _ => rfl) (@cl_app env U) (@cl_lam env U)
    (@cl_pi env U) (@cl_letE env U) (fun _ => rfl) (@cl_proj env U) (fun _ _ => rfl)
    (fun _ _ ih _ => ih)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ => trivial) (fun _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ => trivial) trivial
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ => trivial) (fun _ => trivial) trivial (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) Γ e T h

theorem HasType.closed0 {env : Env} {U : Nat} {e T : Expr} (h : HasType env U .nil e T) :
    Expr.closedN 0 e = true := HasType.closed h/-! ## Closedness lemmas -/

theorem some_inj' {α : Type} {a b : α} (h : Option.some a = Option.some b) : a = b := by
  cases h
  rfl

theorem closedN_bvar_iff {k i : Nat} (h : i < k) : Expr.closedN k (.bvar i) = true :=
  Nat.ble_eq_true_of_le _ _ h

theorem closedN_bvar_lt {k i : Nat} (h : Expr.closedN k (.bvar i) = true) : i < k :=
  Nat.le_of_ble_eq_true _ _ h

theorem band_intro {a b : Bool} (h1 : a = true) (h2 : b = true) : (a && b) = true := by
  rw [h1, h2]
  rfl

/-- Lifting a term closed below `m` gives a term closed below `m + n`. -/
theorem closedN_liftN (n : Nat) : (e : Expr) → (j m : Nat) → Expr.closedN m e = true →
    Expr.closedN (m + n) (Expr.liftN n j e) = true := by
  intro e
  induction e with
  | bvar i =>
    intro j m h
    have hi := closedN_bvar_lt h
    by_cases hij : i < j
    · rw [Expr.liftN_bvar_lt hij]; exact closedN_bvar_iff (by omega)
    · rw [Expr.liftN_bvar_ge (by omega)]; exact closedN_bvar_iff (by omega)
  | sort l => intro _ _ _; rfl
  | const c ls => intro _ _ _; rfl
  | app f a ihf iha =>
    intro j m h
    obtain ⟨h1, h2⟩ := band_true' h
    exact band_intro (ihf j m h1) (iha j m h2)
  | lam A b ihA ihb =>
    intro j m h
    obtain ⟨h1, h2⟩ := band_true' h
    have h3 := ihb (j + 1) (m + 1) h2
    rw [Nat.add_right_comm m 1 n] at h3
    exact band_intro (ihA j m h1) h3
  | pi A b ihA ihb =>
    intro j m h
    obtain ⟨h1, h2⟩ := band_true' h
    have h3 := ihb (j + 1) (m + 1) h2
    rw [Nat.add_right_comm m 1 n] at h3
    exact band_intro (ihA j m h1) h3
  | letE T v b ihT ihv ihb =>
    intro j m h
    obtain ⟨h12, h3⟩ := band_true' h
    obtain ⟨h1, h2⟩ := band_true' h12
    have h4 := ihb (j + 1) (m + 1) h3
    rw [Nat.add_right_comm m 1 n] at h4
    exact band_intro (band_intro (ihT j m h1) (ihv j m h2)) h4
  | lit _ => intro _ _ _; rfl
  | str _ => intro _ _ _; rfl
  | proj s i e ih => intro j m h; exact ih j m h

/-- Instantiating variable `j` of a term closed below `j + 1 + k` with a
term closed below `k` gives a term closed below `j + k`. -/
theorem closedN_instN (s : Expr) (k : Nat) (hs : Expr.closedN k s = true) : (e : Expr) → (j : Nat) →
    Expr.closedN (j + 1 + k) e = true → Expr.closedN (j + k) (Expr.instN s j e) = true := by
  intro e
  induction e with
  | bvar i =>
    intro j h
    have hi := closedN_bvar_lt h
    by_cases hij : i < j
    · rw [Expr.instN_bvar_lt hij]; exact closedN_bvar_iff (by omega)
    · by_cases he : i = j
      · rw [he, Expr.instN_bvar_eq]
        have := closedN_liftN j s 0 k hs
        rw [Nat.add_comm k j] at this
        exact this
      · rw [Expr.instN_bvar_gt (by omega)]; exact closedN_bvar_iff (by omega)
  | sort l => intro _ _; rfl
  | const c ls => intro _ _; rfl
  | app f a ihf iha =>
    intro j h
    obtain ⟨h1, h2⟩ := band_true' h
    exact band_intro (ihf j h1) (iha j h2)
  | lam A b ihA ihb =>
    intro j h
    obtain ⟨h1, h2⟩ := band_true' h
    have h3 := ihb (j + 1) (by rw [Nat.add_right_comm j 1 1, Nat.add_right_comm (j + 1) 1 k]; exact h2)
    rw [Nat.add_right_comm j 1 k] at h3
    exact band_intro (ihA j h1) h3
  | pi A b ihA ihb =>
    intro j h
    obtain ⟨h1, h2⟩ := band_true' h
    have h3 := ihb (j + 1) (by rw [Nat.add_right_comm j 1 1, Nat.add_right_comm (j + 1) 1 k]; exact h2)
    rw [Nat.add_right_comm j 1 k] at h3
    exact band_intro (ihA j h1) h3
  | letE T v b ihT ihv ihb =>
    intro j h
    obtain ⟨h12, h3⟩ := band_true' h
    obtain ⟨h1, h2⟩ := band_true' h12
    have h4 := ihb (j + 1) (by rw [Nat.add_right_comm j 1 1, Nat.add_right_comm (j + 1) 1 k]; exact h3)
    rw [Nat.add_right_comm j 1 k] at h4
    exact band_intro (band_intro (ihT j h1) (ihv j h2)) h4
  | lit _ => intro _ _; rfl
  | str _ => intro _ _; rfl
  | proj p i e ih => intro j h; exact ih j h

/-- Every term of a list is closed below `k`. -/
def AllClosedN (k : Nat) : List Expr → Prop
  | .nil => True
  | .cons x xs => Expr.closedN k x = true ∧ AllClosedN k xs

theorem closedN_apps (k : Nat) : (xs : List Expr) → (f : Expr) → Expr.closedN k f = true → AllClosedN k xs →
    Expr.closedN k (Expr.apps f xs) = true := by
  intro xs
  induction xs with
  | nil => intro f hf _; exact hf
  | cons x xs ih => intro f hf hxs; exact ih (.app f x) (band_intro hf hxs.1) hxs.2

theorem closedN_apps_inv (k : Nat) : (xs : List Expr) → (f : Expr) → Expr.closedN k (Expr.apps f xs) = true →
    Expr.closedN k f = true ∧ AllClosedN k xs := by
  intro xs
  induction xs with
  | nil => intro f hf; exact ⟨hf, trivial⟩
  | cons x xs ih =>
    intro f h
    obtain ⟨h1, h2⟩ := ih (.app f x) h
    obtain ⟨h3, h4⟩ := band_true' h1
    exact ⟨h3, h4, h2⟩

theorem AllClosedN.get {k : Nat} : (xs : List Expr) → AllClosedN k xs → (i : Nat) → (x : Expr) →
    List.get? xs i = .some x → Expr.closedN k x = true := by
  intro xs
  induction xs with
  | nil => intro _ i x h; cases h
  | cons y ys ih =>
    intro h i x hx
    cases i with
    | zero => cases hx; exact h.1
    | succ i => exact ih h.2 i x hx

theorem AllClosedN.of_get {k : Nat} : (xs : List Expr) → (∀ (i : Nat) (x : Expr), List.get? xs i = .some x →
    Expr.closedN k x = true) → AllClosedN k xs := by
  intro xs
  induction xs with
  | nil => intro _; trivial
  | cons y ys ih => intro h; exact ⟨h 0 y rfl, ih (fun i x hx => h (i + 1) x hx)⟩

theorem AllClosedN.ltake {k : Nat} : (n : Nat) → (xs : List Expr) → AllClosedN k xs → AllClosedN k (ltake n xs) := by
  intro n
  induction n with
  | zero => intro _ _; trivial
  | succ n ih =>
    intro xs h
    cases xs with
    | nil => trivial
    | cons x xs => exact ⟨h.1, ih xs h.2⟩

theorem AllClosedN.ldrop {k : Nat} : (n : Nat) → (xs : List Expr) → AllClosedN k xs → AllClosedN k (ldrop n xs) := by
  intro n
  induction n with
  | zero => intro _ h; exact h
  | succ n ih =>
    intro xs h
    cases xs with
    | nil => trivial
    | cons x xs => exact ih xs h.2

/-! ## Telescopes -/

/-- Each element of a telescope is closed below `k` plus its position. -/
def TeleClosed : Nat → List Expr → Prop
  | _, .nil => True
  | k, .cons A As => Expr.closedN k A = true ∧ TeleClosed (k + 1) As

theorem closedN_pis_inv : (As : List Expr) → (k : Nat) → (b : Expr) → Expr.closedN k (Expr.pis As b) = true →
    TeleClosed k As ∧ Expr.closedN (k + List.length As) b = true := by
  intro As
  induction As with
  | nil => intro k b h; exact ⟨trivial, h⟩
  | cons A As ih =>
    intro k b h
    obtain ⟨h1, h2⟩ := band_true' h
    obtain ⟨h3, h4⟩ := ih (k + 1) b h2
    refine ⟨⟨h1, h3⟩, ?_⟩
    rw [show k + List.length (List.cons A As) = k + 1 + List.length As by
      show k + (List.length As + 1) = k + 1 + List.length As; omega]
    exact h4

theorem closedN_lams_inv : (As : List Expr) → (k : Nat) → (b : Expr) → Expr.closedN k (Expr.lams As b) = true →
    TeleClosed k As ∧ Expr.closedN (k + List.length As) b = true := by
  intro As
  induction As with
  | nil => intro k b h; exact ⟨trivial, h⟩
  | cons A As ih =>
    intro k b h
    obtain ⟨h1, h2⟩ := band_true' h
    obtain ⟨h3, h4⟩ := ih (k + 1) b h2
    refine ⟨⟨h1, h3⟩, ?_⟩
    rw [show k + List.length (List.cons A As) = k + 1 + List.length As by
      show k + (List.length As + 1) = k + 1 + List.length As; omega]
    exact h4

theorem closedN_lams : (As : List Expr) → (k : Nat) → (b : Expr) → TeleClosed k As →
    Expr.closedN (k + List.length As) b = true → Expr.closedN k (Expr.lams As b) = true := by
  intro As
  induction As with
  | nil => intro k b _ h; exact h
  | cons A As ih =>
    intro k b hA hb
    refine band_intro hA.1 (ih (k + 1) b hA.2 ?_)
    rw [show k + 1 + List.length As = k + List.length (List.cons A As) by
      show k + 1 + List.length As = k + (List.length As + 1); omega]
    exact hb

theorem TeleClosed.append_inv : (As Bs : List Expr) → (k : Nat) → TeleClosed k (As ++ Bs) →
    TeleClosed k As ∧ TeleClosed (k + List.length As) Bs := by
  intro As
  induction As with
  | nil => intro Bs k h; exact ⟨trivial, h⟩
  | cons A As ih =>
    intro Bs k h
    obtain ⟨h1, h2⟩ := ih Bs (k + 1) h.2
    refine ⟨⟨h.1, h1⟩, ?_⟩
    rw [show k + List.length (List.cons A As) = k + 1 + List.length As by
      show k + (List.length As + 1) = k + 1 + List.length As; omega]
    exact h2

theorem TeleClosed.append : (As Bs : List Expr) → (k : Nat) → TeleClosed k As →
    TeleClosed (k + List.length As) Bs → TeleClosed k (As ++ Bs) := by
  intro As
  induction As with
  | nil => intro Bs k _ h; exact h
  | cons A As ih =>
    intro Bs k hA hB
    refine ⟨hA.1, ih Bs (k + 1) hA.2 ?_⟩
    rw [show k + 1 + List.length As = k + List.length (List.cons A As) by
      show k + 1 + List.length As = k + (List.length As + 1); omega]
    exact hB

theorem TeleClosed.instLs (ls : List Level) : (As : List Expr) → (k : Nat) → TeleClosed k As →
    TeleClosed k (Expr.instLs ls As) := by
  intro As
  induction As with
  | nil => intro _ _; trivial
  | cons A As ih =>
    intro k h
    refine ⟨?_, ih (k + 1) h.2⟩
    show Expr.closedN k (Expr.instL ls A) = true
    rw [Expr.closedN_instL]
    exact h.1

theorem TeleClosed.liftTele (n : Nat) : (As : List Expr) → (j k : Nat) → TeleClosed k As →
    TeleClosed (k + n) (Expr.liftTele n j As) := by
  intro As
  induction As with
  | nil => intro _ _ _; trivial
  | cons A As ih =>
    intro j k h
    refine ⟨closedN_liftN n A j k h.1, ?_⟩
    have := ih (j + 1) (k + 1) h.2
    rw [Nat.add_right_comm k 1 n] at this
    exact this

theorem length_instLs (ls : List Level) : (As : List Expr) → List.length (Expr.instLs ls As) = List.length As := by
  intro As
  induction As with
  | nil => rfl
  | cons A As ih => show List.length (Expr.instLs ls As) + 1 = List.length As + 1; rw [ih]

theorem length_liftTele (n : Nat) : (As : List Expr) → (j : Nat) → List.length (Expr.liftTele n j As) = List.length As := by
  intro As
  induction As with
  | nil => intro _; rfl
  | cons A As ih => intro j; show List.length (Expr.liftTele n (j + 1) As) + 1 = List.length As + 1; rw [ih]

/-! ## Closed constants -/

/-- A constant whose type, value and *every* iota rule (not only the ones
`findRule` reaches) are closed. -/
structure ConstClosedAll (ci : ConstInfo) : Prop where
  type : Expr.closedN 0 ci.type = true
  value : ∀ (v : Expr), ci.value = .some v → Expr.closedN 0 v = true
  rules : ∀ (ri : RecInfo), ci.kind = .recursor ri →
    ∀ (k : Nat) (rule : RecRule), List.get? ri.rules k = .some rule → Expr.closedN 0 rule.rhs = true

theorem findRule_get : (rs : List RecRule) → (k : Nat) → (rule : RecRule) → findRule rs k = .some rule →
    ∃ j, List.get? rs j = .some rule := by
  intro rs
  induction rs with
  | nil => intro k rule h; cases h
  | cons r rs ih =>
    intro k rule h
    unfold findRule at h
    by_cases hb : Nat.beq r.ctor k = true
    · rw [if_pos hb] at h; exact ⟨0, h⟩
    · rw [if_neg hb] at h
      obtain ⟨j, hj⟩ := ih k rule h
      exact ⟨j + 1, hj⟩

theorem ConstClosedAll.closed {ci : ConstInfo} (h : ConstClosedAll ci) : ConstClosed ci :=
  ⟨h.type, h.value, fun ri hk k rule hr => by
    obtain ⟨j, hj⟩ := findRule_get ri.rules k rule hr
    exact h.rules ri hk j rule hj⟩

/-- Every constant of the list is closed. -/
def AllClosed : List (Prod Nat ConstInfo) → Prop
  | .nil => True
  | .cons p ps => ConstClosedAll p.2 ∧ AllClosed ps

theorem AllClosed.append : (ps qs : List (Prod Nat ConstInfo)) → AllClosed ps → AllClosed qs → AllClosed (ps ++ qs) := by
  intro ps
  induction ps with
  | nil => intro qs _ h; exact h
  | cons p ps ih => intro qs hp hq; exact ⟨hp.1, ih qs hp.2 hq⟩

theorem AllClosed.of_get : (ps : List (Prod Nat ConstInfo)) →
    (∀ (j : Nat) (p : Prod Nat ConstInfo), List.get? ps j = .some p → ConstClosedAll p.2) → AllClosed ps := by
  intro ps
  induction ps with
  | nil => intro _; trivial
  | cons p ps ih => intro h; exact ⟨h 0 p rfl, ih (fun j q hq => h (j + 1) q hq)⟩

theorem AllClosed.get : (ps : List (Prod Nat ConstInfo)) → AllClosed ps →
    ∀ (j : Nat) (p : Prod Nat ConstInfo), List.get? ps j = .some p → ConstClosedAll p.2 := by
  intro ps
  induction ps with
  | nil => intro _ j p h; cases h
  | cons q qs ih =>
    intro h j p hp
    cases j with
    | zero => cases hp; exact h.1
    | succ j => exact ih h.2 j p hp

theorem Env.Closed.cons {env : Env} (h : Env.Closed env) {c : Nat} {ci : ConstInfo} (hc : ConstClosed ci) :
    Env.Closed (.cons (c, ci) env) := by
  intro c' ci' h'
  have h'' : (if Nat.beq c c' then Option.some ci else Env.find env c') = .some ci' := h'
  by_cases hb : Nat.beq c c' = true
  · rw [if_pos hb] at h''; cases h''; exact hc
  · rw [if_neg hb] at h''; exact h c' ci' h''

theorem Env.Closed.pushAll : (ps : List (Prod Nat ConstInfo)) → {env : Env} → Env.Closed env → AllClosed ps →
    Env.Closed (BlockD.pushAll env ps) := by
  intro ps
  induction ps with
  | nil => intro env h _; exact h
  | cons p ps ih =>
    intro env h hp
    show Env.Closed (BlockD.pushAll (.cons p env) ps)
    apply ih _ hp.2
    have : Env.Closed (.cons (p.1, p.2) env) := Env.Closed.cons h hp.1.closed
    exact this

theorem Env.Closed.nil : Env.Closed .nil := fun _ _ h => by cases h

/-- A constant with a closed type, no value and no iota rule. -/
theorem constClosedAll_plain {L : Nat} {T : Expr} {k : ConstKind} (hT : Expr.closedN 0 T = true)
    (hk : ∀ ri, k ≠ .recursor ri) : ConstClosedAll (ConstInfo.mk L T .none k) :=
  ⟨hT, fun _ h => by cases h, fun ri h => absurd h (hk ri)⟩

/-! ## Inductive blocks -/

theorem TeleDefEq.length {env : Env} {U : Nat} {Γ : Ctx} {As As' : List Expr} (h : TeleDefEq env U Γ As As') :
    List.length As = List.length As' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => show List.length _ + 1 = List.length _ + 1; rw [ih]

theorem get?_map_pair {α β : Type} (j : α) (l : List β) (q : Nat) (p : Prod α β)
    (h : List.get? (List.map (fun (c : β) => (j, c)) l) q = .some p) : p.1 = j ∧ List.get? l q = .some p.2 := by
  obtain ⟨x, hx, e⟩ := get?_map_inv h
  rw [e]
  exact ⟨rfl, hx⟩

namespace BlockD

theorem flatCtors_get : (ts : List TypeD) → (j0 q : Nat) → (p : Prod Nat CtorD) →
    List.get? (flatCtors j0 ts) q = .some p →
    ∃ (i : Nat) (t : TypeD) (k : Nat), p.1 = j0 + i ∧ List.get? ts i = .some t ∧ List.get? t.ctors k = .some p.2 := by
  intro ts
  induction ts with
  | nil => intro j0 q p h; cases h
  | cons t ts ih =>
    intro j0 q p h
    cases get?_append_inv _ _ q p h with
    | inl h1 =>
      obtain ⟨e, hk⟩ := get?_map_pair j0 t.ctors q p h1
      exact ⟨0, t, q, by rw [e]; rfl, rfl, hk⟩
    | inr h2 =>
      obtain ⟨j, _, hj⟩ := h2
      obtain ⟨i, t', k, e, hi, hk⟩ := ih (j0 + 1) j p hj
      exact ⟨i + 1, t', k, by rw [e]; omega, hi, hk⟩

theorem rulesFor_get (b : BlockD) (L dj : Nat) : (ps : List (Prod Nat CtorD)) → (q0 j : Nat) → (rule : RecRule) →
    List.get? (rulesFor b L dj q0 ps) j = .some rule →
    ∃ (q : Nat) (p : Prod Nat CtorD), List.get? ps q = .some p ∧ p.1 = dj ∧ rule = ruleOf b L (q0 + q) p.2 := by
  intro ps
  induction ps with
  | nil => intro q0 j rule h; cases h
  | cons p ps ih =>
    intro q0 j rule h
    unfold rulesFor at h
    by_cases hb : Nat.beq p.1 dj = true
    · rw [if_pos hb] at h
      cases j with
      | zero =>
        cases h
        exact ⟨0, p, rfl, Nat.eq_of_beq_eq_true _ _ hb, rfl⟩
      | succ j =>
        obtain ⟨q, p', h1, h2, h3⟩ := ih (q0 + 1) j rule h
        exact ⟨q + 1, p', h1, h2, by rw [h3, Nat.add_right_comm q0 1 q, Nat.add_assoc q0 q 1]⟩
    · rw [if_neg hb] at h
      obtain ⟨q, p', h1, h2, h3⟩ := ih (q0 + 1) j rule h
      exact ⟨q + 1, p', h1, h2, by rw [h3, Nat.add_right_comm q0 1 q, Nat.add_assoc q0 q 1]⟩

theorem length_motivesFrom (np : Nat) (lv : List Level) (el : Level) : (j : Nat) → (ts : List TypeD) →
    List.length (motivesFrom np lv el j ts) = List.length ts := by
  intro j ts
  induction ts generalizing j with
  | nil => rfl
  | cons t ts ih => show List.length (motivesFrom np lv el (j + 1) ts) + 1 = _; rw [ih]; rfl

theorem length_minorsFrom (np m : Nat) (lv : List Level) : (q : Nat) → (ps : List (Prod Nat CtorD)) →
    List.length (minorsFrom np m lv q ps) = List.length ps := by
  intro q ps
  induction ps generalizing q with
  | nil => rfl
  | cons p ps ih => show List.length (minorsFrom np m lv (q + 1) ps) + 1 = _; rw [ih]; rfl

theorem length_prefixOf (b : BlockD) (L : Nat) :
    List.length (prefixOf b L) = List.length b.params + List.length b.types + List.length (ctors b) := by
  show List.length (Expr.instLs (lv' b L) b.params ++ motivesFrom (List.length b.params) (lv' b L) (elim b) 0 b.types ++
    minorsFrom (List.length b.params) (List.length b.types) (lv' b L) 0 (ctors b)) = _
  rw [List.length_append, List.length_append, length_instLs, length_motivesFrom, length_minorsFrom]

end BlockD

section
variable {env : Env} {L np : Nat} {ts : List IndType} {b : BlockD}

/-- A constructor's field telescope is closed below the parameters. -/
theorem CtorOK.fieldsClosed {envAx : Env} {params : List Expr} {sh : Shape} {I ni : Nat} {c : CtorD}
    (h : CtorOK envAx L params sh I ni c) :
    Expr.closedN 0 c.type = true ∧ TeleClosed (List.length params) (BlockD.fieldTypes c) := by
  obtain ⟨s, hs⟩ := h.typed
  have hc := HasType.closed0 hs
  refine ⟨hc, ?_⟩
  rw [h.shape] at hc
  obtain ⟨h1, _⟩ := closedN_pis_inv _ 0 _ hc
  obtain ⟨_, h2⟩ := TeleClosed.append_inv _ _ 0 h1
  rw [Nat.zero_add, TeleDefEq.length h.paramsOK] at h2
  exact h2

theorem IndOK.typesClosed (h : IndOK env L np ts b) (i : Nat) (t : TypeD) (ht : List.get? b.types i = .some t) :
    Expr.closedN 0 t.type = true := by
  obtain ⟨s, hs⟩ := (h.types i t ht).typed
  exact HasType.closed0 hs

theorem IndOK.ctorsClosed (h : IndOK env L np ts b) (i : Nat) (t : TypeD) (ht : List.get? b.types i = .some t)
    (k : Nat) (c : CtorD) (hc : List.get? t.ctors k = .some c) :
    Expr.closedN 0 c.type = true ∧ TeleClosed (List.length b.params) (BlockD.fieldTypes c) :=
  CtorOK.fieldsClosed ((h.types i t ht).ctors k c hc)

theorem IndOK.recTypeClosed (h : IndOK env L np ts b) (dj : Nat) (t : TypeD) (ht : List.get? b.types dj = .some t) :
    Expr.closedN 0 (BlockD.recType b L dj t) = true := by
  obtain ⟨s, hs⟩ := h.gen.recTypes dj t ht
  exact HasType.closed0 hs

/-- The iota rules of an admitted block are closed. -/
theorem IndOK.ruleClosed (h : IndOK env L np ts b) (dj : Nat) (t : TypeD) (ht : List.get? b.types dj = .some t)
    (j : Nat) (rule : RecRule) (hr : List.get? (BlockD.rulesFor b L dj 0 (BlockD.ctors b)) j = .some rule) :
    Expr.closedN 0 rule.rhs = true := by
  obtain ⟨q, p, hq, hp1, hrule⟩ := BlockD.rulesFor_get b L dj _ 0 j rule hr
  rw [hrule, Nat.zero_add]
  have hq' : List.get? (BlockD.ctors b) q = .some (dj, p.2) := by rw [hq, ← hp1]
  obtain ⟨T, _, hbody⟩ := h.gen.rules q dj p.2 t hq' ht
  have hb := HasType.closed hbody
  rw [length_pushTele] at hb
  -- the prefix, from the recursor type
  have hrt := h.recTypeClosed dj t ht
  have hrt' : Expr.closedN 0 (Expr.pis (BlockD.prefixOf b L ++ Expr.liftTele (List.length b.types + List.length (BlockD.ctors b)) 0
      (Expr.instLs (BlockD.lv' b L) t.indices)) (.pi (Expr.apps (.const t.name (BlockD.lv' b L))
        (Expr.vars (List.length b.params) (List.length t.indices + List.length b.types + List.length (BlockD.ctors b)) ++
          Expr.vars (List.length t.indices) 0))
      (.app (Expr.apps (.bvar (List.length t.indices + 1 + List.length (BlockD.ctors b) + (List.length b.types - 1 - dj)))
        (Expr.vars (List.length t.indices) 1)) (.bvar 0)))) = true := hrt
  obtain ⟨hpre, _⟩ := closedN_pis_inv _ 0 _ hrt'
  obtain ⟨hpre', _⟩ := TeleClosed.append_inv _ _ 0 hpre
  -- the fields, from the constructor type
  obtain ⟨i, t', k, _, hi, hk⟩ := BlockD.flatCtors_get b.types 0 q p hq
  obtain ⟨_, hf⟩ := h.ctorsClosed i t' hi k p.2 hk
  have hf' := TeleClosed.liftTele (List.length b.types + List.length (BlockD.ctors b))
    (Expr.instLs (BlockD.lv' b L) (BlockD.fieldTypes p.2)) 0 _ (TeleClosed.instLs (BlockD.lv' b L) _ _ hf)
  have htele : TeleClosed 0 (BlockD.prefixOf b L ++ BlockD.ruleFields b L p.2) := by
    apply TeleClosed.append _ _ 0 hpre'
    rw [Nat.zero_add, BlockD.length_prefixOf, Nat.add_assoc]
    exact hf'
  exact closedN_lams _ 0 _ htele hb

theorem ctorConstsOf_closed (b : BlockD) (L I : Nat) : (cs : List CtorD) → (k0 : Nat) →
    (∀ (k : Nat) (c : CtorD), List.get? cs k = .some c → Expr.closedN 0 c.type = true) →
    AllClosed (BlockD.ctorConstsOf b L I k0 cs) := by
  intro cs
  induction cs with
  | nil => intro _ _; trivial
  | cons c cs ih =>
    intro k0 h
    exact ⟨constClosedAll_plain (h 0 c rfl) (fun _ e => by cases e), ih (k0 + 1) (fun k c' hc => h (k + 1) c' hc)⟩

theorem ctorConsts_closed (b : BlockD) (L : Nat) : (ts : List TypeD) →
    (∀ (i : Nat) (t : TypeD), List.get? ts i = .some t →
      ∀ (k : Nat) (c : CtorD), List.get? t.ctors k = .some c → Expr.closedN 0 c.type = true) →
    AllClosed (BlockD.ctorConsts b L ts) := by
  intro ts
  induction ts with
  | nil => intro _; trivial
  | cons t ts ih =>
    intro h
    exact AllClosed.append _ _ (ctorConstsOf_closed b L t.name t.ctors 0 (h 0 t rfl))
      (ih (fun i t' ht => h (i + 1) t' ht))

theorem recConstsFrom_closed (b : BlockD) (L : Nat) : (ts : List TypeD) → (dj0 : Nat) →
    (∀ (i : Nat) (t : TypeD), List.get? ts i = .some t →
      ConstClosedAll (ConstInfo.mk (BlockD.recL b L) (BlockD.recType b L (dj0 + i) t) .none
        (.recursor (BlockD.recInfoOf b L (dj0 + i) t)))) →
    AllClosed (BlockD.recConstsFrom b L dj0 ts) := by
  intro ts
  induction ts with
  | nil => intro _ _; trivial
  | cons t ts ih =>
    intro dj0 h
    refine ⟨h 0 t rfl, ih (dj0 + 1) (fun i t' ht => ?_)⟩
    have := h (i + 1) t' ht
    rw [show dj0 + 1 + i = dj0 + (i + 1) by omega]
    exact this

/-- The constants an admitted block adds are closed. -/
theorem IndOK.allClosed (h : IndOK env L np ts b) :
    AllClosed (BlockD.typeConsts b L ++ BlockD.ctorConsts b L b.types ++ BlockD.recConstsFrom b L 0 b.types) := by
  apply AllClosed.append
  · apply AllClosed.append
    · apply AllClosed.of_get
      intro j p hp
      obtain ⟨t, ht, e⟩ := get?_map_inv hp
      rw [e]
      exact constClosedAll_plain (h.typesClosed j t ht) (fun _ e => by cases e)
    · exact ctorConsts_closed b L b.types (fun i t ht k c hc => (h.ctorsClosed i t ht k c hc).1)
  · apply recConstsFrom_closed b L b.types 0
    intro i t ht
    rw [Nat.zero_add]
    refine ⟨h.recTypeClosed i t ht, fun _ e => by cases e, fun ri hk j rule hr => ?_⟩
    cases hk
    exact h.ruleClosed i t ht j rule hr

end

/-! ## What the elimination records about auxiliary types -/

/-- An auxiliary type records `fun params => J Ds` over exactly `np`
parameter binders; `J` is an inductive type of `env` and the constructors
it copies are constructors of `env`. -/
def AuxOK (env : Env) (np : Nat) (a : AuxD) : Prop :=
  (∃ (pbs : List Expr), List.length pbs = np ∧ a.closed = Expr.lams pbs (Expr.apps (.const a.induct a.lvls) a.ds)) ∧
  (∃ (cj : ConstInfo), Env.find env a.induct = .some cj ∧
    ∃ (jnp ni : Nat) (all cs : List Nat) (r p : Bool), cj.kind = .induct jnp ni all cs r p) ∧
  (∀ (j : Nat) (q : Prod Nat Nat), List.get? a.ctors j = .some q →
    ∃ (cc : ConstInfo), Env.find env q.2 = .some cc ∧ ∃ (I idx cnp nf : Nat), cc.kind = .ctor I idx cnp nf)

def AuxsOK (env : Env) (np : Nat) (aux : List AuxD) : Prop :=
  ∀ (k : Nat) (a : AuxD), List.get? aux k = .some a → AuxOK env np a

theorem AuxsOK.snoc {env : Env} {np : Nat} {aux : List AuxD} {a : AuxD} (h : AuxsOK env np aux) (ha : AuxOK env np a) :
    AuxsOK env np (aux ++ .cons a .nil) := by
  intro k x hx
  cases get?_append_inv _ _ k x hx with
  | inl h1 => exact h k x h1
  | inr h2 =>
    obtain ⟨j, _, hj⟩ := h2
    cases j with
    | zero => cases hj; exact ha
    | succ j => cases hj

theorem get?_numberFrom : (cs : List Nat) → (base j : Nat) → (q : Prod Nat Nat) →
    List.get? (numberFrom base cs) j = .some q → List.get? cs j = .some q.2 := by
  intro cs
  induction cs with
  | nil => intro base j q h; cases h
  | cons c cs ih =>
    intro base j q h
    cases j with
    | zero => cases h; rfl
    | succ j => exact ih (base + 1) j q h

theorem copyCtors_ctor {env : Env} {ls : List Level} {ds pbs : List Expr} : (jcs : List Nat) → (ctys : List Expr) →
    copyCtors env ls ds pbs jcs = .some ctys → ∀ (j jc : Nat), List.get? jcs j = .some jc →
    ∃ (cc : ConstInfo), Env.find env jc = .some cc ∧ ∃ (I idx cnp nf : Nat), cc.kind = .ctor I idx cnp nf := by
  intro jcs
  induction jcs with
  | nil => intro _ _ j jc h; cases h
  | cons c cs ih =>
    intro ctys h j jc hj
    unfold copyCtors at h
    cases hf : Env.find env c with
    | none => rw [hf] at h; cases h
    | some cc =>
      rw [hf] at h
      try dsimp only at h
      cases hk : cc.kind with
      | ctor I idx cnp nf =>
        rw [hk] at h
        try dsimp only at h
        by_cases hb : Nat.beq (List.length ls) cc.lparams = true
        · rw [if_pos hb] at h
          cases hi : instParams (Expr.instL ls cc.type) ds with
          | none => rw [hi] at h; cases h
          | some t =>
            cases hr : copyCtors env ls ds pbs cs with
            | none => rw [hi, hr] at h; cases h
            | some r =>
              cases j with
              | zero => cases hj; exact ⟨cc, hf, I, idx, cnp, nf, hk⟩
              | succ j => exact ih r hr j jc hj
        · rw [if_neg hb] at h; cases h
      | ax => rw [hk] at h; cases h
      | defn => rw [hk] at h; cases h
      | thm => rw [hk] at h; cases h
      | opq => rw [hk] at h; cases h
      | induct _ _ _ _ _ _ => rw [hk] at h; cases h
      | recursor _ => rw [hk] at h; cases h
      | quot _ => rw [hk] at h; cases h

theorem addAux_ok {env : Env} {np : Nat} {ls : List Level} {jnp nlp : Nat} {ds pbs : List Expr} {st st' : ElimSt}
    {j : Nat} (hp : List.length pbs = np) (h : addAux env ls jnp nlp ds pbs st j = .some st')
    (hs : AuxsOK env np st.aux) : AuxsOK env np st'.aux := by
  unfold addAux at h
  by_cases hm : Nat.ble maxAux (List.length st.aux) = true
  · rw [if_pos hm] at h; cases h
  · rw [if_neg hm] at h
    cases hf : Env.find env j with
    | none => rw [hf] at h; cases h
    | some cj =>
      rw [hf] at h
      try dsimp only at h
      cases hk : cj.kind with
      | induct jnp' ni all jcs r pr =>
        rw [hk] at h
        try dsimp only at h
        by_cases hb : (Nat.beq jnp' jnp && Nat.beq cj.lparams nlp) = true
        · rw [if_pos hb] at h
          cases hi : instParams (Expr.instL ls cj.type) ds with
          | none => rw [hi] at h; cases h
          | some ty =>
            cases hc : copyCtors env ls ds pbs jcs with
            | none => rw [hi, hc] at h; cases h
            | some ctys =>
              rw [hi, hc] at h
              cases h
              apply AuxsOK.snoc hs
              refine ⟨⟨pbs, hp, rfl⟩, ⟨cj, hf, jnp', ni, all, jcs, r, pr, hk⟩, ?_⟩
              intro j' q hq
              exact copyCtors_ctor jcs ctys hc j' q.2 (get?_numberFrom jcs _ j' q hq)
        · rw [if_neg hb] at h; cases h
      | ax => rw [hk] at h; cases h
      | defn => rw [hk] at h; cases h
      | thm => rw [hk] at h; cases h
      | opq => rw [hk] at h; cases h
      | ctor _ _ _ _ => rw [hk] at h; cases h
      | recursor _ => rw [hk] at h; cases h
      | quot _ => rw [hk] at h; cases h

theorem addAuxs_ok {env : Env} {np : Nat} {ls : List Level} {jnp nlp : Nat} {ds pbs : List Expr}
    (hp : List.length pbs = np) : (js : List Nat) → (st st' : ElimSt) →
    addAuxs env ls jnp nlp ds pbs js st = .some st' → AuxsOK env np st.aux → AuxsOK env np st'.aux := by
  intro js
  induction js with
  | nil => intro st st' h hs; cases h; exact hs
  | cons j js ih =>
    intro st st' h hs
    unfold addAuxs at h
    cases ha : addAux env ls jnp nlp ds pbs st j with
    | none => rw [ha] at h; cases h
    | some st1 =>
      rw [ha] at h
      exact ih st1 st' h (addAux_ok hp ha hs)

theorem occAt_ok {env : Env} {ns : List Nat} {np : Nat} {lv : List Level} {pbs : List Expr} {d : Nat} {e : Expr}
    {st : ElimSt} {p : Prod Expr ElimSt} (hp : List.length pbs = np)
    (h : occAt env ns np lv pbs d e st = .some (.some p)) (hs : AuxsOK env np st.aux) : AuxsOK env np p.2.aux := by
  unfold occAt at h
  revert h
  split
  all_goals (try (intro h; cases h; done))
  split
  all_goals (try (intro h; cases h; done))
  split
  all_goals (try (intro h; cases h; done))
  split
  all_goals (try (intro h; cases h; done))
  split
  all_goals (try (intro h; cases h; done))
  split
  all_goals (try (intro h; cases h; done))
  case some => intro h; cases h; exact hs
  split
  all_goals (try (intro h; cases h; done))
  split
  all_goals (try (intro h; cases h; done))
  intro h
  cases h
  rename_i hadd _ _
  exact addAuxs_ok hp _ _ _ hadd hs
theorem repl_ok {env : Env} {ns : List Nat} {np : Nat} {lv : List Level} {pbs : List Expr}
    (hp : List.length pbs = np) : (e : Expr) → (d : Nat) → (st : ElimSt) → (p : Prod Expr ElimSt) →
    repl env ns np lv pbs d e st = .some p → AuxsOK env np st.aux → AuxsOK env np p.2.aux := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro d st p h hs
    unfold repl at h
    revert h
    split
    · intro h; cases h
    · split
      · intro h; cases h
      · rename_i q hf
        split
        · intro h; cases h
        · rename_i r ha
          intro h; cases h
          exact iha _ _ _ ha (ihf _ _ _ hf hs)
    · rename_i q ho
      intro h; cases h
      exact occAt_ok hp ho hs
  | lam A b ihA ihb =>
    intro d st p h hs
    unfold repl at h
    revert h
    split
    · intro h; cases h
    · rename_i q hA
      split
      · intro h; cases h
      · rename_i r hb
        intro h; cases h
        exact ihb _ _ _ hb (ihA _ _ _ hA hs)
  | pi A b ihA ihb =>
    intro d st p h hs
    unfold repl at h
    revert h
    split
    · intro h; cases h
    · rename_i q hA
      split
      · intro h; cases h
      · rename_i r hb
        intro h; cases h
        exact ihb _ _ _ hb (ihA _ _ _ hA hs)
  | letE T v b ihT ihv ihb =>
    intro d st p h hs
    unfold repl at h
    revert h
    split
    · intro h; cases h
    · rename_i q hT
      split
      · intro h; cases h
      · rename_i r hv
        split
        · intro h; cases h
        · rename_i w hb
          intro h; cases h
          exact ihb _ _ _ hb (ihv _ _ _ hv (ihT _ _ _ hT hs))
  | proj s i e ih =>
    intro d st p h hs
    unfold repl at h
    revert h
    split
    · intro h; cases h
    · rename_i q he
      intro h; cases h
      exact ih _ _ _ he hs
  | bvar _ => intro d st p h hs; cases h; exact hs
  | sort _ => intro d st p h hs; cases h; exact hs
  | const _ _ => intro d st p h hs; cases h; exact hs
  | lit _ => intro d st p h hs; cases h; exact hs
  | str _ => intro d st p h hs; cases h; exact hs
theorem peelN_length : (n : Nat) → (e : Expr) → (p : Prod (List Expr) Expr) → Expr.peelN n e = .some p →
    List.length p.1 = n := by
  intro n
  induction n with
  | zero => intro e p h; cases h; rfl
  | succ n ih =>
    intro e p h
    cases e with
    | pi A b =>
      unfold Expr.peelN at h
      revert h
      split
      · intro h; cases h
      · rename_i q hq
        intro h; cases h
        show List.length q.1 + 1 = n + 1
        rw [ih b q hq]
    | bvar _ => cases h
    | sort _ => cases h
    | const _ _ => cases h
    | app _ _ => cases h
    | lam _ _ => cases h
    | letE _ _ _ => cases h
    | lit _ => cases h
    | str _ => cases h
    | proj _ _ _ => cases h

theorem elimCtors_ok {env : Env} {ns : List Nat} {np : Nat} {lv : List Level} :
    (cs : List (Prod Nat Expr)) → (st : ElimSt) → (r : Prod (List (Prod Nat Expr)) ElimSt) →
    elimCtors env ns np lv cs st = .some r → AuxsOK env np st.aux → AuxsOK env np r.2.aux := by
  intro cs
  induction cs with
  | nil => intro st r h hs; cases h; exact hs
  | cons c cs ih =>
    intro st r h hs
    unfold elimCtors at h
    revert h
    split
    · intro h; cases h
    · rename_i p hp
      split
      · intro h; cases h
      · rename_i q hq
        split
        · intro h; cases h
        · rename_i w hw
          intro h; cases h
          exact ih _ _ hw (repl_ok (peelN_length np c.2 p hp) _ _ _ _ hq hs)

theorem elimLoop_ok {env : Env} {ns : List Nat} {np : Nat} {lv : List Level} :
    (fuel : Nat) → (st st' : ElimSt) →
    elimLoop env ns np lv fuel st = .some st' → AuxsOK env np st.aux → AuxsOK env np st'.aux := by
  intro fuel
  induction fuel with
  | zero => intro st st' h _; cases h
  | succ fuel ih =>
    intro st st' h hs
    unfold elimLoop at h
    revert h
    split
    · intro h; cases h; exact hs
    · split
      · intro h; cases h
      · rename_i q hq
        intro h
        exact ih _ _ h (elimCtors_ok _ _ _ hq hs)

/-- Every auxiliary type of an elimination records its occurrence over the
block's `np` parameter binders. -/
theorem elimNested_auxOK {env : Env} {L np : Nat} {ts : List IndType} {E : Elim}
    (h : elimNested env L np ts = .some E) : AuxsOK env np E.aux := by
  unfold elimNested at h
  revert h
  split
  · intro h; cases h
  · rename_i st hst
    intro h; cases h
    exact elimLoop_ok _ _ _ hst (fun k a ha => by cases ha)

/-! ## Restoration keeps terms closed -/

/-- Every template of the restorer is closed below the block's parameters. -/
def TableClosed (R : Restorer) : Prop :=
  ∀ (c : Nat) (x : AuxName), lookupAux c R.table = .some x → Expr.closedN R.np x.tpl = true

theorem length_ltake' {α : Type} : (n : Nat) → (l : List α) → n ≤ List.length l → List.length (ltake n l) = n := by
  intro n
  induction n with
  | zero => intro l _; rfl
  | succ n ih =>
    intro l h
    cases l with
    | nil => exact absurd h (by show ¬(n + 1 ≤ 0); omega)
    | cons x xs =>
      show List.length (ltake n xs) + 1 = n + 1
      rw [ih xs (by have : n + 1 ≤ List.length xs + 1 := h; omega)]

theorem closedN_instRev : (ps : List Expr) → (k : Nat) → AllClosedN k ps → (e : Expr) →
    Expr.closedN (List.length ps + k) e = true → Expr.closedN k (Expr.instRev ps e) = true := by
  intro ps
  induction ps with
  | nil => intro k _ e h; rw [Nat.zero_add] at h; exact h
  | cons p ps ih =>
    intro k hps e h
    exact ih k hps.2 _ (closedN_instN p k hps.1 e (List.length ps) h)

theorem restoreSp_closed {R : Restorer} (hR : TableClosed R) : (e : Expr) → (k : Nat) → (args : List Expr) →
    AllClosedN k args → Expr.closedN k e = true → Expr.closedN k (restoreSp R e args) = true := by
  intro e
  induction e with
  | bvar i => intro k args ha he; exact closedN_apps k args _ he ha
  | sort l => intro k args ha he; exact closedN_apps k args _ he ha
  | lit n => intro k args ha he; exact closedN_apps k args _ he ha
  | str t => intro k args ha he; exact closedN_apps k args _ he ha
  | const c ls =>
    intro k args ha _
    show Expr.closedN k (restoreHead R c ls args) = true
    unfold restoreHead
    split
    · exact closedN_apps k args _ rfl ha
    · rename_i x hx
      by_cases hb : Nat.ble R.np (List.length args) = true
      · rw [if_pos hb]
        apply closedN_apps k _ _ _ (AllClosedN.ldrop _ _ ha)
        apply closedN_instRev _ k (AllClosedN.ltake _ _ ha)
        rw [length_ltake' _ _ (Nat.le_of_ble_eq_true _ _ hb), Expr.closedN_instL]
        exact Expr.closedN_mono _ _ _ (hR c x hx) (by omega)
      · rw [if_neg hb]
        exact closedN_apps k args _ rfl ha
  | app f a ihf iha =>
    intro k args ha he
    obtain ⟨h1, h2⟩ := band_true' he
    exact ihf k (.cons _ args) (And.intro (iha k .nil trivial h2) ha) h1
  | lam A b ihA ihb =>
    intro k args ha he
    obtain ⟨h1, h2⟩ := band_true' he
    exact closedN_apps k args _ (band_intro (ihA k .nil trivial h1) (ihb (k + 1) .nil trivial h2)) ha
  | pi A b ihA ihb =>
    intro k args ha he
    obtain ⟨h1, h2⟩ := band_true' he
    exact closedN_apps k args _ (band_intro (ihA k .nil trivial h1) (ihb (k + 1) .nil trivial h2)) ha
  | letE T v b ihT ihv ihb =>
    intro k args ha he
    obtain ⟨h12, h3⟩ := band_true' he
    obtain ⟨h1, h2⟩ := band_true' h12
    exact closedN_apps k args _
      (band_intro (band_intro (ihT k .nil trivial h1) (ihv k .nil trivial h2)) (ihb (k + 1) .nil trivial h3)) ha
  | proj s i e ih =>
    intro k args ha he
    exact closedN_apps k args (.proj s i (restoreSp R e .nil)) (ih k .nil trivial he) ha

theorem restore_closed {R : Restorer} (hR : TableClosed R) {k : Nat} {e : Expr} (h : Expr.closedN k e = true) :
    Expr.closedN k (restore R e) = true :=
  restoreSp_closed hR e k .nil trivial h

theorem restoreRule_rhs (R : Restorer) (r : RecRule) : (restoreRule R r).rhs = restore R r.rhs := by
  unfold restoreRule
  split <;> rfl

theorem restoreConsts_closed {R : Restorer} (hR : TableClosed R) (orig : List Nat) :
    (ps : List (Prod Nat ConstInfo)) → AllClosed ps → AllClosed (restoreConsts R orig ps) := by
  intro ps
  induction ps with
  | nil => intro _; trivial
  | cons p ps ih =>
    intro h
    unfold restoreConsts
    split
    · refine ⟨⟨restore_closed hR h.1.type, h.1.value, ?_⟩, ih h.2⟩
      intro ri hk j rule hr
      cases hpk : p.2.kind with
      | recursor ri0 =>
        have hk' : restoreKind R orig p.2.kind = .recursor ri := hk
        rw [hpk] at hk'
        cases hk'
        obtain ⟨r, hr', e⟩ := get?_map_inv hr
        rw [e, restoreRule_rhs]
        exact restore_closed hR (h.1.rules ri0 hpk j r hr')
      | induct _ _ _ _ _ _ =>
        have hk' : restoreKind R orig p.2.kind = .recursor ri := hk
        rw [hpk] at hk'
        cases hk'
      | ax => have hk' : restoreKind R orig p.2.kind = .recursor ri := hk; rw [hpk] at hk'; cases hk'
      | defn => have hk' : restoreKind R orig p.2.kind = .recursor ri := hk; rw [hpk] at hk'; cases hk'
      | thm => have hk' : restoreKind R orig p.2.kind = .recursor ri := hk; rw [hpk] at hk'; cases hk'
      | opq => have hk' : restoreKind R orig p.2.kind = .recursor ri := hk; rw [hpk] at hk'; cases hk'
      | ctor _ _ _ _ => have hk' : restoreKind R orig p.2.kind = .recursor ri := hk; rw [hpk] at hk'; cases hk'
      | quot _ => have hk' : restoreKind R orig p.2.kind = .recursor ri := hk; rw [hpk] at hk'; cases hk'
    · exact ih h.2

theorem lookupAux_get {c : Nat} : (as : List AuxName) → {x : AuxName} → lookupAux c as = .some x →
    ∃ k, List.get? as k = .some x := by
  intro as
  induction as with
  | nil => intro x h; cases h
  | cons a as ih =>
    intro x h
    unfold lookupAux at h
    by_cases hb : Nat.beq a.name c = true
    · rw [if_pos hb] at h; exact ⟨0, h⟩
    · rw [if_neg hb] at h
      obtain ⟨k, hk⟩ := ih h
      exact ⟨k + 1, hk⟩

/-- An entry of the table comes from an auxiliary type, and its template is
`t.{lvls} ds` with that type's `lvls` and `ds`. -/
theorem auxTable_get : (as : List AuxD) → (j : Nat) → (x : AuxName) → List.get? (auxTable as) j = .some x →
    ∃ (k : Nat) (a : AuxD), List.get? as k = .some a ∧
      ((x.tpl = a.occ ∧ x.target = a.induct) ∨ ∃ (q : Prod Nat Nat) (i : Nat), List.get? a.ctors i = .some q ∧
        x.tpl = Expr.apps (.const q.2 a.lvls) a.ds ∧ x.target = q.2) := by
  intro as
  induction as with
  | nil => intro j x h; cases h
  | cons a as ih =>
    intro j x h
    cases j with
    | zero => cases h; exact ⟨0, a, rfl, Or.inl ⟨rfl, rfl⟩⟩
    | succ j =>
      cases get?_append_inv _ _ j x h with
      | inl h1 =>
        obtain ⟨q, hq, e⟩ := get?_map_inv h1
        rw [e]
        exact ⟨0, a, rfl, Or.inr ⟨q, j, hq, rfl, rfl⟩⟩
      | inr h2 =>
        obtain ⟨i, _, hi⟩ := h2
        obtain ⟨k, a', hk, hx⟩ := ih i x hi
        exact ⟨k + 1, a', hk, hx⟩

theorem closedN_const_apps {k : Nat} {c : Nat} {ls : List Level} {ds : List Expr} (h : AllClosedN k ds) :
    Expr.closedN k (Expr.apps (.const c ls) ds) = true := closedN_apps k ds _ rfl h

/-- The constants a nested block adds are closed. -/
theorem NestedOK.allClosed {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (h : NestedOK env L np ts rs E b) : AllClosed (nestedConsts ts rs E b L) := by
  apply restoreConsts_closed _ _ _ h.block.allClosed
  intro c x hx
  obtain ⟨j, hj⟩ := lookupAux_get _ hx
  obtain ⟨k, a, hk, hxa⟩ := auxTable_get E.aux j x hj
  obtain ⟨⟨pbs, hpl, hpc⟩, _, _⟩ := elimNested_auxOK h.elim k a hk
  obtain ⟨T, hT⟩ := h.gen.occs k a hk
  have hc := HasType.closed0 hT
  rw [hpc] at hc
  obtain ⟨_, hc'⟩ := closedN_lams_inv _ 0 _ hc
  rw [Nat.zero_add, hpl] at hc'
  obtain ⟨_, hds⟩ := closedN_apps_inv np _ _ hc'
  show Expr.closedN (List.length b.params) x.tpl = true
  rw [h.block.nparams]
  cases hxa with
  | inl h1 => rw [h1.1]; exact closedN_const_apps hds
  | inr h2 => obtain ⟨q, i, _, e, _⟩ := h2; rw [e]; exact closedN_const_apps hds

/-! ## Replay -/

theorem DeclOK.closed {env env' : Env} {d : Decl} (h : DeclOK env d env') (hc : Env.Closed env) : Env.Closed env' := by
  cases h with
  | ax _ hT => exact hc.cons (constClosedAll_plain (HasType.closed0 hT) (fun _ e => by cases e)).closed
  | defn _ hT hv =>
    exact hc.cons ⟨HasType.closed0 hT, fun v e => by cases e; exact HasType.closed0 hv,
      fun _ e => by cases e⟩
  | thm _ hT hv =>
    exact hc.cons ⟨HasType.closed0 hT, fun v e => by cases e; exact HasType.closed0 hv,
      fun _ e => by cases e⟩
  | opq _ hT _ => exact hc.cons (constClosedAll_plain (HasType.closed0 hT) (fun _ e => by cases e)).closed
  | ind hi => exact Env.Closed.pushAll _ hc hi.allClosed
  | nindMutual _ _ hi => exact Env.Closed.pushAll _ hc hi.allClosed
  | nind hn => exact Env.Closed.pushAll _ hc hn.allClosed
  | quot _ =>
    apply Env.Closed.pushAll _ hc
    exact ⟨constClosedAll_plain rfl (fun _ e => by cases e), constClosedAll_plain rfl (fun _ e => by cases e),
      constClosedAll_plain rfl (fun _ e => by cases e), constClosedAll_plain rfl (fun _ e => by cases e), trivial⟩

/-- Replay builds closed environments from closed ones. -/
theorem Replays.closed {env env' : Env} {ds : List Decl} (h : Replays env ds env') (hc : Env.Closed env) :
    Env.Closed env' := by
  induction h with
  | nil => exact hc
  | cons hd _ ih => exact ih (DeclOK.closed hd hc)

/-- Every environment replayed from the empty one is closed, so weakening,
substitution and context conversion hold in it unconditionally. -/
theorem Replays.closed_nil {env' : Env} {ds : List Decl} (h : Replays .nil ds env') : Env.Closed env' :=
  Replays.closed h Env.Closed.nil

end Selfcheck

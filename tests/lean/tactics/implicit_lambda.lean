-- Implicit lambdas (Lean's `useImplicitLambda`): against an expected type
-- whose whnf starts with an implicit or instance-implicit binder, the
-- leading non-explicit binders are introduced before elaborating the term.

-- Behind a definition: the expected type is put in whnf (default
-- transparency), so `fun _ _ =>` gets the implicit `m` introduced first.
def ImpP (n : Nat) : Prop := ∀ {m : Nat}, m = n → n = m → True

theorem impP_term (n : Nat) : ImpP n := fun _ _ => True.intro
theorem impP_exact (n : Nat) : ImpP n := by exact fun _ _ => True.intro
theorem impP_intro (n : Nat) : ImpP n := by
  intro m h1 h2
  exact True.intro

def ImpQ (n : Nat) : Prop := ∀ {m : Nat}, m = n → True

theorem impQ_all : ∀ n, ImpQ n := by
  intro n
  exact fun _ => True.intro

theorem impQ_refine : ∀ n, ImpQ n := by
  refine fun n => ?_
  exact fun _ => True.intro

theorem impQ_and : ImpQ 0 ∧ ImpQ 1 := ⟨fun _ => True.intro, fun _ => True.intro⟩

-- Instance-implicit binders are introduced too, and once started the
-- introduction continues through strict-implicit binders.
def ImpR : Prop := ∀ {m : Nat} [Inhabited Nat] ⦃k : Nat⦄, m = k → True
theorem impR : ImpR := fun _ => True.intro

-- As an argument: the expected type of the argument drives it.
def useImp (h : ∀ {a : Nat}, a = a → Nat) : Nat := h (a := 0) rfl
example : useImp (fun _ => 3) = 3 := rfl

-- The minor premises of a recursor with implicit fields.
inductive EvI : Nat → Prop where
  | zero : EvI 0
  | step {n : Nat} : EvI n → EvI (n + 2)
theorem evI_le (n : Nat) (h : EvI n) : 0 ≤ n :=
  EvI.rec (motive := fun n _ => 0 ≤ n) (Nat.zero_le 0) (fun _ _ => Nat.zero_le _) h

-- Ways to disable it: `@fun`, `fun {…}`, `no_implicit_lambda%`.
def ImpS : Prop := ∀ {a : Nat}, a = a → True
theorem impS_at : ImpS := @fun _ _ => True.intro
theorem impS_brace : ImpS := fun {_} _ => True.intro
theorem impS_no : ImpS := no_implicit_lambda% (fun _ _ => True.intro)

-- A `by` block sees the binder in the goal (Lean blocks implicit lambdas
-- for `by`), so `intro` introduces it.
theorem impS_by : ∀ {a : Nat}, a = a → a = a := by
  intro a h
  exact h

-- A type ascription is elaborated against its own type.
theorem impS_ascr : ImpS := (fun _ => True.intro : ImpS)

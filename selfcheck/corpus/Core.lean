/-!
Corpus for the reference checker: the core type theory only (no
inductive types, so no Prelude). Checked with `--no-stdlib`.
-/

universe u v w

axiom N : Type
axiom N.zero : N
axiom N.succ : N → N
axiom Eq' {α : Sort u} : α → α → Prop
axiom Eq'.refl {α : Sort u} (a : α) : Eq' a a

/-! Polymorphism and delta. -/

def id' {α : Sort u} (a : α) : α := a
def comp {α : Sort u} {β : Sort v} {γ : Sort w} (f : β → γ) (g : α → β) : α → γ := fun x => f (g x)
def const' {α : Sort u} {β : Sort v} (a : α) (_ : β) : α := a
theorem compId (f : N → N) : Eq' (comp id' f) f := Eq'.refl f
theorem constApp : Eq' (const' N.zero (N.succ N.zero)) N.zero := Eq'.refl N.zero

/-! Church numerals: beta and delta at scale. -/

def CN : Type 1 := (α : Type) → (α → α) → α → α
def c0 : CN := fun _ _ z => z
def csucc (n : CN) : CN := fun α s z => s (n α s z)
def cadd (m n : CN) : CN := fun α s z => m α s (n α s z)
def cmul (m n : CN) : CN := fun α s z => m α (n α s) z
def c2 : CN := csucc (csucc c0)
def c3 : CN := csucc c2
def c4 : CN := csucc (csucc c2)
theorem two_two : Eq' (cadd c2 c2) c4 := Eq'.refl c4
theorem two_three : Eq' (cmul c2 c3) (cadd c3 c3) := Eq'.refl _
def toN (n : CN) : N := n N N.succ N.zero
theorem toN4 : Eq' (toN c4) (N.succ (N.succ (N.succ (N.succ N.zero)))) := Eq'.refl _
theorem mul_toN : Eq' (toN (cmul c3 c4)) (toN (cadd (cmul c2 c4) c4)) := Eq'.refl _

/-! `let`: zeta and let-bound locals (zeta-delta). -/

def letTest : N := let y := N.succ N.zero; N.succ y
theorem letEq : Eq' letTest (N.succ (N.succ N.zero)) := Eq'.refl _
def letType : Type := let T := N; T → T
def letFun : letType := fun x => N.succ x
theorem letDep (x : N) : (let T := N; Eq' (id' (α := T) x) x) := Eq'.refl x

/-! Proof irrelevance and eta. -/

axiom P : Prop
axiom p1 : P
axiom p2 : P
axiom Q : P → Prop
theorem irrel (h : Q p1) : Q p2 := h
axiom R : (N → N) → Prop
theorem eta (f : N → N) (h : R f) : R (fun x => f x) := h
theorem etaBack (f : N → N) (h : R (fun x => f x)) : R f := h
axiom R2 : (N → N → N) → Prop
theorem eta2 (f : N → N → N) (h : R2 f) : R2 (fun x y => f x y) := h

/-! Universes: `imax`, `max`, impredicativity. -/

def Arr (α : Sort u) (β : Sort v) : Sort (imax u v) := α → β
def Arr2 (α : Type u) (β : Type v) : Type (max u v) := α → β
def useArr : Arr N N := N.succ
def PropArr (α : Sort u) : Prop := α → P
def allP : Prop := (α : Type 3) → α → P
def idType : Type 1 := (α : Type) → α → α
def polyId : idType := fun _ a => a
def Lift (α : Sort u) : Sort (max u v + 1) := Sort (max u v)
theorem impred (h : (α : Type) → α → P) : P := h N N.zero

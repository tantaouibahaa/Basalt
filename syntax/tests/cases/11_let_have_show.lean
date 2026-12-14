def compute (x : Nat) : Nat :=
  let y := x + 1
  let z : Nat := y * 2
  let f (n : Nat) := n + z
  f y

def semis (x : Nat) : Nat := let a := x; let b := a + a; b * b

theorem have_term (p q : Prop) (hp : p) (hq : q) : p ∧ q :=
  have h₁ : p := hp
  have h₂ : q := hq
  ⟨h₁, h₂⟩

theorem show_from (p : Prop) (hp : p) : p :=
  show p from hp

theorem show_by (n : Nat) : n + 0 = n :=
  show n + 0 = n by simp

theorem have_anon (p : Prop) (hp : p) : p :=
  have : p := hp
  this

def letPattern (p : Nat × Nat) : Nat :=
  let (a, b) := p
  a + b

theorem dite (n : Nat) : n = n :=
  if h : n = 0 then h ▸ rfl else rfl

def ite (n : Nat) : String :=
  if n = 0 then "zero" else if n = 1 then "one" else "many"

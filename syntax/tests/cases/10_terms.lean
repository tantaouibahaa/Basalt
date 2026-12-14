def compose {α β γ : Type} (g : β → γ) (f : α → β) : α → γ := fun x => g (f x)

def twice (f : Nat → Nat) : Nat → Nat := f ∘ f

def pairSum : Nat × Nat → Nat := fun (a, b) => a + b

def swap {α β : Type} : α × β → β × α
  | (a, b) => (b, a)

def lambdaSyntax := λ (x : Nat) {y : Nat} => x + y

def idExplicit := @id Nat 3

def strs : List String := ["hello", "wo\"rld", "tab\there", "nl\n"]

def chars : List Char := ['a', '\n', '\'', 'λ']

def hexes : List Nat := [0xff, 0b1010, 0o17, 42]

def holes : Nat := (_ : Nat) + 1

def subtypeEx : { n : Nat // n > 0 } := ⟨1, Nat.one_pos⟩

def anonymous : Nat × Nat × Nat := ⟨1, 2, 3⟩

def projections (p : Nat × Nat) : Nat := p.1 + p.2 + (p.1, p.2).fst

def piType : (n : Nat) → Fin (n + 1) := fun n => ⟨0, Nat.succ_pos n⟩

def implicitPi : {α : Type} → α → α := fun a => a

def sorts : List (Type 1) := [Type, Prop, Sort 1]

def univ.{u, v} (α : Sort u) (β : Sort v) : Sort (max 1 u v) := PProd α β

def pipeline (xs : List Nat) : Nat :=
  xs |>.map (· + 1) |>.foldl (· + ·) 0

def dollar (xs : List Nat) : Nat := List.length $ List.map (fun x => x * 2) xs

def backPipe (xs : List Nat) : Nat := List.sum <| xs.map fun x => x + 1

def forward (n : Nat) : Nat := n |> Nat.succ |> Nat.succ

def assumptionEx (h : 1 = 1) : 1 = 1 := ‹1 = 1›

def namedArgs := Nat.lt_irrefl (n := 3)

def typeStar (α : Type*) (x : α) : α := x

def quoted («my var» : Nat) : Nat := «my var» + 1

def syntheticHole : Nat := ?m

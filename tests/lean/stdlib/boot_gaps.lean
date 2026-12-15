-- Small elaborator gaps met while proving pt-os's boot path.
import NatLemmas

-- `include`: a section variable is a parameter of every following
-- declaration, used or not; `omit` undoes it.
section Include
variable (n : Nat) (h : n = 3)
include h

theorem uses_nothing : True := trivial
theorem uses_h_by_tactic : n + 1 = 4 := by omega

omit h

theorem without_h : n = n := rfl
end Include

example : uses_nothing 3 rfl = True.intro := rfl
example : without_h 5 = rfl := rfl

-- An instance-implicit variable is included with the variables its type
-- mentions; `omit` stops that.
section Omit
variable {α : Type} [inst : Inhabited α] (a : α)
theorem with_inst : a = a := rfl
omit inst
theorem without_inst : a = a := rfl
end Omit

example : @with_inst Nat ⟨0⟩ 1 = rfl := rfl
example : @without_inst Nat 1 = rfl := rfl

-- The term `trivial : True`, and the tactic.
example : True := trivial
example : True ∧ 1 = 1 := ⟨trivial, rfl⟩
example : True ∧ 1 = 1 := by trivial
example (b : Bool) : b = b := by cases b <;> trivial

-- Anonymous-constructor patterns in `fun` and `match` before the type of
-- the matched value is known (`List.map`'s function comes before the list).
structure Pt where
  x : Nat
  y : Nat

def sums (l : List Pt) : List Nat := l.map fun ⟨a, b⟩ => a + b
def sums' (l : List Pt) : List Nat := l.map fun p => match p with
  | ⟨a, b⟩ => a + b
def firsts (l : List (Nat × Bool)) : List Nat := l.map fun ⟨a, _⟩ => a

example : sums [⟨1, 2⟩, ⟨3, 4⟩] = [3, 7] := rfl
example : sums' [⟨1, 2⟩, ⟨3, 4⟩] = [3, 7] := rfl
example : firsts [(1, true), (2, false)] = [1, 2] := rfl

-- `omega` reads `2 ^ k` with a literal `k` as a numeral, also as a divisor.
example (x : Nat) (h : x < 2 ^ 12) : x < 4096 := by omega
example (x : Nat) (h : x % 2 ^ 12 = 5) : x % 4096 = 5 := by omega
example (x : Nat) : x % 2 ^ 12 < 4096 := by omega
example (x : Nat) (h : x < 2 ^ 64) : x / 2 ^ 12 < 2 ^ 52 := by omega
example (x : Nat) : x / 2 ^ 12 * 4096 ≤ x := by omega
example (x : Nat) (h : x < 2 ^ (3 + 1)) : x < 16 := by omega

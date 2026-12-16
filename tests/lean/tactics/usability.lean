/-! Lean forms: selective, hiding and renaming `open`, `rotate_left` /
`rotate_right`, `where` auxiliary definitions, `deriving DecidableEq` on
enumerations, scoped and local instances, and `#print axioms`. -/

namespace Geo
def double (n : Nat) : Nat := 2 * n
def triple (n : Nat) : Nat := 3 * n
theorem double_two : double 2 = 4 := rfl
end Geo

section
open Geo (double)
example : double 3 = 6 := rfl
end

section
open Geo hiding triple
example : double 1 = 2 := rfl
example : Geo.triple 1 = 3 := rfl
end

section
open Geo renaming triple → thrice
example : thrice 2 = 6 := rfl
end

-- `rotate_left` / `rotate_right`.
example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · exact hq
  · exact hr
  · exact hp

example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  refine ⟨?_, ?_, ?_⟩
  rotate_right 2
  · exact hq
  · exact hr
  · exact hp

-- `where` auxiliary definitions.
def sumSquares (n : Nat) : Nat := go n 0
where
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc + (k + 1) * (k + 1))

example : sumSquares 3 = 14 := rfl

theorem sumSquares_zero : sumSquares 0 = 0 := aux
where
  aux : sumSquares 0 = 0 := rfl

-- Decidable equality on enumerations used in specifications.
inductive Mode where
  | user | kernel | hyp
  deriving DecidableEq

def privileged (m : Mode) : Bool := decide (m ≠ Mode.user)

example : privileged Mode.kernel = true := by decide
example : Mode.user ≠ Mode.hyp := by decide

-- Scoped and local instances.
class Default' (α : Type) where
  val : α

namespace Fallback
scoped instance (priority := low) natDefault : Default' Nat := ⟨7⟩
end Fallback

section
open Fallback
example : (Default'.val : Nat) = 7 := rfl
end

section
open scoped Fallback
example : (Default'.val : Nat) = 7 := rfl
end

def nine : Default' Nat := ⟨9⟩

section
attribute [local instance] nine
example : (Default'.val : Nat) = 9 := rfl
end

#print axioms Geo.double_two

-- Namespaces, sections, variables, universes, open, notation.

namespace Foo
def bar : Nat := 1
namespace Baz
def qux : Nat := bar + 1
end Baz
theorem qux_eq : Baz.qux = 2 := rfl
end Foo

example : Foo.Baz.qux = 2 := rfl

section
open Foo
example : bar = 1 := rfl
end

open Foo.Baz in
example : True := True.intro

section Vars
variable {α : Type u} (xs : List α)

def myLen : Nat := xs.length

theorem myLen_nil : myLen ([] : List α) = 0 := rfl
end Vars

#check @myLen

section Univ
universe w
def idW {α : Sort w} (a : α) : α := a
end Univ

def poly.{a} (α : Sort a) (x : α) : α := x
example : poly Nat 3 = 3 := rfl

-- Auto-bound universe names.
def autoU (α : Type v) (x : α) : α := x

notation:50 a " ≈≈ " b => Eq a b
example : (1 : Nat) ≈≈ 1 := rfl

infixr:67 " ::: " => List.cons
example : (1 ::: 2 ::: []) = [1, 2] := rfl

prefix:max "√" => Nat.succ
example : √3 = 4 := rfl

def Nat.double (n : Nat) : Nat := n + n
example : (3 : Nat).double = 6 := rfl

theorem protected_demo : Nat.add 1 2 = 3 := rfl

#check Nat.add_comm
#reduce (fun x => x + 2) 3
#reduce [1, 2] ++ [3]

-- A binder shadows the declaration being defined (term mode).
theorem shadowT (shadowT b : Nat) (h : shadowT = b) : shadowT = b := (h : shadowT = b)
def shadowD (shadowD : Nat) : Nat := shadowD + 1
example : shadowD 2 = 3 := rfl

-- A binder inside a `match` arm shadows a pattern variable of the same name.
def shadowPat : Nat → Nat → Nat
  | a => fun a => a

example : shadowPat 1 2 = 2 := rfl

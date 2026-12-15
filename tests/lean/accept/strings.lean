-- String and character literals. `"hi"` elaborates to the kernel's
-- expansion `String.mk [Char.mk 104 (Eq.refl true), Char.mk 105 (Eq.refl true)]`
-- (DESIGN.md §9b), so both checkers replay it like any other term.

def greeting : String := "hello"

example : greeting = String.mk ['h', 'e', 'l', 'l', 'o'] := rfl
example : greeting.length = 5 := rfl
example : "" = String.mk [] := rfl
example : "ab" ++ "c" = "abc" := rfl
example : "ab".push 'c' = "abc" := rfl
example : "héllo, ∀ 🦀".length = 10 := rfl
example : 'a'.toNat = 97 := rfl
example : '∀'.val = 8704 := rfl
example : "a\tb\n".toList = ['a', '\t', 'b', '\n'] := rfl

-- Equality is decidable.
example : "abc" ≠ "abd" := of_decide_eq_true rfl
example : ("abc" = "abc") := of_decide_eq_true rfl
example : 'x' ≠ 'y' := of_decide_eq_true rfl

-- The boundary code points are valid characters.
example : '\uD7FF'.val = 0xD7FF := rfl
example : '\uE000'.val = 0xE000 := rfl
example : Char := Char.mk 0x10FFFF (Eq.refl true)
example : Nat.isValidChar 0xD7FF := Eq.refl true

def firstChar : String → Option Char
  | ⟨[]⟩ => Option.none
  | ⟨c :: _⟩ => Option.some c

example : firstChar "xyz" = Option.some 'x' := rfl

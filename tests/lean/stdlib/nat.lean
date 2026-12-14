-- The Nat lemmas behind the machine-integer library.
import NatLemmas

open Nat

example (a b : Nat) (h : 0 < b) : a % b < b := mod_lt a h
example (a b n : Nat) : (a + b) % n = (a % n + b % n) % n := add_mod a b n
example (a b n : Nat) : (a * b) % n = (a % n) * (b % n) % n := mul_mod a b n
example (a n : Nat) : a % n % n = a % n := mod_mod a n
example (m n k : Nat) : m / n / k = m / (n * k) := div_div_eq_div_mul m n k
example (x : Nat) : x % 2 ^ 64 % 2 ^ 32 = x % 2 ^ 32 := mod_two_pow_mod_two_pow x (by decide)
example (n : Nat) : n < 2 ^ n := lt_two_pow n
example (m n : Nat) : 2 ^ (m + n) = 2 ^ m * 2 ^ n := pow_add 2 m n
example (x y : Nat) : x &&& y = y &&& x := land_comm x y
example (x y z : Nat) : x ^^^ y ^^^ z = x ^^^ (y ^^^ z) := xor_assoc x y z
example (x y z : Nat) : x ||| y ||| z = x ||| (y ||| z) := lor_assoc x y z
example (x : Nat) : x ^^^ x = 0 := xor_self x
example (x : Nat) : x &&& 0 = 0 := land_zero x
example (x y : Nat) (hx : x < 2 ^ 8) (hy : y < 2 ^ 8) : x ||| y < 2 ^ 8 := lor_lt_two_pow hx hy
example (x y i : Nat) : testBit (x &&& y) i = (testBit x i && testBit y i) := testBit_land x y i
example (x y i : Nat) : testBit (x ^^^ y) i = _root_.xor (testBit x i) (testBit y i) := testBit_xor x y i

-- Uniqueness of division, used with `omega` for the linear part.
theorem div_example (n : Nat) : (4 * n + 3) / 4 = n ∧ (4 * n + 3) % 4 = 3 :=
  div_mod_unique (by decide) (by omega)

example : testBit 0b1010 1 = true := by decide
example : testBit 0b1010 2 = false := by decide
example : (0xf0f0 &&& 0xff00) = 0xf000 := by decide

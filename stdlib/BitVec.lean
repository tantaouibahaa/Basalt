/-!
# Bit vectors

`BitVec w` is Lean's structure over `Fin (2 ^ w)` (`BitVec.ofFin`). Every
operation is defined by its value `toNat` through `Nat` operations the
kernel accelerates (`+`, `-`, `*`, `/`, `%`, `^`, `&&&`, `|||`, `^^^`,
`<<<`, `>>>`), so `decide` and `rfl` evaluate 64-bit facts directly.

Conventions (ARM64 where it matters):
* `udiv x 0 = 0`, `umod x 0 = x` (Lean's);
* `sdiv` truncates toward zero, `sdiv x 0 = 0` and
  `sdiv INT_MIN (-1) = INT_MIN` (ARM64 `sdiv`, Lean's `BitVec.sdiv`);
* shifts by `≥ w` give `0` (`<<<`, `>>>`) or the sign (`sshiftRight`);
  ARM64's register-shift forms reduce the amount mod `w` first, which the
  instruction model does explicitly;
* `adc x y c` is ARM's `AddWithCarry`: the sum and the `NZCV` flags.
-/

import Fin
import Int

structure BitVec (w : Nat) where
  ofFin ::
  toFin : Fin (2 ^ w)

namespace BitVec

/-- The value as a natural number, below `2 ^ w`. -/
def toNat {w : Nat} (x : BitVec w) : Nat := x.toFin.val

theorem isLt {w : Nat} (x : BitVec w) : x.toNat < 2 ^ w := x.toFin.isLt

/-- The bit vector with value `n`, given `n < 2 ^ w`. -/
def ofNatLt {w : Nat} (n : Nat) (h : n < 2 ^ w) : BitVec w := ⟨⟨n, h⟩⟩

/-- `n mod 2 ^ w`. -/
def ofNat (w n : Nat) : BitVec w := ofNatLt (n % 2 ^ w) (Nat.mod_two_pow_lt n w)

instance instOfNat {w n : Nat} : OfNat (BitVec w) n := ⟨BitVec.ofNat w n⟩

instance instInhabited {w : Nat} : Inhabited (BitVec w) := ⟨BitVec.ofNat w 0⟩

theorem toNat_ofNatLt {w : Nat} (n : Nat) (h : n < 2 ^ w) : (ofNatLt n h : BitVec w).toNat = n := rfl

theorem toNat_ofNat (w n : Nat) : (BitVec.ofNat w n).toNat = n % 2 ^ w := rfl

theorem toNat_ofFin {w : Nat} (x : Fin (2 ^ w)) : (ofFin x).toNat = x.val := rfl

theorem eq_of_toNat_eq {w : Nat} {x y : BitVec w} (h : x.toNat = y.toNat) : x = y := by
  cases x with
  | ofFin a =>
    cases y with
    | ofFin b =>
      have e : a = b := Fin.eq_of_val_eq h
      rw [e]

theorem toNat_eq {w : Nat} {x y : BitVec w} : x = y ↔ x.toNat = y.toNat :=
  ⟨fun h => congrArg toNat h, eq_of_toNat_eq⟩

theorem toNat_ne {w : Nat} {x y : BitVec w} : x ≠ y ↔ x.toNat ≠ y.toNat :=
  ⟨fun h e => h (eq_of_toNat_eq e), fun h e => h (congrArg toNat e)⟩

instance decEq {w : Nat} (x y : BitVec w) : Decidable (x = y) :=
  match Nat.decEq x.toNat y.toNat with
  | .isTrue h => .isTrue (eq_of_toNat_eq h)
  | .isFalse h => .isFalse (fun e => h (congrArg toNat e))

instance instBEq {w : Nat} : BEq (BitVec w) := ⟨fun x y => decide (x = y)⟩

theorem toNat_mod {w : Nat} (x : BitVec w) : x.toNat % 2 ^ w = x.toNat := Nat.mod_eq_of_lt x.isLt

theorem ofNat_toNat {w : Nat} (x : BitVec w) : BitVec.ofNat w x.toNat = x :=
  eq_of_toNat_eq (toNat_mod x)

theorem toNat_zero (w : Nat) : (0 : BitVec w).toNat = 0 := Nat.zero_mod _

theorem toNat_ofNat_of_lt {w n : Nat} (h : n < 2 ^ w) : (BitVec.ofNat w n).toNat = n := Nat.mod_eq_of_lt h

/-- All bits set: `2 ^ w - 1`. -/
def allOnes (w : Nat) : BitVec w := ofNatLt (2 ^ w - 1) (by have := Nat.two_pow_pos w; omega)

theorem toNat_allOnes (w : Nat) : (allOnes w).toNat = 2 ^ w - 1 := rfl

/-- Width-0 bit vectors are all equal. -/
theorem eq_nil (x : BitVec 0) : x = 0 := by
  apply eq_of_toNat_eq
  have := x.isLt
  rw [Nat.pow_zero] at this
  rw [toNat_zero]
  omega

/-! ## Arithmetic -/

protected def add {w : Nat} (x y : BitVec w) : BitVec w := .ofNat w (x.toNat + y.toNat)

/-- `x - y`, as Lean: `(2 ^ w - y) + x` modulo `2 ^ w`. -/
protected def sub {w : Nat} (x y : BitVec w) : BitVec w := .ofNat w ((2 ^ w - y.toNat) + x.toNat)

protected def neg {w : Nat} (x : BitVec w) : BitVec w := .ofNat w (2 ^ w - x.toNat)

protected def mul {w : Nat} (x y : BitVec w) : BitVec w := .ofNat w (x.toNat * y.toNat)

/-- Unsigned division; `udiv x 0 = 0` (ARM64 `udiv`). -/
def udiv {w : Nat} (x y : BitVec w) : BitVec w :=
  ofNatLt (x.toNat / y.toNat) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)

/-- Unsigned remainder; `umod x 0 = x`. -/
def umod {w : Nat} (x y : BitVec w) : BitVec w :=
  ofNatLt (x.toNat % y.toNat) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)

/-- Unsigned remainder (`umod`). -/
abbrev urem {w : Nat} (x y : BitVec w) : BitVec w := umod x y

instance instAdd {w : Nat} : Add (BitVec w) := ⟨BitVec.add⟩
instance instSub {w : Nat} : Sub (BitVec w) := ⟨BitVec.sub⟩
instance instNeg {w : Nat} : Neg (BitVec w) := ⟨BitVec.neg⟩
instance instMul {w : Nat} : Mul (BitVec w) := ⟨BitVec.mul⟩
instance instDiv {w : Nat} : Div (BitVec w) := ⟨udiv⟩
instance instMod {w : Nat} : Mod (BitVec w) := ⟨umod⟩

/-! ## Bitwise operations -/

protected def and {w : Nat} (x y : BitVec w) : BitVec w := ofNatLt (x.toNat &&& y.toNat) (Nat.land_lt_two_pow x.isLt y.isLt)

protected def or {w : Nat} (x y : BitVec w) : BitVec w := ofNatLt (x.toNat ||| y.toNat) (Nat.lor_lt_two_pow x.isLt y.isLt)

protected def xor {w : Nat} (x y : BitVec w) : BitVec w := ofNatLt (x.toNat ^^^ y.toNat) (Nat.xor_lt_two_pow x.isLt y.isLt)

/-- Complement: `2 ^ w - 1 - x` (equal to Lean's `allOnes ^^^ x`). -/
protected def not {w : Nat} (x : BitVec w) : BitVec w :=
  ofNatLt (2 ^ w - 1 - x.toNat) (by have := Nat.two_pow_pos w; omega)

instance instAndOp {w : Nat} : AndOp (BitVec w) := ⟨BitVec.and⟩
instance instOrOp {w : Nat} : OrOp (BitVec w) := ⟨BitVec.or⟩
instance instXor {w : Nat} : Xor (BitVec w) := ⟨BitVec.xor⟩
instance instComplement {w : Nat} : Complement (BitVec w) := ⟨BitVec.not⟩

/-! ## Shifts and rotations -/

/-- `x <<< n`: bits shifted out are lost. -/
def shiftLeft {w : Nat} (x : BitVec w) (n : Nat) : BitVec w := .ofNat w (x.toNat <<< n)

/-- Logical shift right. -/
def ushiftRight {w : Nat} (x : BitVec w) (n : Nat) : BitVec w :=
  ofNatLt (x.toNat >>> n) (Nat.shiftRight_lt x.isLt)

instance instHShiftLeftNat {w : Nat} : HShiftLeft (BitVec w) Nat (BitVec w) := ⟨shiftLeft⟩
instance instHShiftRightNat {w : Nat} : HShiftRight (BitVec w) Nat (BitVec w) := ⟨ushiftRight⟩
instance instHShiftLeft {w v : Nat} : HShiftLeft (BitVec w) (BitVec v) (BitVec w) := ⟨fun x y => shiftLeft x y.toNat⟩
instance instHShiftRight {w v : Nat} : HShiftRight (BitVec w) (BitVec v) (BitVec w) :=
  ⟨fun x y => ushiftRight x y.toNat⟩

/-! ## Bits -/

/-- Bit `i`, counting from the least significant bit (`false` beyond `w`). -/
def getLsbD {w : Nat} (x : BitVec w) (i : Nat) : Bool := x.toNat.testBit i

/-- Bit `i`, counting from the most significant bit (`false` beyond `w`). -/
def getMsbD {w : Nat} (x : BitVec w) (i : Nat) : Bool := decide (i < w) && x.getLsbD (w - 1 - i)

/-- The most significant bit (the sign bit). -/
def msb {w : Nat} (x : BitVec w) : Bool := x.getMsbD 0

/-- The value as a two's complement integer. -/
def toInt {w : Nat} (x : BitVec w) : Int :=
  if 2 * x.toNat < 2 ^ w then Int.ofNat x.toNat else Int.ofNat x.toNat - Int.ofNat (2 ^ w)

/-- `i mod 2 ^ w`. -/
def ofInt (w : Nat) (i : Int) : BitVec w := .ofNat w (Int.toNat (i % Int.ofNat (2 ^ w)))

/-- Arithmetic shift right: the sign bit is copied in. -/
def sshiftRight {w : Nat} (x : BitVec w) (n : Nat) : BitVec w :=
  if x.msb then ~~~((~~~x) >>> n) else x >>> n

/-- Rotate right by `n` (modulo `w`). -/
def rotateRight {w : Nat} (x : BitVec w) (n : Nat) : BitVec w :=
  (x >>> (n % w)) ||| (x <<< (w - n % w))

/-- Rotate left by `n` (modulo `w`). -/
def rotateLeft {w : Nat} (x : BitVec w) (n : Nat) : BitVec w :=
  (x <<< (n % w)) ||| (x >>> (w - n % w))

/-! ## Width changes -/

/-- Truncate or zero-extend to width `v` (Lean's `setWidth`). -/
def setWidth (v : Nat) {w : Nat} (x : BitVec w) : BitVec v := .ofNat v x.toNat

/-- Zero-extend (or truncate) to width `v`. -/
abbrev zeroExtend (v : Nat) {w : Nat} (x : BitVec w) : BitVec v := setWidth v x

/-- Truncate (or zero-extend) to width `v`. -/
abbrev truncate (v : Nat) {w : Nat} (x : BitVec w) : BitVec v := setWidth v x

/-- `len` bits of `x` starting at bit `start`. -/
def extractLsb' (start len : Nat) {w : Nat} (x : BitVec w) : BitVec len := .ofNat len (x.toNat >>> start)

/-- Bits `hi` down to `lo` of `x` (inclusive). -/
def extractLsb (hi lo : Nat) {w : Nat} (x : BitVec w) : BitVec (hi - lo + 1) := extractLsb' lo (hi - lo + 1) x

/-- Sign-extend (or truncate) to width `v`: the value with the same
`toInt`, modulo `2 ^ v`. -/
def signExtend (v : Nat) {w : Nat} (x : BitVec w) : BitVec v :=
  if 2 * x.toNat < 2 ^ w then .ofNat v x.toNat else .ofNat v (x.toNat + 2 ^ v - 2 ^ w)

/-- Concatenation: `x` is the high part. -/
def append {n m : Nat} (x : BitVec n) (y : BitVec m) : BitVec (n + m) :=
  ofNatLt (x.toNat * 2 ^ m + y.toNat) (by
    have hx := x.isLt
    have hy := y.isLt
    have h1 : x.toNat * 2 ^ m + 2 ^ m ≤ 2 ^ n * 2 ^ m := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hx
    rw [Nat.pow_add]
    omega)

instance instHAppend {n m : Nat} : HAppend (BitVec n) (BitVec m) (BitVec (n + m)) := ⟨append⟩

/-! ## Comparisons -/

/-- Unsigned `<`. -/
def ult {w : Nat} (x y : BitVec w) : Bool := decide (x.toNat < y.toNat)

/-- Unsigned `≤`. -/
def ule {w : Nat} (x y : BitVec w) : Bool := decide (x.toNat ≤ y.toNat)

/-- Signed `<`. -/
def slt {w : Nat} (x y : BitVec w) : Bool := decide (x.toInt < y.toInt)

/-- Signed `≤`. -/
def sle {w : Nat} (x y : BitVec w) : Bool := decide (x.toInt ≤ y.toInt)

instance instLT {w : Nat} : LT (BitVec w) := ⟨fun x y => x.toNat < y.toNat⟩
instance instLE {w : Nat} : LE (BitVec w) := ⟨fun x y => x.toNat ≤ y.toNat⟩

instance decLt {w : Nat} (x y : BitVec w) : Decidable (x < y) := Nat.decLt x.toNat y.toNat
instance decLe {w : Nat} (x y : BitVec w) : Decidable (x ≤ y) := Nat.decLe x.toNat y.toNat

/-! ## Signed division -/

/-- Signed division truncating toward zero, as ARM64 `sdiv`:
`sdiv x 0 = 0`, `sdiv INT_MIN (-1) = INT_MIN`. -/
def sdiv {w : Nat} (x y : BitVec w) : BitVec w :=
  match x.msb, y.msb with
  | false, false => udiv x y
  | false, true => -(udiv x (-y))
  | true, false => -(udiv (-x) y)
  | true, true => udiv (-x) (-y)

/-- Remainder of `sdiv` (sign of the dividend); `srem x 0 = x`. -/
def srem {w : Nat} (x y : BitVec w) : BitVec w :=
  match x.msb, y.msb with
  | false, false => umod x y
  | false, true => umod x (-y)
  | true, false => -(umod (-x) y)
  | true, true => -(umod (-x) (-y))

/-! ## Add with carry -/

/-- The ARM condition flags. -/
structure Nzcv where
  n : Bool
  z : Bool
  c : Bool
  v : Bool

theorem Nzcv.ext {a b : Nzcv} (hn : a.n = b.n) (hz : a.z = b.z) (hc : a.c = b.c) (hv : a.v = b.v) : a = b := by
  cases a
  cases b
  simp at hn hz hc hv
  subst hn
  subst hz
  subst hc
  subst hv
  rfl

instance Nzcv.decEq (a b : Nzcv) : Decidable (a = b) :=
  if h : a.n = b.n ∧ a.z = b.z ∧ a.c = b.c ∧ a.v = b.v then
    .isTrue (Nzcv.ext h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    .isFalse (fun e => h ⟨congrArg Nzcv.n e, congrArg Nzcv.z e, congrArg Nzcv.c e, congrArg Nzcv.v e⟩)

/-- `1` if `b`, else `0`. -/
def Bool.toNat (b : Bool) : Nat := if b then 1 else 0

/-- ARM's `AddWithCarry(x, y, carry_in)`: the `w`-bit sum and the flags
`N` (sign of the result), `Z` (result is zero), `C` (unsigned overflow:
the result differs from the unsigned sum) and `V` (signed overflow: the
result differs from the signed sum). `adds x y` is `adc x y false`,
`subs`/`cmp x y` is `adc x (~~~y) true`. -/
def adc {w : Nat} (x y : BitVec w) (carry : Bool) : BitVec w × Nzcv :=
  let usum := x.toNat + y.toNat + Bool.toNat carry
  let ssum := x.toInt + y.toInt + Int.ofNat (Bool.toNat carry)
  let r : BitVec w := .ofNat w usum
  (r, ⟨r.msb, decide (r.toNat = 0), decide (r.toNat ≠ usum), decide (r.toInt ≠ ssum)⟩)

/-! ## Computation -/

example : (0xdeadbeefcafebabe : BitVec 64) + 0x1234 = 0xdeadbeefcafeccf2 := by decide
example : (0xdeadbeefcafebabe : BitVec 64) + 0x1234 = 0xdeadbeefcafeccf2 := rfl
example : (0 : BitVec 64) - 1 = 0xffffffffffffffff := by decide
example : (0x8000000000000000 : BitVec 64).toInt = -9223372036854775808 := by decide
example : sdiv (0x8000000000000000 : BitVec 64) 0xffffffffffffffff = 0x8000000000000000 := by decide
example : sdiv (7 : BitVec 64) 0 = 0 := by decide
example : udiv (7 : BitVec 64) 0 = 0 := by decide
example : sdiv (-7 : BitVec 64) 2 = -3 := by decide
example : rotateRight (0x1 : BitVec 64) 1 = 0x8000000000000000 := by decide
example : signExtend 64 (0x80 : BitVec 8) = 0xffffffffffffff80 := by decide
example : (adc (5 : BitVec 64) (~~~5) true).2 = ⟨false, true, true, false⟩ := by decide

/-! ## Values of the operations -/

section Lemmas

variable {w : Nat}

theorem toNat_add (x y : BitVec w) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w := rfl
theorem toNat_sub (x y : BitVec w) : (x - y).toNat = (2 ^ w - y.toNat + x.toNat) % 2 ^ w := rfl
theorem toNat_neg (x : BitVec w) : (-x).toNat = (2 ^ w - x.toNat) % 2 ^ w := rfl
theorem toNat_mul (x y : BitVec w) : (x * y).toNat = (x.toNat * y.toNat) % 2 ^ w := rfl
theorem toNat_udiv (x y : BitVec w) : (x / y).toNat = x.toNat / y.toNat := rfl
theorem toNat_umod (x y : BitVec w) : (x % y).toNat = x.toNat % y.toNat := rfl
theorem toNat_and (x y : BitVec w) : (x &&& y).toNat = x.toNat &&& y.toNat := rfl
theorem toNat_or (x y : BitVec w) : (x ||| y).toNat = x.toNat ||| y.toNat := rfl
theorem toNat_xor (x y : BitVec w) : (x ^^^ y).toNat = x.toNat ^^^ y.toNat := rfl
theorem toNat_not (x : BitVec w) : (~~~x).toNat = 2 ^ w - 1 - x.toNat := rfl
theorem toNat_shiftLeft (x : BitVec w) (n : Nat) : (x <<< n).toNat = (x.toNat <<< n) % 2 ^ w := rfl
theorem toNat_shiftRight (x : BitVec w) (n : Nat) : (x >>> n).toNat = x.toNat >>> n := rfl
theorem toNat_shiftLeft_bv {v : Nat} (x : BitVec w) (y : BitVec v) : (x <<< y).toNat = (x.toNat <<< y.toNat) % 2 ^ w := rfl
theorem toNat_shiftRight_bv {v : Nat} (x : BitVec w) (y : BitVec v) : (x >>> y).toNat = x.toNat >>> y.toNat := rfl
theorem toNat_setWidth (v : Nat) (x : BitVec w) : (setWidth v x).toNat = x.toNat % 2 ^ v := rfl
theorem toNat_extractLsb' (s l : Nat) (x : BitVec w) : (extractLsb' s l x).toNat = (x.toNat >>> s) % 2 ^ l := rfl
theorem toNat_append {m : Nat} (x : BitVec w) (y : BitVec m) : (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := rfl
theorem toNat_allOnes' : (allOnes w).toNat = 2 ^ w - 1 := rfl
theorem toNat_one_of_pos (h : 0 < w) : (1 : BitVec w).toNat = 1 := by
  apply toNat_ofNat_of_lt
  have := Nat.pow_le_pow_right h
  rw [Nat.pow_succ, Nat.pow_zero] at this
  omega

theorem toNat_setWidth_of_le {v : Nat} (x : BitVec w) (h : w ≤ v) : (setWidth v x).toNat = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right h))

/-! ## Ring laws -/

theorem add_comm (x y : BitVec w) : x + y = y + x := by
  apply eq_of_toNat_eq
  rw [toNat_add, toNat_add, Nat.add_comm]

theorem add_assoc (x y z : BitVec w) : x + y + z = x + (y + z) := by
  apply eq_of_toNat_eq
  rw [toNat_add, toNat_add, toNat_add, toNat_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem add_zero (x : BitVec w) : x + 0 = x := by
  apply eq_of_toNat_eq
  rw [toNat_add, toNat_zero, Nat.add_zero, toNat_mod]

theorem zero_add (x : BitVec w) : 0 + x = x := by rw [add_comm]; exact add_zero x

theorem add_neg_cancel (x : BitVec w) : x + -x = 0 := by
  apply eq_of_toNat_eq
  rw [toNat_add, toNat_neg, Nat.add_mod_mod, toNat_zero]
  have : x.toNat + (2 ^ w - x.toNat) = 2 ^ w := by have := x.isLt; omega
  rw [this, Nat.mod_self]

theorem neg_add_cancel (x : BitVec w) : -x + x = 0 := by rw [add_comm]; exact add_neg_cancel x

theorem sub_eq_add_neg (x y : BitVec w) : x - y = x + -y := by
  apply eq_of_toNat_eq
  rw [toNat_sub, toNat_add, toNat_neg, Nat.add_mod_mod, Nat.add_comm]

theorem sub_self (x : BitVec w) : x - x = 0 := by rw [sub_eq_add_neg]; exact add_neg_cancel x

theorem sub_add_cancel (x y : BitVec w) : x - y + y = x := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (x y : BitVec w) : x + y - y = x := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem neg_zero : -(0 : BitVec w) = 0 := by
  apply eq_of_toNat_eq
  rw [toNat_neg, toNat_zero, Nat.sub_zero, Nat.mod_self]

theorem neg_neg (x : BitVec w) : -(-x) = x := by
  apply eq_of_toNat_eq
  rw [toNat_neg, toNat_neg]
  have hx := x.isLt
  cases Nat.eq_zero_or_pos x.toNat with
  | inl h => rw [h, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  | inr h =>
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ w - x.toNat < 2 ^ w)]
    have : 2 ^ w - (2 ^ w - x.toNat) = x.toNat := by omega
    rw [this, toNat_mod]

theorem mul_comm (x y : BitVec w) : x * y = y * x := by
  apply eq_of_toNat_eq
  rw [toNat_mul, toNat_mul, Nat.mul_comm]

theorem mul_assoc (x y z : BitVec w) : x * y * z = x * (y * z) := by
  apply eq_of_toNat_eq
  rw [toNat_mul, toNat_mul, toNat_mul, toNat_mul, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem mul_one (x : BitVec w) : x * 1 = x := by
  apply eq_of_toNat_eq
  show (x.toNat * (1 % 2 ^ w)) % 2 ^ w = x.toNat
  rw [Nat.mul_mod_mod, Nat.mul_one, toNat_mod]

theorem one_mul (x : BitVec w) : 1 * x = x := by rw [mul_comm]; exact mul_one x

theorem mul_zero (x : BitVec w) : x * 0 = 0 := by
  apply eq_of_toNat_eq
  rw [toNat_mul, toNat_zero, Nat.mul_zero, Nat.zero_mod]

theorem zero_mul (x : BitVec w) : 0 * x = 0 := by rw [mul_comm]; exact mul_zero x

theorem left_distrib (x y z : BitVec w) : x * (y + z) = x * y + x * z := by
  apply eq_of_toNat_eq
  rw [toNat_mul, toNat_add, toNat_add, toNat_mul, toNat_mul, Nat.mul_mod_mod, Nat.mod_add_mod,
    Nat.add_mod_mod, Nat.left_distrib]

theorem right_distrib (x y z : BitVec w) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_eq_zero_sub (x : BitVec w) : -x = 0 - x := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_add (x y : BitVec w) : -(x + y) = -x + -y := by
  have h : x + y + (-x + -y) = 0 := by
    rw [add_assoc, ← add_assoc y, add_comm y (-x), add_assoc, add_neg_cancel, add_zero, add_neg_cancel]
  have h2 : -(x + y) = -(x + y) + (x + y + (-x + -y)) := by rw [h, add_zero]
  rw [h2, ← add_assoc, neg_add_cancel, zero_add]

theorem neg_mul (x y : BitVec w) : -x * y = -(x * y) := by
  have h : x * y + -x * y = 0 := by rw [← right_distrib, add_neg_cancel, zero_mul]
  have h2 : -x * y = -(x * y) + (x * y + -x * y) := by rw [← add_assoc, neg_add_cancel, zero_add]
  rw [h2, h, add_zero]

/-! ## Bitwise laws -/

theorem and_comm (x y : BitVec w) : x &&& y = y &&& x := by
  apply eq_of_toNat_eq
  rw [toNat_and, toNat_and, Nat.land_comm]

theorem and_assoc (x y z : BitVec w) : x &&& y &&& z = x &&& (y &&& z) := by
  apply eq_of_toNat_eq
  rw [toNat_and, toNat_and, toNat_and, toNat_and, Nat.land_assoc]

theorem or_comm (x y : BitVec w) : x ||| y = y ||| x := by
  apply eq_of_toNat_eq
  rw [toNat_or, toNat_or, Nat.lor_comm]

theorem or_assoc (x y z : BitVec w) : x ||| y ||| z = x ||| (y ||| z) := by
  apply eq_of_toNat_eq
  rw [toNat_or, toNat_or, toNat_or, toNat_or, Nat.lor_assoc]

theorem xor_comm (x y : BitVec w) : x ^^^ y = y ^^^ x := by
  apply eq_of_toNat_eq
  rw [toNat_xor, toNat_xor, Nat.xor_comm]

theorem xor_assoc (x y z : BitVec w) : x ^^^ y ^^^ z = x ^^^ (y ^^^ z) := by
  apply eq_of_toNat_eq
  rw [toNat_xor, toNat_xor, toNat_xor, toNat_xor, Nat.xor_assoc]

theorem and_zero (x : BitVec w) : x &&& 0 = 0 := by
  apply eq_of_toNat_eq
  rw [toNat_and, toNat_zero, Nat.land_zero]

theorem zero_and (x : BitVec w) : 0 &&& x = 0 := by rw [and_comm]; exact and_zero x

theorem or_zero (x : BitVec w) : x ||| 0 = x := by
  apply eq_of_toNat_eq
  rw [toNat_or, toNat_zero, Nat.lor_zero]

theorem xor_zero (x : BitVec w) : x ^^^ 0 = x := by
  apply eq_of_toNat_eq
  rw [toNat_xor, toNat_zero, Nat.xor_zero]

theorem xor_self (x : BitVec w) : x ^^^ x = 0 := by
  apply eq_of_toNat_eq
  rw [toNat_xor, toNat_zero, Nat.xor_self]

theorem not_not (x : BitVec w) : ~~~(~~~x) = x := by
  apply eq_of_toNat_eq
  rw [toNat_not, toNat_not]
  have := x.isLt
  omega

theorem not_eq_allOnes_sub (x : BitVec w) : ~~~x = allOnes w - x := by
  apply eq_of_toNat_eq
  rw [toNat_not, toNat_sub, toNat_allOnes']
  have := x.isLt
  have := Nat.two_pow_pos w
  have e : 2 ^ w - x.toNat + (2 ^ w - 1) = (2 ^ w - 1 - x.toNat) + 2 ^ w * 1 := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 ^ w - 1 - x.toNat < 2 ^ w)]

theorem getLsbD_and (x y : BitVec w) (i : Nat) : (x &&& y).getLsbD i = (x.getLsbD i && y.getLsbD i) :=
  Nat.testBit_land x.toNat y.toNat i

theorem getLsbD_or (x y : BitVec w) (i : Nat) : (x ||| y).getLsbD i = (x.getLsbD i || y.getLsbD i) :=
  Nat.testBit_lor x.toNat y.toNat i

theorem getLsbD_xor (x y : BitVec w) (i : Nat) : (x ^^^ y).getLsbD i = _root_.xor (x.getLsbD i) (y.getLsbD i) :=
  Nat.testBit_xor x.toNat y.toNat i

theorem getLsbD_ge (x : BitVec w) {i : Nat} (h : w ≤ i) : x.getLsbD i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right h))

/-! ## Width changes -/

theorem setWidth_eq (x : BitVec w) : setWidth w x = x := eq_of_toNat_eq (toNat_mod x)

theorem setWidth_setWidth_of_le {v : Nat} (x : BitVec w) (h : w ≤ v) : setWidth w (setWidth v x) = x := by
  apply eq_of_toNat_eq
  rw [toNat_setWidth, toNat_setWidth_of_le x h, toNat_mod]

theorem setWidth_setWidth {u v : Nat} (x : BitVec w) (h : u ≤ v) : setWidth u (setWidth v x) = setWidth u x := by
  apply eq_of_toNat_eq
  rw [toNat_setWidth, toNat_setWidth, toNat_setWidth, Nat.mod_two_pow_mod_two_pow _ h]

/-- Extracting bits below the new width commutes with zero extension
(or truncation). -/
theorem extractLsb'_setWidth {s l v : Nat} (x : BitVec w) (h : s + l ≤ v) :
    extractLsb' s l (setWidth v x) = extractLsb' s l x := by
  apply eq_of_toNat_eq
  rw [toNat_extractLsb', toNat_extractLsb', toNat_setWidth, Nat.shiftRight_eq, Nat.shiftRight_eq,
    Nat.mod_two_pow_shiftRight_mod x.toNat h]

theorem extractLsb_setWidth {hi lo v : Nat} (x : BitVec w) (hl : lo ≤ hi) (h : hi < v) :
    extractLsb hi lo (zeroExtend v x) = extractLsb hi lo x :=
  extractLsb'_setWidth x (by omega)

theorem toNat_extractLsb (hi lo : Nat) (x : BitVec w) :
    (extractLsb hi lo x).toNat = (x.toNat >>> lo) % 2 ^ (hi - lo + 1) := rfl

/-! ## Signed values -/

theorem toInt_of_lt {x : BitVec w} (h : 2 * x.toNat < 2 ^ w) : x.toInt = Int.ofNat x.toNat := by
  unfold toInt
  rw [if_pos h]

theorem toInt_of_ge {x : BitVec w} (h : ¬2 * x.toNat < 2 ^ w) : x.toInt = Int.ofNat x.toNat - Int.ofNat (2 ^ w) := by
  unfold toInt
  rw [if_neg h]

theorem msb_eq_decide {n : Nat} (x : BitVec n) : x.msb = decide (2 ^ n ≤ 2 * x.toNat) := by
  cases n with
  | zero =>
    have := x.isLt
    rw [Nat.pow_zero] at this
    have e : x.toNat = 0 := by omega
    rw [e]
    rfl
  | succ k =>
    show (decide (0 < k + 1) && Nat.testBit x.toNat (k + 1 - 1 - 0)) = _
    have hx := x.isLt
    rw [Nat.two_pow_succ] at hx
    have e : k + 1 - 1 - 0 = k := by omega
    rw [e]
    have hk : decide (0 < k + 1) = true := decide_eq_true (Nat.succ_pos k)
    rw [hk, Bool.true_and]
    unfold Nat.testBit
    rw [Nat.shiftRight_eq, Nat.two_pow_succ]
    have hq : x.toNat / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
    rw [Nat.mod_eq_of_lt hq]
    apply Nat.decide_eq_decide
    have h1 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k) (x := x.toNat) (y := 1))
    rw [Nat.mul_one] at h1
    constructor
    · intro h; have := h1.1 (by omega); omega
    · intro h; have := h1.2 (by omega); omega

/-- Sign extension preserves the signed value. -/
theorem toInt_signExtend {v : Nat} (x : BitVec w) (h : w ≤ v) : (signExtend v x).toInt = x.toInt := by
  have hx := x.isLt
  have hp : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right h
  unfold signExtend
  cases Decidable.em (2 * x.toNat < 2 ^ w) with
  | inl hlt =>
    rw [if_pos hlt, toInt_of_lt hlt]
    have e : (BitVec.ofNat v x.toNat).toNat = x.toNat := toNat_ofNat_of_lt (by omega)
    have h2 : 2 * (BitVec.ofNat v x.toNat).toNat < 2 ^ v := by rw [e]; omega
    rw [toInt_of_lt h2, e]
  | inr hge =>
    rw [if_neg hge, toInt_of_ge hge]
    have e : (BitVec.ofNat v (x.toNat + 2 ^ v - 2 ^ w)).toNat = x.toNat + 2 ^ v - 2 ^ w :=
      toNat_ofNat_of_lt (by omega)
    have h2 : ¬2 * (BitVec.ofNat v (x.toNat + 2 ^ v - 2 ^ w)).toNat < 2 ^ v := by rw [e]; omega
    rw [toInt_of_ge h2, e, ← Int.subNatNat_eq_sub, ← Int.subNatNat_eq_sub]
    apply Int.subNatNat_congr
    omega

theorem signExtend_eq_setWidth_of_lt {v : Nat} (x : BitVec w) (h : 2 * x.toNat < 2 ^ w) :
    signExtend v x = setWidth v x := by
  unfold signExtend
  rw [if_pos h]
  rfl

/-! ## Add with carry -/

theorem adc_fst (x y : BitVec w) (c : Bool) : (adc x y c).1 = x + y + .ofNat w (Bool.toNat c) := by
  apply eq_of_toNat_eq
  show (x.toNat + y.toNat + Bool.toNat c) % 2 ^ w = ((x.toNat + y.toNat) % 2 ^ w + Bool.toNat c % 2 ^ w) % 2 ^ w
  rw [Nat.mod_add_mod, Nat.add_mod_mod]

theorem adc_false_fst (x y : BitVec w) : (adc x y false).1 = x + y := rfl

theorem adc_sub_fst (x y : BitVec w) : (adc x (~~~y) true).1 = x - y := by
  apply eq_of_toNat_eq
  show (x.toNat + (2 ^ w - 1 - y.toNat) + 1) % 2 ^ w = (2 ^ w - y.toNat + x.toNat) % 2 ^ w
  have := y.isLt
  have e : x.toNat + (2 ^ w - 1 - y.toNat) + 1 = 2 ^ w - y.toNat + x.toNat := by omega
  rw [e]

/-- The carry of `adds`: unsigned overflow. -/
theorem adc_false_c (x y : BitVec w) : (adc x y false).2.c = decide (2 ^ w ≤ x.toNat + y.toNat) := by
  show decide ((x.toNat + y.toNat + 0) % 2 ^ w ≠ x.toNat + y.toNat + 0) = _
  apply Nat.decide_eq_decide
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.add_zero]
  constructor
  · intro h
    cases Nat.lt_or_ge (x.toNat + y.toNat) (2 ^ w) with
    | inl hl => exact absurd (Nat.mod_eq_of_lt hl) h
    | inr hl => exact hl
  · intro h e
    have := Nat.mod_lt (x.toNat + y.toNat) (Nat.two_pow_pos w)
    omega

/-- The carry of `subs`/`cmp x y` is "no borrow": `y ≤ x` unsigned. -/
theorem adc_sub_c (x y : BitVec w) : (adc x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  show decide ((x.toNat + (2 ^ w - 1 - y.toNat) + 1) % 2 ^ w ≠ x.toNat + (2 ^ w - 1 - y.toNat) + 1) = _
  apply Nat.decide_eq_decide
  have hx := x.isLt
  have hy := y.isLt
  have e : x.toNat + (2 ^ w - 1 - y.toNat) + 1 = (x.toNat - y.toNat) + 2 ^ w * 1 ∨
      x.toNat + (2 ^ w - 1 - y.toNat) + 1 < 2 ^ w := by omega
  constructor
  · intro h
    cases Nat.lt_or_ge (x.toNat + (2 ^ w - 1 - y.toNat) + 1) (2 ^ w) with
    | inl hl => exact absurd (Nat.mod_eq_of_lt hl) h
    | inr hl => omega
  · intro h e2
    have e3 : x.toNat + (2 ^ w - 1 - y.toNat) + 1 = (x.toNat - y.toNat) + 2 ^ w * 1 := by omega
    rw [e3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : x.toNat - y.toNat < 2 ^ w)] at e2
    omega

/-- The zero flag of `subs`/`cmp x y` is `x = y`. -/
theorem adc_sub_z (x y : BitVec w) : (adc x (~~~y) true).2.z = decide (x = y) := by
  show decide ((adc x (~~~y) true).1.toNat = 0) = _
  rw [adc_sub_fst]
  apply Nat.decide_eq_decide
  constructor
  · intro h
    have : x - y = 0 := eq_of_toNat_eq (by rw [h, toNat_zero])
    rw [← sub_add_cancel x y, this, zero_add]
  · intro h
    rw [h, sub_self, toNat_zero]

end Lemmas

end BitVec

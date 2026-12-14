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

end BitVec

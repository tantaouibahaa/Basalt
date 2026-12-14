/-!
# Fixed-width unsigned integers

`UInt8`, `UInt16`, `UInt32`, `UInt64` are structures over `BitVec n`
(Lean's current representation, `toBitVec`). Arithmetic wraps; shifts
take the amount modulo the width (Lean's and ARM64's register-shift
convention); division by zero gives `0`.
-/

import BitVec

structure UInt8 where
  ofBitVec ::
  toBitVec : BitVec 8

namespace UInt8

/-- The size `2 ^ 8`. -/
abbrev size : Nat := 2 ^ 8

def toNat (x : UInt8) : Nat := x.toBitVec.toNat

def ofNat (n : Nat) : UInt8 := ⟨BitVec.ofNat 8 n⟩

instance instOfNat {n : Nat} : OfNat UInt8 n := ⟨UInt8.ofNat n⟩

instance instInhabited : Inhabited UInt8 := ⟨UInt8.ofNat 0⟩

theorem toNat_lt (x : UInt8) : x.toNat < size := x.toBitVec.isLt

theorem eq_of_toBitVec_eq {x y : UInt8} (h : x.toBitVec = y.toBitVec) : x = y := by
  cases x
  cases y
  simp at h
  subst h
  rfl

theorem eq_of_toNat_eq {x y : UInt8} (h : x.toNat = y.toNat) : x = y :=
  eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem toNat_eq {x y : UInt8} : x = y ↔ x.toNat = y.toNat := ⟨fun h => congrArg toNat h, eq_of_toNat_eq⟩

instance decEq (x y : UInt8) : Decidable (x = y) :=
  match BitVec.decEq x.toBitVec y.toBitVec with
  | .isTrue h => .isTrue (eq_of_toBitVec_eq h)
  | .isFalse h => .isFalse (fun e => h (congrArg toBitVec e))

instance instBEq : BEq UInt8 := ⟨fun x y => decide (x = y)⟩

instance instLT : LT UInt8 := ⟨fun x y => x.toNat < y.toNat⟩
instance instLE : LE UInt8 := ⟨fun x y => x.toNat ≤ y.toNat⟩
instance decLt (x y : UInt8) : Decidable (x < y) := Nat.decLt x.toNat y.toNat
instance decLe (x y : UInt8) : Decidable (x ≤ y) := Nat.decLe x.toNat y.toNat

protected def add (x y : UInt8) : UInt8 := ⟨x.toBitVec + y.toBitVec⟩
protected def sub (x y : UInt8) : UInt8 := ⟨x.toBitVec - y.toBitVec⟩
protected def mul (x y : UInt8) : UInt8 := ⟨x.toBitVec * y.toBitVec⟩
protected def div (x y : UInt8) : UInt8 := ⟨x.toBitVec / y.toBitVec⟩
protected def mod (x y : UInt8) : UInt8 := ⟨x.toBitVec % y.toBitVec⟩
protected def neg (x : UInt8) : UInt8 := ⟨-x.toBitVec⟩
protected def land (x y : UInt8) : UInt8 := ⟨x.toBitVec &&& y.toBitVec⟩
protected def lor (x y : UInt8) : UInt8 := ⟨x.toBitVec ||| y.toBitVec⟩
protected def xor (x y : UInt8) : UInt8 := ⟨x.toBitVec ^^^ y.toBitVec⟩
protected def complement (x : UInt8) : UInt8 := ⟨~~~x.toBitVec⟩
/-- `x <<< (y % 8)`. -/
protected def shiftLeft (x y : UInt8) : UInt8 := ⟨x.toBitVec <<< (y.toNat % 8)⟩
/-- `x >>> (y % 8)`. -/
protected def shiftRight (x y : UInt8) : UInt8 := ⟨x.toBitVec >>> (y.toNat % 8)⟩

instance instAdd : Add UInt8 := ⟨UInt8.add⟩
instance instSub : Sub UInt8 := ⟨UInt8.sub⟩
instance instMul : Mul UInt8 := ⟨UInt8.mul⟩
instance instDiv : Div UInt8 := ⟨UInt8.div⟩
instance instMod : Mod UInt8 := ⟨UInt8.mod⟩
instance instNeg : Neg UInt8 := ⟨UInt8.neg⟩
instance instAndOp : AndOp UInt8 := ⟨UInt8.land⟩
instance instOrOp : OrOp UInt8 := ⟨UInt8.lor⟩
instance instXor : Xor UInt8 := ⟨UInt8.xor⟩
instance instComplement : Complement UInt8 := ⟨UInt8.complement⟩
instance instShiftLeft : ShiftLeft UInt8 := ⟨UInt8.shiftLeft⟩
instance instShiftRight : ShiftRight UInt8 := ⟨UInt8.shiftRight⟩

theorem toNat_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % size := rfl
theorem toNat_add (x y : UInt8) : (x + y).toNat = (x.toNat + y.toNat) % size := rfl
theorem toNat_sub (x y : UInt8) : (x - y).toNat = (size - y.toNat + x.toNat) % size := rfl
theorem toNat_mul (x y : UInt8) : (x * y).toNat = (x.toNat * y.toNat) % size := rfl
theorem toNat_div (x y : UInt8) : (x / y).toNat = x.toNat / y.toNat := rfl
theorem toNat_mod (x y : UInt8) : (x % y).toNat = x.toNat % y.toNat := rfl
theorem toNat_neg (x : UInt8) : (-x).toNat = (size - x.toNat) % size := rfl
theorem toNat_and (x y : UInt8) : (x &&& y).toNat = x.toNat &&& y.toNat := rfl
theorem toNat_or (x y : UInt8) : (x ||| y).toNat = x.toNat ||| y.toNat := rfl
theorem toNat_xor (x y : UInt8) : (x ^^^ y).toNat = x.toNat ^^^ y.toNat := rfl
theorem toNat_complement (x : UInt8) : (~~~x).toNat = size - 1 - x.toNat := rfl
theorem toNat_shiftLeft (x y : UInt8) : (x <<< y).toNat = (x.toNat <<< (y.toNat % 8)) % size := rfl
theorem toNat_shiftRight (x y : UInt8) : (x >>> y).toNat = x.toNat >>> (y.toNat % 8) := rfl

theorem add_comm (x y : UInt8) : x + y = y + x :=
  eq_of_toBitVec_eq (BitVec.add_comm x.toBitVec y.toBitVec)
theorem add_assoc (x y z : UInt8) : x + y + z = x + (y + z) :=
  eq_of_toBitVec_eq (BitVec.add_assoc x.toBitVec y.toBitVec z.toBitVec)
theorem mul_comm (x y : UInt8) : x * y = y * x :=
  eq_of_toBitVec_eq (BitVec.mul_comm x.toBitVec y.toBitVec)
theorem mul_assoc (x y z : UInt8) : x * y * z = x * (y * z) :=
  eq_of_toBitVec_eq (BitVec.mul_assoc x.toBitVec y.toBitVec z.toBitVec)
theorem add_zero (x : UInt8) : x + 0 = x := eq_of_toBitVec_eq (BitVec.add_zero x.toBitVec)
theorem sub_self (x : UInt8) : x - x = 0 := eq_of_toBitVec_eq (BitVec.sub_self x.toBitVec)
theorem and_comm (x y : UInt8) : x &&& y = y &&& x :=
  eq_of_toBitVec_eq (BitVec.and_comm x.toBitVec y.toBitVec)
theorem or_comm (x y : UInt8) : x ||| y = y ||| x :=
  eq_of_toBitVec_eq (BitVec.or_comm x.toBitVec y.toBitVec)
theorem xor_self (x : UInt8) : x ^^^ x = 0 := eq_of_toBitVec_eq (BitVec.xor_self x.toBitVec)

end UInt8

structure UInt16 where
  ofBitVec ::
  toBitVec : BitVec 16

namespace UInt16

/-- The size `2 ^ 16`. -/
abbrev size : Nat := 2 ^ 16

def toNat (x : UInt16) : Nat := x.toBitVec.toNat

def ofNat (n : Nat) : UInt16 := ⟨BitVec.ofNat 16 n⟩

instance instOfNat {n : Nat} : OfNat UInt16 n := ⟨UInt16.ofNat n⟩

instance instInhabited : Inhabited UInt16 := ⟨UInt16.ofNat 0⟩

theorem toNat_lt (x : UInt16) : x.toNat < size := x.toBitVec.isLt

theorem eq_of_toBitVec_eq {x y : UInt16} (h : x.toBitVec = y.toBitVec) : x = y := by
  cases x
  cases y
  simp at h
  subst h
  rfl

theorem eq_of_toNat_eq {x y : UInt16} (h : x.toNat = y.toNat) : x = y :=
  eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem toNat_eq {x y : UInt16} : x = y ↔ x.toNat = y.toNat := ⟨fun h => congrArg toNat h, eq_of_toNat_eq⟩

instance decEq (x y : UInt16) : Decidable (x = y) :=
  match BitVec.decEq x.toBitVec y.toBitVec with
  | .isTrue h => .isTrue (eq_of_toBitVec_eq h)
  | .isFalse h => .isFalse (fun e => h (congrArg toBitVec e))

instance instBEq : BEq UInt16 := ⟨fun x y => decide (x = y)⟩

instance instLT : LT UInt16 := ⟨fun x y => x.toNat < y.toNat⟩
instance instLE : LE UInt16 := ⟨fun x y => x.toNat ≤ y.toNat⟩
instance decLt (x y : UInt16) : Decidable (x < y) := Nat.decLt x.toNat y.toNat
instance decLe (x y : UInt16) : Decidable (x ≤ y) := Nat.decLe x.toNat y.toNat

protected def add (x y : UInt16) : UInt16 := ⟨x.toBitVec + y.toBitVec⟩
protected def sub (x y : UInt16) : UInt16 := ⟨x.toBitVec - y.toBitVec⟩
protected def mul (x y : UInt16) : UInt16 := ⟨x.toBitVec * y.toBitVec⟩
protected def div (x y : UInt16) : UInt16 := ⟨x.toBitVec / y.toBitVec⟩
protected def mod (x y : UInt16) : UInt16 := ⟨x.toBitVec % y.toBitVec⟩
protected def neg (x : UInt16) : UInt16 := ⟨-x.toBitVec⟩
protected def land (x y : UInt16) : UInt16 := ⟨x.toBitVec &&& y.toBitVec⟩
protected def lor (x y : UInt16) : UInt16 := ⟨x.toBitVec ||| y.toBitVec⟩
protected def xor (x y : UInt16) : UInt16 := ⟨x.toBitVec ^^^ y.toBitVec⟩
protected def complement (x : UInt16) : UInt16 := ⟨~~~x.toBitVec⟩
/-- `x <<< (y % 16)`. -/
protected def shiftLeft (x y : UInt16) : UInt16 := ⟨x.toBitVec <<< (y.toNat % 16)⟩
/-- `x >>> (y % 16)`. -/
protected def shiftRight (x y : UInt16) : UInt16 := ⟨x.toBitVec >>> (y.toNat % 16)⟩

instance instAdd : Add UInt16 := ⟨UInt16.add⟩
instance instSub : Sub UInt16 := ⟨UInt16.sub⟩
instance instMul : Mul UInt16 := ⟨UInt16.mul⟩
instance instDiv : Div UInt16 := ⟨UInt16.div⟩
instance instMod : Mod UInt16 := ⟨UInt16.mod⟩
instance instNeg : Neg UInt16 := ⟨UInt16.neg⟩
instance instAndOp : AndOp UInt16 := ⟨UInt16.land⟩
instance instOrOp : OrOp UInt16 := ⟨UInt16.lor⟩
instance instXor : Xor UInt16 := ⟨UInt16.xor⟩
instance instComplement : Complement UInt16 := ⟨UInt16.complement⟩
instance instShiftLeft : ShiftLeft UInt16 := ⟨UInt16.shiftLeft⟩
instance instShiftRight : ShiftRight UInt16 := ⟨UInt16.shiftRight⟩

theorem toNat_ofNat (n : Nat) : (UInt16.ofNat n).toNat = n % size := rfl
theorem toNat_add (x y : UInt16) : (x + y).toNat = (x.toNat + y.toNat) % size := rfl
theorem toNat_sub (x y : UInt16) : (x - y).toNat = (size - y.toNat + x.toNat) % size := rfl
theorem toNat_mul (x y : UInt16) : (x * y).toNat = (x.toNat * y.toNat) % size := rfl
theorem toNat_div (x y : UInt16) : (x / y).toNat = x.toNat / y.toNat := rfl
theorem toNat_mod (x y : UInt16) : (x % y).toNat = x.toNat % y.toNat := rfl
theorem toNat_neg (x : UInt16) : (-x).toNat = (size - x.toNat) % size := rfl
theorem toNat_and (x y : UInt16) : (x &&& y).toNat = x.toNat &&& y.toNat := rfl
theorem toNat_or (x y : UInt16) : (x ||| y).toNat = x.toNat ||| y.toNat := rfl
theorem toNat_xor (x y : UInt16) : (x ^^^ y).toNat = x.toNat ^^^ y.toNat := rfl
theorem toNat_complement (x : UInt16) : (~~~x).toNat = size - 1 - x.toNat := rfl
theorem toNat_shiftLeft (x y : UInt16) : (x <<< y).toNat = (x.toNat <<< (y.toNat % 16)) % size := rfl
theorem toNat_shiftRight (x y : UInt16) : (x >>> y).toNat = x.toNat >>> (y.toNat % 16) := rfl

theorem add_comm (x y : UInt16) : x + y = y + x :=
  eq_of_toBitVec_eq (BitVec.add_comm x.toBitVec y.toBitVec)
theorem add_assoc (x y z : UInt16) : x + y + z = x + (y + z) :=
  eq_of_toBitVec_eq (BitVec.add_assoc x.toBitVec y.toBitVec z.toBitVec)
theorem mul_comm (x y : UInt16) : x * y = y * x :=
  eq_of_toBitVec_eq (BitVec.mul_comm x.toBitVec y.toBitVec)
theorem mul_assoc (x y z : UInt16) : x * y * z = x * (y * z) :=
  eq_of_toBitVec_eq (BitVec.mul_assoc x.toBitVec y.toBitVec z.toBitVec)
theorem add_zero (x : UInt16) : x + 0 = x := eq_of_toBitVec_eq (BitVec.add_zero x.toBitVec)
theorem sub_self (x : UInt16) : x - x = 0 := eq_of_toBitVec_eq (BitVec.sub_self x.toBitVec)
theorem and_comm (x y : UInt16) : x &&& y = y &&& x :=
  eq_of_toBitVec_eq (BitVec.and_comm x.toBitVec y.toBitVec)
theorem or_comm (x y : UInt16) : x ||| y = y ||| x :=
  eq_of_toBitVec_eq (BitVec.or_comm x.toBitVec y.toBitVec)
theorem xor_self (x : UInt16) : x ^^^ x = 0 := eq_of_toBitVec_eq (BitVec.xor_self x.toBitVec)

end UInt16

structure UInt32 where
  ofBitVec ::
  toBitVec : BitVec 32

namespace UInt32

/-- The size `2 ^ 32`. -/
abbrev size : Nat := 2 ^ 32

def toNat (x : UInt32) : Nat := x.toBitVec.toNat

def ofNat (n : Nat) : UInt32 := ⟨BitVec.ofNat 32 n⟩

instance instOfNat {n : Nat} : OfNat UInt32 n := ⟨UInt32.ofNat n⟩

instance instInhabited : Inhabited UInt32 := ⟨UInt32.ofNat 0⟩

theorem toNat_lt (x : UInt32) : x.toNat < size := x.toBitVec.isLt

theorem eq_of_toBitVec_eq {x y : UInt32} (h : x.toBitVec = y.toBitVec) : x = y := by
  cases x
  cases y
  simp at h
  subst h
  rfl

theorem eq_of_toNat_eq {x y : UInt32} (h : x.toNat = y.toNat) : x = y :=
  eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem toNat_eq {x y : UInt32} : x = y ↔ x.toNat = y.toNat := ⟨fun h => congrArg toNat h, eq_of_toNat_eq⟩

instance decEq (x y : UInt32) : Decidable (x = y) :=
  match BitVec.decEq x.toBitVec y.toBitVec with
  | .isTrue h => .isTrue (eq_of_toBitVec_eq h)
  | .isFalse h => .isFalse (fun e => h (congrArg toBitVec e))

instance instBEq : BEq UInt32 := ⟨fun x y => decide (x = y)⟩

instance instLT : LT UInt32 := ⟨fun x y => x.toNat < y.toNat⟩
instance instLE : LE UInt32 := ⟨fun x y => x.toNat ≤ y.toNat⟩
instance decLt (x y : UInt32) : Decidable (x < y) := Nat.decLt x.toNat y.toNat
instance decLe (x y : UInt32) : Decidable (x ≤ y) := Nat.decLe x.toNat y.toNat

protected def add (x y : UInt32) : UInt32 := ⟨x.toBitVec + y.toBitVec⟩
protected def sub (x y : UInt32) : UInt32 := ⟨x.toBitVec - y.toBitVec⟩
protected def mul (x y : UInt32) : UInt32 := ⟨x.toBitVec * y.toBitVec⟩
protected def div (x y : UInt32) : UInt32 := ⟨x.toBitVec / y.toBitVec⟩
protected def mod (x y : UInt32) : UInt32 := ⟨x.toBitVec % y.toBitVec⟩
protected def neg (x : UInt32) : UInt32 := ⟨-x.toBitVec⟩
protected def land (x y : UInt32) : UInt32 := ⟨x.toBitVec &&& y.toBitVec⟩
protected def lor (x y : UInt32) : UInt32 := ⟨x.toBitVec ||| y.toBitVec⟩
protected def xor (x y : UInt32) : UInt32 := ⟨x.toBitVec ^^^ y.toBitVec⟩
protected def complement (x : UInt32) : UInt32 := ⟨~~~x.toBitVec⟩
/-- `x <<< (y % 32)`. -/
protected def shiftLeft (x y : UInt32) : UInt32 := ⟨x.toBitVec <<< (y.toNat % 32)⟩
/-- `x >>> (y % 32)`. -/
protected def shiftRight (x y : UInt32) : UInt32 := ⟨x.toBitVec >>> (y.toNat % 32)⟩

instance instAdd : Add UInt32 := ⟨UInt32.add⟩
instance instSub : Sub UInt32 := ⟨UInt32.sub⟩
instance instMul : Mul UInt32 := ⟨UInt32.mul⟩
instance instDiv : Div UInt32 := ⟨UInt32.div⟩
instance instMod : Mod UInt32 := ⟨UInt32.mod⟩
instance instNeg : Neg UInt32 := ⟨UInt32.neg⟩
instance instAndOp : AndOp UInt32 := ⟨UInt32.land⟩
instance instOrOp : OrOp UInt32 := ⟨UInt32.lor⟩
instance instXor : Xor UInt32 := ⟨UInt32.xor⟩
instance instComplement : Complement UInt32 := ⟨UInt32.complement⟩
instance instShiftLeft : ShiftLeft UInt32 := ⟨UInt32.shiftLeft⟩
instance instShiftRight : ShiftRight UInt32 := ⟨UInt32.shiftRight⟩

theorem toNat_ofNat (n : Nat) : (UInt32.ofNat n).toNat = n % size := rfl
theorem toNat_add (x y : UInt32) : (x + y).toNat = (x.toNat + y.toNat) % size := rfl
theorem toNat_sub (x y : UInt32) : (x - y).toNat = (size - y.toNat + x.toNat) % size := rfl
theorem toNat_mul (x y : UInt32) : (x * y).toNat = (x.toNat * y.toNat) % size := rfl
theorem toNat_div (x y : UInt32) : (x / y).toNat = x.toNat / y.toNat := rfl
theorem toNat_mod (x y : UInt32) : (x % y).toNat = x.toNat % y.toNat := rfl
theorem toNat_neg (x : UInt32) : (-x).toNat = (size - x.toNat) % size := rfl
theorem toNat_and (x y : UInt32) : (x &&& y).toNat = x.toNat &&& y.toNat := rfl
theorem toNat_or (x y : UInt32) : (x ||| y).toNat = x.toNat ||| y.toNat := rfl
theorem toNat_xor (x y : UInt32) : (x ^^^ y).toNat = x.toNat ^^^ y.toNat := rfl
theorem toNat_complement (x : UInt32) : (~~~x).toNat = size - 1 - x.toNat := rfl
theorem toNat_shiftLeft (x y : UInt32) : (x <<< y).toNat = (x.toNat <<< (y.toNat % 32)) % size := rfl
theorem toNat_shiftRight (x y : UInt32) : (x >>> y).toNat = x.toNat >>> (y.toNat % 32) := rfl

theorem add_comm (x y : UInt32) : x + y = y + x :=
  eq_of_toBitVec_eq (BitVec.add_comm x.toBitVec y.toBitVec)
theorem add_assoc (x y z : UInt32) : x + y + z = x + (y + z) :=
  eq_of_toBitVec_eq (BitVec.add_assoc x.toBitVec y.toBitVec z.toBitVec)
theorem mul_comm (x y : UInt32) : x * y = y * x :=
  eq_of_toBitVec_eq (BitVec.mul_comm x.toBitVec y.toBitVec)
theorem mul_assoc (x y z : UInt32) : x * y * z = x * (y * z) :=
  eq_of_toBitVec_eq (BitVec.mul_assoc x.toBitVec y.toBitVec z.toBitVec)
theorem add_zero (x : UInt32) : x + 0 = x := eq_of_toBitVec_eq (BitVec.add_zero x.toBitVec)
theorem sub_self (x : UInt32) : x - x = 0 := eq_of_toBitVec_eq (BitVec.sub_self x.toBitVec)
theorem and_comm (x y : UInt32) : x &&& y = y &&& x :=
  eq_of_toBitVec_eq (BitVec.and_comm x.toBitVec y.toBitVec)
theorem or_comm (x y : UInt32) : x ||| y = y ||| x :=
  eq_of_toBitVec_eq (BitVec.or_comm x.toBitVec y.toBitVec)
theorem xor_self (x : UInt32) : x ^^^ x = 0 := eq_of_toBitVec_eq (BitVec.xor_self x.toBitVec)

end UInt32

structure UInt64 where
  ofBitVec ::
  toBitVec : BitVec 64

namespace UInt64

/-- The size `2 ^ 64`. -/
abbrev size : Nat := 2 ^ 64

def toNat (x : UInt64) : Nat := x.toBitVec.toNat

def ofNat (n : Nat) : UInt64 := ⟨BitVec.ofNat 64 n⟩

instance instOfNat {n : Nat} : OfNat UInt64 n := ⟨UInt64.ofNat n⟩

instance instInhabited : Inhabited UInt64 := ⟨UInt64.ofNat 0⟩

theorem toNat_lt (x : UInt64) : x.toNat < size := x.toBitVec.isLt

theorem eq_of_toBitVec_eq {x y : UInt64} (h : x.toBitVec = y.toBitVec) : x = y := by
  cases x
  cases y
  simp at h
  subst h
  rfl

theorem eq_of_toNat_eq {x y : UInt64} (h : x.toNat = y.toNat) : x = y :=
  eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem toNat_eq {x y : UInt64} : x = y ↔ x.toNat = y.toNat := ⟨fun h => congrArg toNat h, eq_of_toNat_eq⟩

instance decEq (x y : UInt64) : Decidable (x = y) :=
  match BitVec.decEq x.toBitVec y.toBitVec with
  | .isTrue h => .isTrue (eq_of_toBitVec_eq h)
  | .isFalse h => .isFalse (fun e => h (congrArg toBitVec e))

instance instBEq : BEq UInt64 := ⟨fun x y => decide (x = y)⟩

instance instLT : LT UInt64 := ⟨fun x y => x.toNat < y.toNat⟩
instance instLE : LE UInt64 := ⟨fun x y => x.toNat ≤ y.toNat⟩
instance decLt (x y : UInt64) : Decidable (x < y) := Nat.decLt x.toNat y.toNat
instance decLe (x y : UInt64) : Decidable (x ≤ y) := Nat.decLe x.toNat y.toNat

protected def add (x y : UInt64) : UInt64 := ⟨x.toBitVec + y.toBitVec⟩
protected def sub (x y : UInt64) : UInt64 := ⟨x.toBitVec - y.toBitVec⟩
protected def mul (x y : UInt64) : UInt64 := ⟨x.toBitVec * y.toBitVec⟩
protected def div (x y : UInt64) : UInt64 := ⟨x.toBitVec / y.toBitVec⟩
protected def mod (x y : UInt64) : UInt64 := ⟨x.toBitVec % y.toBitVec⟩
protected def neg (x : UInt64) : UInt64 := ⟨-x.toBitVec⟩
protected def land (x y : UInt64) : UInt64 := ⟨x.toBitVec &&& y.toBitVec⟩
protected def lor (x y : UInt64) : UInt64 := ⟨x.toBitVec ||| y.toBitVec⟩
protected def xor (x y : UInt64) : UInt64 := ⟨x.toBitVec ^^^ y.toBitVec⟩
protected def complement (x : UInt64) : UInt64 := ⟨~~~x.toBitVec⟩
/-- `x <<< (y % 64)`. -/
protected def shiftLeft (x y : UInt64) : UInt64 := ⟨x.toBitVec <<< (y.toNat % 64)⟩
/-- `x >>> (y % 64)`. -/
protected def shiftRight (x y : UInt64) : UInt64 := ⟨x.toBitVec >>> (y.toNat % 64)⟩

instance instAdd : Add UInt64 := ⟨UInt64.add⟩
instance instSub : Sub UInt64 := ⟨UInt64.sub⟩
instance instMul : Mul UInt64 := ⟨UInt64.mul⟩
instance instDiv : Div UInt64 := ⟨UInt64.div⟩
instance instMod : Mod UInt64 := ⟨UInt64.mod⟩
instance instNeg : Neg UInt64 := ⟨UInt64.neg⟩
instance instAndOp : AndOp UInt64 := ⟨UInt64.land⟩
instance instOrOp : OrOp UInt64 := ⟨UInt64.lor⟩
instance instXor : Xor UInt64 := ⟨UInt64.xor⟩
instance instComplement : Complement UInt64 := ⟨UInt64.complement⟩
instance instShiftLeft : ShiftLeft UInt64 := ⟨UInt64.shiftLeft⟩
instance instShiftRight : ShiftRight UInt64 := ⟨UInt64.shiftRight⟩

theorem toNat_ofNat (n : Nat) : (UInt64.ofNat n).toNat = n % size := rfl
theorem toNat_add (x y : UInt64) : (x + y).toNat = (x.toNat + y.toNat) % size := rfl
theorem toNat_sub (x y : UInt64) : (x - y).toNat = (size - y.toNat + x.toNat) % size := rfl
theorem toNat_mul (x y : UInt64) : (x * y).toNat = (x.toNat * y.toNat) % size := rfl
theorem toNat_div (x y : UInt64) : (x / y).toNat = x.toNat / y.toNat := rfl
theorem toNat_mod (x y : UInt64) : (x % y).toNat = x.toNat % y.toNat := rfl
theorem toNat_neg (x : UInt64) : (-x).toNat = (size - x.toNat) % size := rfl
theorem toNat_and (x y : UInt64) : (x &&& y).toNat = x.toNat &&& y.toNat := rfl
theorem toNat_or (x y : UInt64) : (x ||| y).toNat = x.toNat ||| y.toNat := rfl
theorem toNat_xor (x y : UInt64) : (x ^^^ y).toNat = x.toNat ^^^ y.toNat := rfl
theorem toNat_complement (x : UInt64) : (~~~x).toNat = size - 1 - x.toNat := rfl
theorem toNat_shiftLeft (x y : UInt64) : (x <<< y).toNat = (x.toNat <<< (y.toNat % 64)) % size := rfl
theorem toNat_shiftRight (x y : UInt64) : (x >>> y).toNat = x.toNat >>> (y.toNat % 64) := rfl

theorem add_comm (x y : UInt64) : x + y = y + x :=
  eq_of_toBitVec_eq (BitVec.add_comm x.toBitVec y.toBitVec)
theorem add_assoc (x y z : UInt64) : x + y + z = x + (y + z) :=
  eq_of_toBitVec_eq (BitVec.add_assoc x.toBitVec y.toBitVec z.toBitVec)
theorem mul_comm (x y : UInt64) : x * y = y * x :=
  eq_of_toBitVec_eq (BitVec.mul_comm x.toBitVec y.toBitVec)
theorem mul_assoc (x y z : UInt64) : x * y * z = x * (y * z) :=
  eq_of_toBitVec_eq (BitVec.mul_assoc x.toBitVec y.toBitVec z.toBitVec)
theorem add_zero (x : UInt64) : x + 0 = x := eq_of_toBitVec_eq (BitVec.add_zero x.toBitVec)
theorem sub_self (x : UInt64) : x - x = 0 := eq_of_toBitVec_eq (BitVec.sub_self x.toBitVec)
theorem and_comm (x y : UInt64) : x &&& y = y &&& x :=
  eq_of_toBitVec_eq (BitVec.and_comm x.toBitVec y.toBitVec)
theorem or_comm (x y : UInt64) : x ||| y = y ||| x :=
  eq_of_toBitVec_eq (BitVec.or_comm x.toBitVec y.toBitVec)
theorem xor_self (x : UInt64) : x ^^^ x = 0 := eq_of_toBitVec_eq (BitVec.xor_self x.toBitVec)

end UInt64

/-! ## Conversions -/

def UInt8.toUInt64 (x : UInt8) : UInt64 := UInt64.ofNat x.toNat
def UInt16.toUInt64 (x : UInt16) : UInt64 := UInt64.ofNat x.toNat
def UInt32.toUInt64 (x : UInt32) : UInt64 := UInt64.ofNat x.toNat
def UInt64.toUInt8 (x : UInt64) : UInt8 := UInt8.ofNat x.toNat
def UInt64.toUInt16 (x : UInt64) : UInt16 := UInt16.ofNat x.toNat
def UInt64.toUInt32 (x : UInt64) : UInt32 := UInt32.ofNat x.toNat

example : (200 : UInt8) + 100 = 44 := by decide
example : (0 : UInt64) - 1 = 18446744073709551615 := by decide
example : (1 : UInt32) <<< 33 = 2 := by decide
example : (0xff : UInt16) &&& 0x0f = 0x0f := by decide
example : (7 : UInt64) / 0 = 0 := by decide
example : (300 : UInt64).toUInt8 = 44 := by decide

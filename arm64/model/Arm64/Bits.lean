/-!
# Bit-level helpers for the ARM64 model

Everything here is structural or a closed formula over the `Nat`
operations the kernel accelerates, so it computes by `decide`/`rfl` on
concrete values. Names follow the Arm ARM pseudocode where one exists
(`Ones`, `Replicate`, `HighestSetBit`, `ROR`, `DecodeBitMasks`, ...).
-/

import BitVec

namespace Arm64

/-- Bits `[lo + len - 1 : lo]` of `w`, as a natural number
(`UInt(w<lo+len-1:lo>)`). -/
def fld {n : Nat} (w : BitVec n) (lo len : Nat) : Nat := (BitVec.extractLsb' lo len w).toNat

/-- Bit `i` of `w`. -/
def bit {n : Nat} (w : BitVec n) (i : Nat) : Bool := w.getLsbD i

/-- Bit `i` of a natural number. -/
def nbit (x i : Nat) : Bool := (x >>> i) % 2 == 1

/-- `UInt(Ones(n))`. -/
def ones (n : Nat) : Nat := 2 ^ n - 1

/-- `1` if `b`, else `0`. -/
def b2n (b : Bool) : Nat := if b then 1 else 0

/-- `SignExtend(x<bits-1:0>, 64)` of a `bits`-wide field value. -/
def sext64 (bits v : Nat) : BitVec 64 := BitVec.signExtend 64 (BitVec.ofNat bits v)

/-- The datasize selected by `sf`: 64 or 32. -/
def dsz (sf : Bool) : Nat := if sf then 64 else 32

/-- `UInt(ROR(x<e-1:0>, r))` for `r < e`. -/
def rorN (e x r : Nat) : Nat := ((x >>> r) ||| (x <<< (e - r))) % 2 ^ e

/-- `UInt(Replicate(x<e-1:0>, d / e))`, for `e` dividing `d`: the closed form
`x * (2^d - 1) / (2^e - 1)`. -/
def replicateN (x e d : Nat) : Nat := x * ((2 ^ d - 1) / (2 ^ e - 1))

/-- `HighestSetBit(x)` for `x > 0` (`Nat.log2`, kernel-accelerated). -/
def highestSetBit (x : Nat) : Nat := Nat.log2 x

/-- `DecodeBitMasks(immN, imms, immr, immediate)` at datasize `M`:
`(wmask, tmask)` as values below `2 ^ M`, or `none` where the pseudocode
says UNDEFINED. -/
def decodeBitMasks (immN imms immr : Nat) (immediate : Bool) (M : Nat) : Option (Nat × Nat) :=
  -- len = HighestSetBit(immN:NOT(imms))
  let v := immN * 64 + (63 - imms)
  if v = 0 then .none else
  let len := highestSetBit v
  if len < 1 then .none else
  if M < 2 ^ len then .none else
  let levels := ones len
  if immediate && (imms &&& levels) == levels then .none else
  let S := imms &&& levels
  let R := immr &&& levels
  let esize := 2 ^ len
  let diff := (S + 64 - R) % 64
  let d := diff % esize
  let welem := ones (S + 1)
  let telem := ones (d + 1)
  .some (replicateN (rorN esize welem R) esize M, replicateN telem esize M)

/-- Bit reversal of the low `n` bits of `x` (`RBIT`), structural in `n`. -/
def rbitN (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (x % 2) * 2 ^ n + rbitN (x / 2) n

/-- Byte reversal of the low `n` bytes of `x`, structural in `n`. -/
def revBytesN (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (x % 256) * 2 ^ (8 * n) + revBytesN (x / 256) n

/-- `REV`-family: reverse the bytes within each `c`-byte container of the
low `k` containers of `x`. -/
def revContainersN (x c : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => revBytesN (x % 2 ^ (8 * c)) c + 2 ^ (8 * c) * revContainersN (x / 2 ^ (8 * c)) c k

/-- `CountLeadingZeroBits` of the `w`-bit value `x`. -/
def clzN (w x : Nat) : Nat := if x = 0 then w else w - 1 - Nat.log2 x

/-- `CountLeadingSignBits` of the `w`-bit value `x`:
`CountLeadingZeroBits(x<w-1:1> EOR x<w-2:0>)`. -/
def clsN (w x : Nat) : Nat := clzN (w - 1) ((x >>> 1) ^^^ (x % 2 ^ (w - 1)))

/-! ## Little-endian bytes -/

/-- The little-endian value of the `n` bytes at `a`. -/
def readLE (mem : BitVec 64 → BitVec 8) (a : BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 => (mem a).toNat + 256 * readLE mem (a + 1) n

/-- Byte update of a memory function. -/
def write8 (mem : BitVec 64 → BitVec 8) (a : BitVec 64) (b : BitVec 8) : BitVec 64 → BitVec 8 :=
  fun x => if x = a then b else mem x

/-- Write the `n` low bytes of `v`, little-endian, at `a` (one closure
layer per write; addresses wrap modulo 2^64). -/
def writeLE (mem : BitVec 64 → BitVec 8) (a : BitVec 64) (v n : Nat) : BitVec 64 → BitVec 8 :=
  fun x =>
    let off := (x - a).toNat
    if off < n then BitVec.ofNat 8 (v >>> (8 * off)) else mem x

end Arm64

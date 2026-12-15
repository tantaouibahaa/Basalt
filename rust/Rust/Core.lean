/-!
# The semantics of translated Rust

`basalt-rust` turns a small subset of Rust into definitions that use only
what this file defines (and the standard library's `UInt64`, `Bool`,
`Option`, `Prod`). `rust/README.md` describes the subset and the
translation; this file is the semantics it targets.

* A translated function returns a `Rust.Out`: `ok` with its value, or
  `panic` (pt-os builds with `panic = "abort"`, so a panic ends the
  system), or `ub` for the undefined behaviour the translation detects
  (a misaligned or null raw-pointer access).
* `usize` and `u64` are `UInt64` (pt-os targets `aarch64`, where `usize`
  is 64 bits). Arithmetic that can overflow takes the build's
  `Overflow` mode: `panic` with overflow checks (Rust's debug profile),
  `wrap` without (pt-os's release profile). Division by zero and an out of
  bounds index panic in both.
* An array `[T; N]` is a function `Nat → T`; its length is part of its
  Rust type, so the translator passes it to every `index`/`update`.
* Raw memory, reached only through the three `unsafe` primitives the
  subset admits, is a byte map `Mem` (little-endian, as on pt-os's
  targets).
-/

import UInt

namespace Rust

/-! ## Outcomes -/

/-- The outcome of running translated code. -/
inductive Out (α : Type) where
  | ok (a : α)
  | panic
  | ub

/-- Sequencing: a panic or undefined behaviour ends the computation. -/
def bind {α β : Type} (x : Out α) (f : α → Out β) : Out β :=
  match x with
  | .ok a => f a
  | .panic => .panic
  | .ub => .ub

theorem bind_ok {α β : Type} (a : α) (f : α → Out β) : bind (.ok a) f = f a := rfl
theorem bind_panic {α β : Type} (f : α → Out β) : bind (.panic : Out α) f = .panic := rfl
theorem bind_ub {α β : Type} (f : α → Out β) : bind (.ub : Out α) f = .ub := rfl

theorem ok_inj {α : Type} {a b : α} (h : (Out.ok a : Out α) = .ok b) : a = b := by
  injection h

theorem ok_ne_panic {α : Type} {a : α} (h : (Out.ok a : Out α) = .panic) : False := by
  cases h

theorem ok_ne_ub {α : Type} {a : α} (h : (Out.ok a : Out α) = .ub) : False := by
  cases h

theorem panic_ne_ub {α : Type} (h : (Out.panic : Out α) = .ub) : False := by
  cases h

/-- If `bind x f` succeeds, so did `x`. -/
theorem bind_eq_ok {α β : Type} {x : Out α} {f : α → Out β} {b : β} (h : bind x f = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | panic => cases h
  | ub => cases h

/-- If `bind x f` is not `ub`, neither is `x`. -/
theorem bind_ne_ub {α β : Type} {x : Out α} {f : α → Out β} (h : x ≠ .ub) (hf : ∀ a, f a ≠ .ub) :
    bind x f ≠ .ub := by
  cases x with
  | ok a => exact hf a
  | panic => exact fun e => by cases e
  | ub => exact absurd rfl h

/-- `Result<T, E>`. -/
inductive Result (α ε : Type) where
  | ok (a : α)
  | err (e : ε)

/-! ## Integer arithmetic (`usize`/`u64`) -/

/-- Whether arithmetic overflow panics (overflow checks on) or wraps. -/
inductive Overflow where
  | panic
  | wrap

/-- What an overflowing operation does: panic, or return the wrapped value. -/
def overflow (ov : Overflow) (v : UInt64) : Out UInt64 :=
  match ov with
  | .panic => .panic
  | .wrap => .ok v

/-- `a + b`. -/
def add (ov : Overflow) (a b : UInt64) : Out UInt64 :=
  if a.toNat + b.toNat < UInt64.size then .ok (a + b) else overflow ov (a + b)

/-- `a - b`. -/
def sub (ov : Overflow) (a b : UInt64) : Out UInt64 :=
  if b.toNat ≤ a.toNat then .ok (a - b) else overflow ov (a - b)

/-- `a * b`. -/
def mul (ov : Overflow) (a b : UInt64) : Out UInt64 :=
  if a.toNat * b.toNat < UInt64.size then .ok (a * b) else overflow ov (a * b)

/-- `a / b`: panics on a zero divisor in every profile. -/
def div (a b : UInt64) : Out UInt64 :=
  if b.toNat = 0 then .panic else .ok (a / b)

/-- `a % b`: panics on a zero divisor in every profile. -/
def rem (a b : UInt64) : Out UInt64 :=
  if b.toNat = 0 then .panic else .ok (a % b)

/-- `a << b`: a shift by 64 or more overflows (without overflow checks the
amount is taken modulo 64, which `<<<` on `UInt64` already does). -/
def shl (ov : Overflow) (a b : UInt64) : Out UInt64 :=
  if b.toNat < 64 then .ok (a <<< b) else overflow ov (a <<< b)

/-- `a >> b`, like `shl`. -/
def shr (ov : Overflow) (a b : UInt64) : Out UInt64 :=
  if b.toNat < 64 then .ok (a >>> b) else overflow ov (a >>> b)

/-- `a.is_multiple_of(b)`: with `b = 0`, whether `a = 0`. Never panics. -/
def isMultipleOf (a b : UInt64) : Bool :=
  if b.toNat = 0 then decide (a.toNat = 0) else decide (a.toNat % b.toNat = 0)

/-- `a.div_ceil(b)`: panics if `b = 0`, cannot overflow. -/
def divCeil (a b : UInt64) : Out UInt64 :=
  if b.toNat = 0 then .panic
  else .ok (UInt64.ofNat (a.toNat / b.toNat + (if a.toNat % b.toNat = 0 then 0 else 1)))

/-- `a.div_ceil(b)` in a constant expression (rustc rejects `b = 0` there). -/
def constDivCeil (a b : UInt64) : UInt64 :=
  UInt64.ofNat (a.toNat / b.toNat + (if a.toNat % b.toNat = 0 then 0 else 1))

/-- `a.next_multiple_of(b)`: panics if `b = 0`; the rounding up can
overflow. -/
def nextMultipleOf (ov : Overflow) (a b : UInt64) : Out UInt64 :=
  if b.toNat = 0 then .panic
  else if a.toNat % b.toNat = 0 then .ok a
  else add ov a (b - UInt64.ofNat (a.toNat % b.toNat))

/-- `a.max(b)`. -/
def max (a b : UInt64) : UInt64 := if a.toNat ≤ b.toNat then b else a

/-- `a.min(b)`. -/
def min (a b : UInt64) : UInt64 := if a.toNat ≤ b.toNat then a else b

theorem add_ok (ov : Overflow) {a b : UInt64} (h : a.toNat + b.toNat < UInt64.size) : add ov a b = .ok (a + b) :=
  if_pos h

theorem sub_ok (ov : Overflow) {a b : UInt64} (h : b.toNat ≤ a.toNat) : sub ov a b = .ok (a - b) :=
  if_pos h

theorem add_wrap (a b : UInt64) : add .wrap a b = .ok (a + b) := by
  unfold add
  by_cases h : a.toNat + b.toNat < UInt64.size
  · rw [if_pos h]
  · rw [if_neg h]; rfl

theorem sub_wrap (a b : UInt64) : sub .wrap a b = .ok (a - b) := by
  unfold sub
  by_cases h : b.toNat ≤ a.toNat
  · rw [if_pos h]
  · rw [if_neg h]; rfl

theorem overflow_ne_ub (ov : Overflow) (v : UInt64) : overflow ov v ≠ .ub := by
  cases ov with
  | panic => exact fun e => by cases e
  | wrap => exact fun e => by cases e

theorem add_ne_ub (ov : Overflow) (a b : UInt64) : add ov a b ≠ .ub := by
  unfold add
  by_cases h : a.toNat + b.toNat < UInt64.size
  · rw [if_pos h]; exact fun e => by cases e
  · rw [if_neg h]; exact overflow_ne_ub ov _

theorem sub_ne_ub (ov : Overflow) (a b : UInt64) : sub ov a b ≠ .ub := by
  unfold sub
  by_cases h : b.toNat ≤ a.toNat
  · rw [if_pos h]; exact fun e => by cases e
  · rw [if_neg h]; exact overflow_ne_ub ov _

theorem shl_ne_ub (ov : Overflow) (a b : UInt64) : shl ov a b ≠ .ub := by
  unfold shl
  by_cases h : b.toNat < 64
  · rw [if_pos h]; exact fun e => by cases e
  · rw [if_neg h]; exact overflow_ne_ub ov _

/-! ## Arrays -/

/-- `[α; N]`: the length `N` is carried by the Rust type, not the value. -/
def Arr (α : Type) : Type := Nat → α

/-- `[v; N]`, and `a.fill(v)`. -/
def Arr.repeat {α : Type} (v : α) : Arr α := fun _ => v

/-- `a[i]` for an array of length `n`. -/
def index {α : Type} (n : Nat) (a : Arr α) (i : UInt64) : Out α :=
  if i.toNat < n then .ok (a i.toNat) else .panic

/-- `a[i] = v` for an array of length `n`: the new array. -/
def update {α : Type} (n : Nat) (a : Arr α) (i : UInt64) (v : α) : Out (Arr α) :=
  if i.toNat < n then .ok (fun j => if j = i.toNat then v else a j) else .panic

theorem index_ok {α : Type} {n : Nat} (a : Arr α) {i : UInt64} (h : i.toNat < n) : index n a i = .ok (a i.toNat) :=
  if_pos h

theorem update_ok {α : Type} {n : Nat} (a : Arr α) {i : UInt64} (v : α) (h : i.toNat < n) :
    update n a i v = .ok (fun j => if j = i.toNat then v else a j) :=
  if_pos h

/-! ## Raw memory -/

/-- Physical memory, byte by byte. -/
def Mem : Type := Nat → UInt8

/-- The little-endian 64-bit word at `a`. -/
def le64 (m : Mem) (a : Nat) : UInt64 :=
  UInt64.ofNat ((m a).toNat + 2 ^ 8 * (m (a + 1)).toNat + 2 ^ 16 * (m (a + 2)).toNat + 2 ^ 24 * (m (a + 3)).toNat
    + 2 ^ 32 * (m (a + 4)).toNat + 2 ^ 40 * (m (a + 5)).toNat + 2 ^ 48 * (m (a + 6)).toNat + 2 ^ 56 * (m (a + 7)).toNat)

/-- Byte `k` (`0 ≤ k < 8`) of the little-endian encoding of `v`. -/
def byteOf (v : UInt64) (k : Nat) : UInt8 := UInt8.ofNat (v.toNat / 2 ^ (8 * k))

/-- `(a as *const usize).read()`: undefined unless `a` is non-null and
8-aligned (that `a` is valid for reads is not checked: see
`rust/README.md`). -/
def readUsize (m : Mem) (a : UInt64) : Out UInt64 :=
  if a.toNat = 0 then .ub
  else if a.toNat % 8 = 0 then .ok (le64 m a.toNat) else .ub

/-- `(a as *mut usize).write(v)`: the new memory; undefined unless `a` is
non-null and 8-aligned. -/
def writeUsize (m : Mem) (a v : UInt64) : Out Mem :=
  if a.toNat = 0 then .ub
  else if a.toNat % 8 = 0 then
    .ok (fun x => if a.toNat ≤ x ∧ x < a.toNat + 8 then byteOf v (x - a.toNat) else m x)
  else .ub

/-- `core::ptr::write_bytes(a as *mut u8, b, n)`: the new memory;
undefined if `a` is null or the `n` bytes wrap around the address space. -/
def writeBytes (m : Mem) (a : UInt64) (b : UInt8) (n : UInt64) : Out Mem :=
  if a.toNat = 0 then .ub
  else if a.toNat + n.toNat ≤ UInt64.size then
    .ok (fun x => if a.toNat ≤ x ∧ x < a.toNat + n.toNat then b else m x)
  else .ub

end Rust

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

/-- `a.saturating_add(b)`: `usize::MAX` when the sum does not fit. -/
def satAdd (a b : UInt64) : UInt64 := if a.toNat + b.toNat < UInt64.size then a + b else 0xffffffffffffffff

/-- `a.saturating_sub(b)`. -/
def satSub (a b : UInt64) : UInt64 := if b ≤ a then a - b else 0

/-- `a.checked_add(b)`. -/
def checkedAdd (a b : UInt64) : Option UInt64 := if a.toNat + b.toNat < UInt64.size then .some (a + b) else .none

/-- `a.checked_sub(b)`. -/
def checkedSub (a b : UInt64) : Option UInt64 := if b.toNat ≤ a.toNat then .some (a - b) else .none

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

/-! ## Casts -/

/-- `x as u64` for `x : u8`. -/
def u8ToU64 (x : UInt8) : UInt64 := x.toUInt64

/-- `x as u8` for `x : u64`/`usize`: truncation to the low 8 bits. -/
def u64ToU8 (x : UInt64) : UInt8 := x.toUInt8

/-! ## `Option` and `Result` methods -/

/-- `o.ok_or(e)`. -/
def okOr {α ε : Type} (o : Option α) (e : ε) : Result α ε :=
  match o with
  | .some a => .ok a
  | .none => .err e

/-- `r.ok()`. -/
def resultOk {α ε : Type} (r : Result α ε) : Option α :=
  match r with
  | .ok a => .some a
  | .err _ => .none

/-- `[a0, a1, ...]`: the array of the listed elements (`d` past the end,
which no checked index reaches). -/
def Arr.ofList {α : Type} (d : α) : List α → Arr α
  | [] => fun _ => d
  | a :: l => fun i => match i with
    | 0 => a
    | i + 1 => Arr.ofList d l i

/-! ## Raw pointers

A raw pointer is its address (`UInt64`). `p.add(n)` for a pointer to
elements of `size` bytes is undefined if the offset `size * n` exceeds
`isize::MAX` or the address wraps around; that it stays within one
allocation is not checked (`rust/README.md`, trusted base). -/

def ptrAdd (size : Nat) (p n : UInt64) : Out UInt64 :=
  if size * n.toNat < 2 ^ 63 then
    (if p.toNat + size * n.toNat < UInt64.size then .ok (UInt64.ofNat (p.toNat + size * n.toNat)) else .ub)
  else .ub

/-! ## Loops

A loop body returns a `Ctl`: `next s` at the end of the body or at
`continue` (with the new values `s` of the variables the loop assigns),
`brk s` at `break`, `ret r` at a `return` (with the function's result
`r`). -/

inductive Ctl (σ ρ : Type) where
  | next (s : σ)
  | brk (s : σ)
  | ret (r : ρ)

/-- At most `n` iterations from index `i`; structural on `n`. -/
def forN {σ ρ : Type} : Nat → UInt64 → σ → (UInt64 → σ → Out (Ctl σ ρ)) → Out (Ctl σ ρ)
  | 0, _, s, _ => .ok (.next s)
  | n + 1, i, s, body => bind (body i s) (fun c => match c with
    | .next s' => forN n (i + 1) s' body
    | .brk s' => .ok (.brk s')
    | .ret r => .ok (.ret r))

/-- `for i in lo..hi { body }`: the body runs for `i = lo, lo + 1, …,
hi - 1` (not at all if `hi ≤ lo`). The number of iterations,
`hi - lo`, is the measure; the recursion (`forN`) is structural on it,
so the kernel checks that the loop terminates. `i + 1` cannot wrap:
`i < hi`. -/
def forRange {σ ρ : Type} (lo hi : UInt64) (s : σ) (body : UInt64 → σ → Out (Ctl σ ρ)) : Out (Ctl σ ρ) :=
  forN (hi.toNat - lo.toNat) lo s body

/-- At most `n` iterations of a `loop` whose measure `m` must decrease. -/
def loopN {σ ρ : Type} (m : σ → Nat) : Nat → σ → (σ → Out (Ctl σ ρ)) → Out (Ctl σ ρ)
  | 0, _, _ => .ub
  | n + 1, s, body => bind (body s) (fun c => match c with
    | .next s' => if m s' < m s then loopN m n s' body else .ub
    | .brk s' => .ok (.brk s')
    | .ret r => .ok (.ret r))

/-- `loop { body }` with a measure `m` (a hint of the translation unit)
that each iteration must decrease. On a run where it does, the result is
the loop's (`m s + 1` iterations of fuel always suffice); on a run where it
does not, the outcome is `ub`: the translation makes no claim about it. A
proof that the outcome is not `ub` thus proves that the loop terminates. -/
def loopDec {σ ρ : Type} (m : σ → Nat) (s : σ) (body : σ → Out (Ctl σ ρ)) : Out (Ctl σ ρ) :=
  loopN m (m s + 1) s body

/-- A thread's run loop (`process_main`'s `loop`, which need not end): at most
`n` iterations of `body` from `s` (`n` an input of the run, `St.iters`); a run
iterating more claims nothing (`ub`). No measure: one iteration is a step of
its own (the translation's `f.loop_1`). -/
def loopFuel {σ ρ : Type} : Nat → σ → (σ → Out (Ctl σ ρ)) → Out (Ctl σ ρ)
  | 0, _, _ => .ub
  | n + 1, s, body => bind (body s) (fun c => match c with
    | .next s' => loopFuel n s' body
    | .brk s' => .ok (.brk s')
    | .ret r => .ok (.ret r))

/-- A loop measure written with checked arithmetic: its value, or `0` if
it panics (then it cannot decrease, and `loopDec` gives `ub`). -/
def measureOf : Out UInt64 → Nat
  | .ok n => n.toNat
  | _ => 0

/-- After a loop: `next`/`brk` continue with the loop's variables, `ret`
returns. -/
def loopThen {σ ρ β : Type} (c : Ctl σ ρ) (k : σ → Out β) (ret : ρ → Out β) : Out β :=
  match c with
  | .next s => k s
  | .brk s => k s
  | .ret r => ret r

/-! ## Objects

A struct a unit declares as an *object* (`rust/README.md`) is only used
through shared references (`&T`, `&Arc<T>`), which are its address. Each
of its modelled fields is a `Field`: the field's value in every object of
the type, by address. An atomic's `load`, `store` and `swap` read and
update it (single core, or the lock that serializes the callers: the
memory ordering argument has no meaning here); an `UnsafeCell` field is
read in place. -/

/-- One field of every object of a type, by the object's address. -/
def Field (α : Type) : Type := UInt64 → α

/-- The field with object `p`'s value replaced by `v`. -/
def Field.set {α : Type} (f : Field α) (p : UInt64) (v : α) : Field α :=
  fun q => if q = p then v else f q

theorem Field.set_same {α : Type} (f : Field α) (p : UInt64) (v : α) : Field.set f p v p = v := if_pos rfl

theorem Field.set_other {α : Type} (f : Field α) {p q : UInt64} (v : α) (h : q ≠ p) : Field.set f p v q = f q :=
  if_neg h

/-- `&*(p as *const T)` for an object type `T`: undefined if `p` is null or
not 8-aligned (that it points to a live `T` is not checked: `rust/README.md`,
trusted base). -/
def objRef (p : UInt64) : Out UInt64 :=
  if p.toNat = 0 then .ub else if p.toNat % 8 = 0 then .ok p else .ub

/-- `o.expect(msg)`: panics on `None`. -/
def expect {α : Type} (o : Option α) : Out α :=
  match o with
  | .some a => .ok a
  | .none => .panic

/-- `addr_of!(S.0[i])` for a `static mut` `S` at `base` whose field `0`
(at offset 0, `repr(C)`) is an array of `n` elements of `size` bytes:
panics if `i ≥ n` (the place's bounds check), undefined if the address
wraps around. -/
def elemAddr (n size : Nat) (base i : UInt64) : Out UInt64 :=
  if i.toNat < n then
    (if base.toNat + size * i.toNat < UInt64.size then .ok (UInt64.ofNat (base.toNat + size * i.toNat)) else .ub)
  else .panic

end Rust

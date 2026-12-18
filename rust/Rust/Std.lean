/-!
# The library the scheduler uses: heap, `Arc`, lists

What `basalt-rust` translates calls of `alloc` (`Vec`, `VecDeque`,
`Arc`, `Layout`, `dealloc`) and a few `core` functions into, for the units
that declare a heap (`Unit::heap`) and count `Arc`s (`Unit::arcs`);
`rust/README.md` says which calls and how.

* The kernel heap is `Heap`: the allocator's answers are an input of the
  run (`fails`: whether the `n`-th allocation fails), and every block
  freed is logged (`frees`). A collection that grows may allocate; a
  failed allocation aborts (`handle_alloc_error`), a `panic` here. The
  addresses the allocator returns lie in the kernel heap, which
  `ptos-spec/ASSUMPTIONS.md` assumes disjoint from page-table and user
  frames; the contents of heap blocks (a `VecDeque`'s buffer, a `Tcb`)
  are the translation's fields and lists, not `Rust.Mem`.
* An `Arc<T>` is the address of its `T`. The strong counts of the `T`s
  are a field of the state (`St.T_strong : Field Nat`): `clone` adds one
  (aborting past `isize::MAX`, as Rust does), dropping takes one away and
  frees the object at zero (logged in `Heap.frees`), `into_raw` keeps the
  count, `from_raw` takes the reference back. Cloning, dropping or
  re-taking an `Arc` whose count is zero (its object is freed: a use after
  free, or a double free) is `ub`.
* A `Vec<T>` or `VecDeque<T>` is a `List T` (a `VecDeque` front first).
-/

import Rust.Core

namespace Rust

/-! ## The kernel heap -/

/-- The kernel heap, as the translated code sees it. -/
structure Heap where
  /-- Whether the `n`-th allocation attempt of the run fails. -/
  fails : Nat → Bool
  /-- The number of allocation attempts so far. -/
  tries : Nat
  /-- The blocks freed so far (their addresses), oldest first. -/
  frees : List UInt64

/-- A collection grows (`push`, `push_back`): it may allocate; if the
allocation fails, the kernel aborts. -/
def Heap.grow (h : Heap) : Out Heap :=
  if h.fails h.tries = true then .panic else .ok { h with tries := h.tries + 1 }

/-- `alloc::alloc::Layout`. -/
structure Layout where
  size : UInt64
  align : UInt64

/-- `Layout::from_size_align(size, align)`: an error unless `align` is a
power of two and `size` rounded up to it is at most `isize::MAX`. -/
def Layout.fromSizeAlign (size align : UInt64) : Result Layout Unit :=
  if align ≠ 0 ∧ (align &&& (align - 1)) = 0 ∧ size.toNat + (align.toNat - 1) ≤ 2 ^ 63 - 1 then
    .ok ⟨size, align⟩
  else .err ()

/-- `r.unwrap()` for a `Result`: panics on an error. -/
def unwrapResult {α ε : Type} (r : Result α ε) : Out α :=
  match r with
  | .ok a => .ok a
  | .err _ => .panic

/-- `dealloc(p, layout)`: the block at `p` is freed. -/
def Heap.dealloc (h : Heap) (p : UInt64) (_l : Layout) : Out Heap :=
  .ok { h with frees := h.frees ++ [p] }

/-! ## `Arc` -/

/-- `Arc::clone` of the `Arc` at `p`. -/
def Arc.clone (n : Field Nat) (p : UInt64) : Out (Field Nat) :=
  if n p = 0 then .ub else if 2 ^ 63 - 1 < n p then .panic else .ok (Field.set n p (n p + 1))

/-- `clone` of an `Option<Arc<T>>`. -/
def Arc.cloneOpt (n : Field Nat) (o : Option UInt64) : Out (Field Nat) :=
  match o with
  | .none => .ok n
  | .some p => Arc.clone n p

/-- Dropping the `Arc` at `p`: the last reference frees the object. -/
def Arc.drop (n : Field Nat) (h : Heap) (p : UInt64) : Out (Field Nat × Heap) :=
  if n p = 0 then .ub
  else if n p = 1 then .ok (Field.set n p 0, { h with frees := h.frees ++ [p] })
  else .ok (Field.set n p (n p - 1), h)

/-- Dropping an `Option<Arc<T>>`. -/
def Arc.dropOpt (n : Field Nat) (h : Heap) (o : Option UInt64) : Out (Field Nat × Heap) :=
  match o with
  | .none => .ok (n, h)
  | .some p => Arc.drop n h p

/-- `Arc::from_raw(p)`: the reference `Arc::into_raw` gave up. -/
def Arc.fromRaw (n : Field Nat) (p : UInt64) : Out UInt64 :=
  if n p = 0 then .ub else .ok p

/-! ## Lists (`Vec`, `VecDeque`) -/

/-- `v.len()`. -/
def len {α : Type} (l : List α) : UInt64 := UInt64.ofNat l.length

/-- Remove the element at index `i`, if any. -/
def removeAt {α : Type} : List α → Nat → Option α × List α
  | [], _ => (.none, [])
  | a :: l, 0 => (.some a, l)
  | a :: l, i + 1 => ((removeAt l i).1, a :: (removeAt l i).2)

/-- `VecDeque::remove(i)`: the element and the rest (`None` if `i` is out
of bounds). -/
def dequeRemove {α : Type} (l : List α) (i : UInt64) : Option α × List α := removeAt l i.toNat

/-- `l.iter().position(f)`, with `f` reading and changing the state. -/
def positionM {α σ : Type} (f : α → σ → Out (Bool × σ)) : List α → σ → Out (Option UInt64 × σ)
  | [], s => .ok (.none, s)
  | a :: l, s => bind (f a s) (fun r =>
      if r.1 = true then .ok (.some 0, r.2)
      else bind (positionM f l r.2) (fun q => .ok (Option.map (fun i => i + 1) q.1, q.2)))

/-! ## `Option` -/

/-- `o.is_none_or(f)`. -/
def isNoneOrM {α σ : Type} (f : α → σ → Out (Bool × σ)) (o : Option α) (s : σ) : Out (Bool × σ) :=
  match o with
  | .none => .ok (true, s)
  | .some a => f a s

/-! ## Loops and integers -/

/-- At most `n` iterations from index `i - 1` down. -/
def forNRev {σ ρ : Type} : Nat → UInt64 → σ → (UInt64 → σ → Out (Ctl σ ρ)) → Out (Ctl σ ρ)
  | 0, _, s, _ => .ok (.next s)
  | n + 1, i, s, body => bind (body (i - 1) s) (fun c => match c with
    | .next s' => forNRev n (i - 1) s' body
    | .brk s' => .ok (.brk s')
    | .ret r => .ok (.ret r))

/-- `for i in (lo..hi).rev() { body }`: `i = hi - 1, …, lo`. -/
def forRangeRev {σ ρ : Type} (lo hi : UInt64) (s : σ) (body : UInt64 → σ → Out (Ctl σ ρ)) : Out (Ctl σ ρ) :=
  forNRev (hi.toNat - lo.toNat) hi s body

/-- `a.saturating_sub(b)`. -/
def satSub (a b : UInt64) : UInt64 := if b ≤ a then a - b else 0

/-- `a << b` for a `u8` `a` and a `usize` `b`: overflows if `b ≥ 8`. -/
def shl8 (ov : Overflow) (a : UInt8) (b : UInt64) : Out UInt8 :=
  if b.toNat < 8 then .ok (a <<< UInt8.ofNat b.toNat)
  else match ov with
    | .panic => .panic
    | .wrap => .ok (a <<< UInt8.ofNat b.toNat)

/-- `Heap.grow` when `collect` builds a `Vec` of `n` elements: one block,
none for an empty one. -/
def Heap.collect (h : Heap) (n : UInt64) : Out Heap :=
  if n = 0 then .ok h else h.grow

/-- The values of an `Option`: none or one. -/
def optToList {α : Type} : Option α → List α
  | .none => []
  | .some a => [a]

/-- `v.extend(o)` of an `Option`: a `push` of its value, if any. -/
def Heap.extendOpt {α : Type} (h : Heap) : Option α → Out Heap
  | .none => .ok h
  | .some _ => h.grow

/-! ## Devices -/

/-- `platform::send_resched_ipi(cpu)`: a write to the interrupt controller
(the GIC's `GICD_SGIR` on `virt`, the BCM2836 mailbox on `rpi`). Those
registers are MMIO outside the memory the model contains, and the write
changes nothing the model holds: the target core takes an interrupt
later, which the model of that core's run accounts for. -/
def sendReschedIpi (_cpu : UInt64) : Out Unit := .ok ()

/-- `arch::halt()`: IRQs and the other exceptions masked, then `wfe` for
ever. The core stops; like a panic (pt-os aborts), the run ends here. -/
def halt : Out Unit := .panic

/-! ## Formatted output -/

/-- An argument of `format_args!`: an integer (its value) or a string
(`&str`: its UTF-8 bytes). -/
inductive FmtArg where
  | int (n : Nat)
  | str (s : List UInt8)

/-- `format_args!(template, args..)`: the format string as written (its
escapes processed, with `writeln!`'s newline at the end) and the
arguments, in order. -/
structure Fmt where
  template : List UInt8
  args : List FmtArg

/-- The strings `core::fmt` passes to a writer's `write_str`, in order, each
call's `fmt::Result` checked: the first error ends the output and is the
result. -/
def writeAll {σ : Type} (ws : List UInt8 → σ → Out (Result Unit Unit × σ)) : List (List UInt8) → σ → Out (Result Unit Unit × σ)
  | [], st => .ok (.ok (), st)
  | p :: ps, st => bind (ws p st) (fun r =>
      match r.1 with
      | .ok _ => writeAll ws ps r.2
      | .err e => .ok (.err e, r.2))

/-- `w.write_fmt(a)` (`write!(w, ..)`, `writeln!(w, ..)`) for a writer
whose `write_str` is `ws`: the formatter `fmt` (`core::fmt`, a parameter
of the translation: a theorem holds for every formatter) turns `a` into
the strings it hands to `write_str`, in order, and the first error stops
it. -/
def writeFmt {σ : Type} (fmt : Fmt → List (List UInt8)) (ws : List UInt8 → σ → Out (Result Unit Unit × σ)) (a : Fmt)
    (st : σ) : Out (Result Unit Unit × σ) :=
  writeAll ws (fmt a) st

/-- A device access, as `Dev.log` records it. -/
inductive DevAccess where
  /-- A 32-bit MMIO read at address `a` that returned `v`. -/
  | read32 (a : UInt64) (v : UInt32)
  /-- A 32-bit MMIO write of `v` at address `a`. -/
  | write32 (a : UInt64) (v : UInt32)

/-- The devices, as translated code sees them (`Unit::mmio`,
`Unit::dev_regs`).

* What a device read returns is an input of the run: the `k`-th read of
  the MMIO register at `a` returns `mmio a k`, the `k`-th read of a system
  register that is a device (the physical counter) `regs k`. Every run of
  the real code is a run of the translation for some `mmio` and `regs`
  (the values it read, in order), so a theorem for all of them covers
  every behaviour of the devices, whatever they do in between.
* `cnt a` and `nr` count those reads so far, `n` all MMIO reads; `log`
  records the MMIO accesses, oldest first (addresses and values). They
  touch no memory of the model: device registers are not RAM
  (`ptos-spec/ASSUMPTIONS.md`).
* `bound` is the measure of loops that run while a device answers
  (`while let Some(x) = ack()`): such a loop must make an MMIO read in
  every iteration, and runs while `n < bound` (`Dev.left`). A run whose
  loop makes `k` MMIO reads is the translation's for any `bound` above
  `n + k`; for a loop that never ends (a device that never stops
  answering) the translation claims nothing (`loopDec`'s `ub`). -/
structure Dev where
  mmio : UInt64 → Nat → UInt32
  regs : Nat → UInt64
  cnt : Field Nat
  nr : Nat
  n : Nat
  bound : Nat
  log : List DevAccess

/-- The MMIO reads left before `bound`: the measure of a device loop. -/
def Dev.left (d : Dev) : Nat := d.bound - d.n

/-- A read of a system register that is a device (the physical counter):
the next value of the run. -/
def Dev.readReg (d : Dev) : UInt64 × Dev := (d.regs d.nr, { d with nr := d.nr + 1 })

/-- `read_volatile(a as *const u32)` in a device function: the register's
next value (`.ub` on a null or misaligned address, as for any pointer). -/
def mmioRead32 (d : Dev) (a : UInt64) : Out (UInt32 × Dev) :=
  if a.toNat % 4 = 0 ∧ a.toNat ≠ 0 then
    .ok (d.mmio a (d.cnt a),
      { d with cnt := Field.set d.cnt a (d.cnt a + 1), n := d.n + 1, log := d.log ++ [.read32 a (d.mmio a (d.cnt a))] })
  else .ub

/-- `write_volatile(a as *mut u32, v)` in a device function: logged. -/
def mmioWrite32 (d : Dev) (a : UInt64) (v : UInt32) : Out Dev :=
  if a.toNat % 4 = 0 ∧ a.toNat ≠ 0 then .ok { d with log := d.log ++ [.write32 a v] } else .ub

/-! ## `u32` arithmetic -/

/-- `a + b` on `u32`: overflow panics or wraps, as for `usize` (`add`). -/
def add32 (ov : Overflow) (a b : UInt32) : Out UInt32 :=
  if a.toNat + b.toNat < UInt32.size then .ok (a + b)
  else match ov with
    | .panic => .panic
    | .wrap => .ok (a + b)

/-- `a - b` on `u32`. -/
def sub32 (ov : Overflow) (a b : UInt32) : Out UInt32 :=
  if b.toNat ≤ a.toNat then .ok (a - b)
  else match ov with
    | .panic => .panic
    | .wrap => .ok (a - b)

/-- `a * b` on `u32`. -/
def mul32 (ov : Overflow) (a b : UInt32) : Out UInt32 :=
  if a.toNat * b.toNat < UInt32.size then .ok (a * b)
  else match ov with
    | .panic => .panic
    | .wrap => .ok (a * b)

/-- `a << b` on `u32` with a `u32` amount: a shift by 32 or more overflows
(without overflow checks the amount is taken modulo 32, which `<<<` on
`UInt32` already does). -/
def shl32 (ov : Overflow) (a b : UInt32) : Out UInt32 :=
  if b.toNat < 32 then .ok (a <<< b)
  else match ov with
    | .panic => .panic
    | .wrap => .ok (a <<< b)

/-- At most `n` iterations from index `i`, by `step`, on `u32`; structural
on `n`. -/
def forStep32N {σ ρ : Type} : Nat → UInt32 → UInt32 → σ → (UInt32 → σ → Out (Ctl σ ρ)) → Out (Ctl σ ρ)
  | 0, _, _, s, _ => .ok (.next s)
  | n + 1, i, step, s, body => bind (body i s) (fun c => match c with
    | .next s' => forStep32N n (i + step) step s' body
    | .brk s' => .ok (.brk s')
    | .ret r => .ok (.ret r))

/-- `for i in (lo..hi).step_by(step)` over `u32`, `step` a nonzero
literal: the body runs for `i = lo, lo + step, …` while `i < hi`, that is
`⌈(hi - lo) / step⌉` times (none if `hi ≤ lo`); every such `i` is below
`hi`, so `i + step` is only computed past the last one when it no longer
matters (the iterator adds `step` only to yield the next element). -/
def forRangeStep32 {σ ρ : Type} (lo hi step : UInt32) (s : σ) (body : UInt32 → σ → Out (Ctl σ ρ)) : Out (Ctl σ ρ) :=
  forStep32N ((hi.toNat - lo.toNat + (step.toNat - 1)) / step.toNat) lo step s body

/-- At most `n` iterations from index `i`, by `step`, on `usize`;
structural on `n`. -/
def forStepN {σ ρ : Type} : Nat → UInt64 → UInt64 → σ → (UInt64 → σ → Out (Ctl σ ρ)) → Out (Ctl σ ρ)
  | 0, _, _, s, _ => .ok (.next s)
  | n + 1, i, step, s, body => bind (body i s) (fun c => match c with
    | .next s' => forStepN n (i + step) step s' body
    | .brk s' => .ok (.brk s')
    | .ret r => .ok (.ret r))

/-- `for i in (lo..hi).step_by(step)` over `usize`, as `forRangeStep32`. -/
def forRangeStep {σ ρ : Type} (lo hi step : UInt64) (s : σ) (body : UInt64 → σ → Out (Ctl σ ρ)) : Out (Ctl σ ρ) :=
  forStepN ((hi.toNat - lo.toNat + (step.toNat - 1)) / step.toNat) lo step s body

/-! ## `Result`, `Option` and lists, as the interrupt path uses them -/

/-- `r.is_ok()`. -/
def isOk {α ε : Type} (r : Result α ε) : Bool :=
  match r with
  | .ok _ => true
  | .err _ => false

/-- `o.unwrap_or(d)`. -/
def unwrapOr {α : Type} (o : Option α) (d : α) : α :=
  match o with
  | .some a => a
  | .none => d

/-- `o.map(f)`, with `f` reading and changing the state. -/
def mapOptM {α β σ : Type} (f : α → σ → Out (β × σ)) (o : Option α) (s : σ) : Out (Option β × σ) :=
  match o with
  | .none => .ok (.none, s)
  | .some a => bind (f a s) (fun r => .ok (.some r.1, r.2))

/-- The elements `i, i + 1, …` of an array, `n` of them. -/
def Arr.listFrom {α : Type} (a : Arr α) : Nat → Nat → List α
  | _, 0 => []
  | i, k + 1 => a i :: Arr.listFrom a (i + 1) k

/-- The first `n` elements of an array (`S.iter()` of a `static` array of
`n` objects: their addresses). -/
def Arr.toList {α : Type} (a : Arr α) (n : Nat) : List α := Arr.listFrom a 0 n

/-- `for x in v { body }` for a `Vec` `v` (moved): the body on each
element in turn; structural on the list. -/
def forList {σ ρ α : Type} : List α → σ → (α → σ → Out (Ctl σ ρ)) → Out (Ctl σ ρ)
  | [], s, _ => .ok (.next s)
  | a :: l, s, body => bind (body a s) (fun c => match c with
    | .next s' => forList l s' body
    | .brk s' => .ok (.brk s')
    | .ret r => .ok (.ret r))

/-- The number of leading elements satisfying `p`. -/
def prefixLen {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | a :: l => if p a = true then prefixLen p l + 1 else 0

/-- No element satisfies `p`. -/
def noneSat {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: l => if p a = true then false else noneSat p l

/-- `l` is partitioned by `p`: the elements satisfying it come first. -/
def partitioned {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: l => if p a = true then partitioned p l else noneSat p l

/-- `v.partition_point(p)`: a binary search for the end of the prefix
satisfying `p`, which is the prefix's length if `v` is partitioned by
`p`; Rust leaves the result unspecified otherwise, and the translation
claims nothing then (`ub`). `p` is pure. -/
def partitionPoint {α : Type} (p : α → Bool) (l : List α) : Out UInt64 :=
  if partitioned p l = true then .ok (UInt64.ofNat (prefixLen p l)) else .ub

/-- `v.drain(..n).collect()`: the first `n` elements, and the rest (which
stay in `v`); a panic if `n` is past the end. -/
def drainTo {α : Type} (l : List α) (n : UInt64) : Out (List α × List α) :=
  if n.toNat ≤ l.length then .ok (l.take n.toNat, l.drop n.toNat) else .panic

/-- `v.first().map_or(d, f)` with `f` pure. -/
def firstMapOr {α β : Type} (l : List α) (d : β) (f : α → β) : β :=
  match l with
  | [] => d
  | a :: _ => f a

/-- `it.any(f)`: `f` on the elements in order until one holds. -/
def anyM {α σ : Type} (f : α → σ → Out (Bool × σ)) : List α → σ → Out (Bool × σ)
  | [], s => .ok (false, s)
  | a :: l, s => bind (f a s) (fun r => if r.1 = true then .ok (true, r.2) else anyM f l r.2)

/-- `it.filter(f).find(g)`: for each element in order, `f`, and `g` if `f`
holds, until `g` holds. -/
def filterFindM {α σ : Type} (f g : α → σ → Out (Bool × σ)) : List α → σ → Out (Option α × σ)
  | [], s => .ok (.none, s)
  | a :: l, s => bind (f a s) (fun r =>
      if r.1 = true then bind (g a r.2) (fun q => if q.1 = true then .ok (.some a, q.2) else filterFindM f g l q.2)
      else filterFindM f g l r.2)

/-- `it.filter(f).min_by_key(k)`: for each element in order, `f`, and its
key `k` if `f` holds; the first element of least key (`lt`: the keys'
order), `best` the one so far. -/
def filterMinByKeyM {α κ σ : Type} (f : α → σ → Out (Bool × σ)) (k : α → σ → Out (κ × σ)) (lt : κ → κ → Bool) :
    Option (α × κ) → List α → σ → Out (Option α × σ)
  | best, [], s => .ok (Option.map Prod.fst best, s)
  | best, a :: l, s => bind (f a s) (fun r =>
      if r.1 = true then bind (k a r.2) (fun q =>
        filterMinByKeyM f k lt (match best with
          | .none => .some (a, q.1)
          | .some b => if lt q.1 b.2 = true then .some (a, q.1) else .some b) l q.2)
      else filterMinByKeyM f k lt best l r.2)

/-! ## The memory map of a process (`os/src/mm.rs`)

Byte slices, `copy_nonoverlapping`, checked integer arithmetic and the
`i64`/`i32` operations the `os` crate's memory code uses. A signed integer
is its two's-complement bits in the unsigned type of its width. -/

/-- A byte slice `&[u8]`/`&mut [u8]`: its address and length. Its bytes
are bytes of the memory (`Mem`), at `ptr .. ptr + len`. -/
structure Slice where
  ptr : UInt64
  len : UInt64

/-- `core::ptr::copy_nonoverlapping(src, dst, n)` of bytes: byte `dst + i`
becomes byte `src + i` for every `i < n`; undefined if a pointer is null,
if a range wraps around the address space, or if the ranges overlap. -/
def copyNonoverlapping (m : Mem) (src dst n : UInt64) : Out Mem :=
  if src.toNat = 0 ∨ dst.toNat = 0 then .ub
  else if UInt64.size < src.toNat + n.toNat ∨ UInt64.size < dst.toNat + n.toNat then .ub
  else if src.toNat < dst.toNat + n.toNat ∧ dst.toNat < src.toNat + n.toNat then .ub
  else .ok (fun x => if dst.toNat ≤ x ∧ x < dst.toNat + n.toNat then m (src.toNat + (x - dst.toNat)) else m x)

/-- `a.checked_add(b)`. -/
def checkedAdd (a b : UInt64) : Option UInt64 := if a.toNat + b.toNat < UInt64.size then .some (a + b) else .none

/-- `a.checked_sub(b)`. -/
def checkedSub (a b : UInt64) : Option UInt64 := if b.toNat ≤ a.toNat then .some (a - b) else .none

/-- Whether the `i64` with bits `a` is negative. -/
def neg64 (a : UInt64) : Bool := decide (2 ^ 63 ≤ a.toNat)

/-- `a < b` for the `i64`s with bits `a` and `b`: a negative one is below
every non-negative one; two of the same sign compare as their bits. -/
def slt64 (a b : UInt64) : Bool :=
  if neg64 a = neg64 b then decide (a.toNat < b.toNat) else neg64 a

/-- `a <= b` for the `i64`s with bits `a` and `b`. -/
def sle64 (a b : UInt64) : Bool :=
  if neg64 a = neg64 b then decide (a.toNat ≤ b.toNat) else neg64 a

/-- `a.unsigned_abs()` for the `i64` with bits `a`. -/
def unsignedAbs64 (a : UInt64) : UInt64 := if neg64 a = true then 0 - a else a

/-- `a as i64` for the `i32` with bits `a`: sign extension. -/
def sext32 (a : UInt32) : UInt64 :=
  if a.toNat < 2 ^ 31 then UInt64.ofNat a.toNat else UInt64.ofNat (a.toNat + (2 ^ 64 - 2 ^ 32))

/-- `if let Some(h) = v.iter_mut().find(p) { h = f(h) }`: the first
element satisfying `p`, if any, replaced by `f` of it. -/
def updateFirst {α : Type} (p : α → Bool) (f : α → α) : List α → List α
  | [] => []
  | a :: l => if p a = true then f a :: l else a :: updateFirst p f l

/-! ## The ELF loader (`os/src/elf.rs`)

`u16` values, reads of a byte slice's bytes in the memory, and
`s.get(lo..hi)`. -/

/-- `x as usize` for a `u16` `x`. -/
def u16ToU64 (x : UInt16) : UInt64 := UInt64.ofNat x.toNat

/-- `s[i]` for a byte slice `s`: the byte at `s.ptr + i`; a panic unless
`i < s.len`. -/
def sliceIndex (m : Mem) (s : Slice) (i : UInt64) : Out UInt8 :=
  if i.toNat < s.len.toNat then .ok (m (s.ptr.toNat + i.toNat)) else .panic

/-- Whether the bytes of the memory from address `a` on are `b`. -/
def bytesAt (m : Mem) (a : Nat) : List UInt8 → Bool
  | [] => true
  | x :: b => decide (m a = x) && bytesAt m (a + 1) b

/-- `s[lo..hi] == *b"…"` for a byte slice `s` and a byte string `b`: a
panic unless `lo ≤ hi ≤ s.len`, then whether the `hi - lo` bytes at
`s.ptr + lo` are `b` (slices of different lengths are not equal). -/
def sliceEqBytes (m : Mem) (s : Slice) (lo hi : UInt64) (b : List UInt8) : Out Bool :=
  if lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat then
    .ok (decide (hi.toNat - lo.toNat = b.length) && bytesAt m (s.ptr.toNat + lo.toNat) b)
  else .panic

/-- `s.get(lo..hi)` for a byte slice `s`: the subslice `s[lo..hi]`, if
`lo ≤ hi ≤ s.len`. -/
def sliceGet (s : Slice) (lo hi : UInt64) : Option Slice :=
  if lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat then .some ⟨s.ptr + lo, hi - lo⟩ else .none

/-! ## Byte arrays on the stack (`os/src/mm.rs`'s `read_u64`, `read_cstr`)

A local `[0u8; N]` whose bytes the code borrows as a slice is in the
memory: the run gives the address of each such stack buffer (`Stack`, an
input, as the heap's answers are), and making one zeroes its `N` bytes. -/

/-- The stack buffers of the run: the address of the `k`-th (an input), and
how many were made so far. -/
structure Stack where
  addr : Nat → UInt64
  n : Nat

/-- `let b = [0u8; len];`: the next stack buffer, its bytes zeroed;
undefined if its address is null or the buffer wraps around the address
space. -/
def stackBuf (m : Mem) (k : Stack) (len : UInt64) : Out (Slice × Mem × Stack) :=
  let a := k.addr k.n
  if a.toNat = 0 ∨ UInt64.size < a.toNat + len.toNat then .ub
  else .ok (⟨a, len⟩, fun x => if a.toNat ≤ x ∧ x < a.toNat + len.toNat then 0 else m x, { k with n := k.n + 1 })

/-- `&x` of a local record where a reference to an object of its type is
expected: the record is on the stack, at the next stack address; undefined if
it is null or not 8-aligned. -/
def stackObj (k : Stack) : Out (UInt64 × Stack) :=
  let a := k.addr k.n
  if a.toNat = 0 ∨ a.toNat % 8 ≠ 0 then .ub else .ok (a, { k with n := k.n + 1 })

/-- `s[lo..hi]` (also `s[..hi]`, `s[lo..]`) for a byte slice `s`: a panic
unless `lo ≤ hi ≤ s.len`. -/
def subslice (s : Slice) (lo hi : UInt64) : Out Slice :=
  if lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat then .ok ⟨s.ptr + lo, hi - lo⟩ else .panic

/-- The `n` bytes of the memory from address `a` on. -/
def bytesFrom (m : Mem) : Nat → Nat → List UInt8
  | _, 0 => []
  | a, n + 1 => m a :: bytesFrom m (a + 1) n

/-- The bytes of a byte slice (`v.extend_from_slice(s)` appends them). -/
def sliceBytes (m : Mem) (s : Slice) : List UInt8 := bytesFrom m s.ptr.toNat s.len.toNat

/-- The index of the first element satisfying `p`, from index `i` on. -/
def posFrom (p : UInt8 → Bool) : List UInt8 → Nat → Option UInt64
  | [], _ => .none
  | x :: l, i => if p x = true then .some (UInt64.ofNat i) else posFrom p l (i + 1)

/-- `s.iter().position(p)` for a byte slice `s` and a pure `p`. -/
def slicePosition (m : Mem) (s : Slice) (p : UInt8 → Bool) : Option UInt64 := posFrom p (sliceBytes m s) 0

/-- The little-endian value of the `n` bytes from address `a` on. -/
def leFrom (m : Mem) : Nat → Nat → Nat
  | _, 0 => 0
  | a, n + 1 => (m a).toNat + 256 * leFrom m (a + 1) n

/-- `u64::from_le_bytes(b)` for an 8-byte array `b` on the stack. -/
def readLe64 (m : Mem) (b : Slice) : Out UInt64 :=
  if b.len.toNat = 8 then .ok (UInt64.ofNat (leFrom m b.ptr.toNat 8)) else .ub

/-! ## The system call layer (`os/src/syscall.rs`)

Strings, byte lists borrowed as slices, byte buffers on the heap, the
`Option`/`Result` combinators with closures that use the state, and the
integer conversions the system call layer uses (`rust/README.md`, "The
system call layer's constructs"). A `String` or `&str` is its UTF-8 bytes. -/

/-- The byte buffers of the run on the heap (`vec![0u8; n]`), and the
buffers byte lists are placed in when they are borrowed as slices: the
address of the `k`-th, of length `len` (an input), and how many were made
so far. -/
structure Bufs where
  addr : Nat → UInt64 → UInt64
  n : Nat

/-- `vec![0u8; len]`: the next buffer, its bytes zeroed; undefined if its
address is null or the buffer wraps around the address space. -/
def heapBuf (m : Mem) (b : Bufs) (len : UInt64) : Out (Slice × Mem × Bufs) :=
  let a := b.addr b.n len
  if a.toNat = 0 ∨ UInt64.size < a.toNat + len.toNat then .ub
  else .ok (⟨a, len⟩, fun x => if a.toNat ≤ x ∧ x < a.toNat + len.toNat then 0 else m x, { b with n := b.n + 1 })

/-- Byte `i` of a list (0 past its end). -/
def byteAt : List UInt8 → Nat → UInt8
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, i + 1 => byteAt l i

/-- A byte list (a `Vec<u8>`, a string, an integer's bytes) borrowed as a
`&[u8]`: its bytes in the next buffer; undefined if its address is null or
the buffer wraps. -/
def placeBytes (m : Mem) (b : Bufs) (l : List UInt8) : Out (Slice × Mem × Bufs) :=
  let a := b.addr b.n (UInt64.ofNat l.length)
  if a.toNat = 0 ∨ UInt64.size ≤ l.length ∨ UInt64.size < a.toNat + l.length then .ub
  else .ok (⟨a, UInt64.ofNat l.length⟩, fun x => if a.toNat ≤ x ∧ x < a.toNat + l.length then byteAt l (x - a.toNat) else m x,
    { b with n := b.n + 1 })

/-- `v.iter().map(|a| a.as_slice()).collect()` for a list of byte lists:
each placed in turn (`placeBytes`). -/
def placeAll (m : Mem) (b : Bufs) : List (List UInt8) → Out (List Slice × Mem × Bufs)
  | [] => .ok ([], m, b)
  | l :: ls => bind (placeBytes m b l) (fun r => bind (placeAll r.2.1 r.2.2 ls) (fun q => .ok (r.1 :: q.1, q.2.1, q.2.2)))

/-- `d.copy_from_slice(b)` for a byte slice `d` of the memory and a byte
list `b`: `b`'s bytes at `d`; a panic if the lengths differ (undefined if
`d` wraps). -/
def copyFromList (m : Mem) (d : Slice) (l : List UInt8) : Out Mem :=
  if d.len.toNat ≠ l.length then .panic
  else if UInt64.size < d.ptr.toNat + l.length then .ub
  else .ok (fun x => if d.ptr.toNat ≤ x ∧ x < d.ptr.toNat + l.length then byteAt l (x - d.ptr.toNat) else m x)

/-- `u32::from_le_bytes(s.try_into().unwrap())` for a byte slice `s` of the
memory: a panic unless it has 4 bytes. -/
def readLe32 (m : Mem) (s : Slice) : Out UInt32 :=
  if s.len.toNat = 4 then .ok (UInt32.ofNat (leFrom m s.ptr.toNat 4)) else .panic

/-- `v.to_le_bytes()` of a `u64`/`i64`. -/
def leBytes64 (v : UInt64) : List UInt8 :=
  [byteOf v 0, byteOf v 1, byteOf v 2, byteOf v 3, byteOf v 4, byteOf v 5, byteOf v 6, byteOf v 7]

/-- `v.to_le_bytes()` of a `u32`/`i32`. -/
def leBytes32 (v : UInt32) : List UInt8 :=
  let w := v.toUInt64
  [byteOf w 0, byteOf w 1, byteOf w 2, byteOf w 3]

/-- `l[lo..hi]` of a byte list: a panic unless `lo ≤ hi ≤ l.len()`. -/
def listSlice (l : List UInt8) (lo hi : UInt64) : Out (List UInt8) :=
  if lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ l.length then .ok ((l.drop lo.toNat).take (hi.toNat - lo.toNat)) else .panic

/-- The bytes of `s` after its last byte `c` (all of `s` without one):
`s.rsplit(c).next()` for an ASCII `c` (never `None`). -/
def strAfterLast (s : List UInt8) (c : UInt8) : List UInt8 :=
  match s with
  | [] => []
  | x :: l => if (l.any (fun y => y == c)) = true then strAfterLast l c else if x == c then l else x :: l

/-- `s.ends_with(c)` for an ASCII `c`. -/
def strEndsWith (s : List UInt8) (c : UInt8) : Bool :=
  match s.reverse with
  | [] => false
  | x :: _ => x == c

/-- `s.contains(c)` for an ASCII `c`. -/
def strContains (s : List UInt8) (c : UInt8) : Bool := s.any (fun x => x == c)

/-- `a == b` of strings. -/
def strEq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | x :: a, y :: b => x == y && strEq a b
  | _, _ => false

/-- The UTF-8 decoder's state: the continuation bytes still needed, and
the range the next one must be in (Unicode, table 3-7). -/
def utf8Go (need lo hi : Nat) : List UInt8 → Bool
  | [] => need == 0
  | b :: l =>
    if need = 0 then
      let n := b.toNat
      if n < 0x80 then utf8Go 0 0x80 0xBF l
      else if 0xC2 ≤ n ∧ n ≤ 0xDF then utf8Go 1 0x80 0xBF l
      else if n = 0xE0 then utf8Go 2 0xA0 0xBF l
      else if (0xE1 ≤ n ∧ n ≤ 0xEC) ∨ n = 0xEE ∨ n = 0xEF then utf8Go 2 0x80 0xBF l
      else if n = 0xED then utf8Go 2 0x80 0x9F l
      else if n = 0xF0 then utf8Go 3 0x90 0xBF l
      else if 0xF1 ≤ n ∧ n ≤ 0xF3 then utf8Go 3 0x80 0xBF l
      else if n = 0xF4 then utf8Go 3 0x80 0x8F l
      else false
    else if lo ≤ b.toNat ∧ b.toNat ≤ hi then utf8Go (need - 1) 0x80 0xBF l
    else false

/-- `core::str::from_utf8(&v)`: the bytes, if they are UTF-8. -/
def fromUtf8 (l : List UInt8) : Result (List UInt8) Unit := if utf8Go 0 0x80 0xBF l = true then .ok l else .err ()

/-- `u32::try_from(x)` of a `u64`. -/
def tryU32 (x : UInt64) : Result UInt32 Unit := if x.toNat < 2 ^ 32 then .ok (UInt32.ofNat x.toNat) else .err ()

/-- `x as u32` (`as i32`) of a `u64`/`i64`: the low 32 bits. -/
def trunc32 (x : UInt64) : UInt32 := UInt32.ofNat x.toNat

/-- `x as u8` of a `u32`: the low 8 bits. -/
def trunc8of32 (x : UInt32) : UInt8 := UInt8.ofNat x.toNat

/-- `[x; n]`: `n` copies of `x`. -/
def replicate {α : Type} : Nat → α → List α
  | 0, _ => []
  | n + 1, x => x :: replicate n x

/-- `x as u32` of a `u8`. -/
def u8ToU32 (x : UInt8) : UInt32 := UInt32.ofNat x.toNat

/-- `b as u32`. -/
def boolToU32 (b : Bool) : UInt32 := if b then 1 else 0

/-- `b as u64` (`as i64`). -/
def boolToU64 (b : Bool) : UInt64 := if b then 1 else 0

/-- `-a` of the `i64` with bits `a`: overflows for `i64::MIN` (a panic with
overflow checks, else `i64::MIN` again). -/
def negI64 (ov : Overflow) (a : UInt64) : Out UInt64 :=
  if a.toNat = 2 ^ 63 then (match ov with | .panic => .panic | .wrap => .ok a) else .ok (0 - a)

/-- `-a` of the `i32` with bits `a`: overflows for `i32::MIN` (as `negI64`). -/
def negI32 (ov : Overflow) (a : UInt32) : Out UInt32 :=
  if a.toNat = 2 ^ 31 then (match ov with | .panic => .panic | .wrap => .ok a) else .ok (0 - a)

/-- `for i in lo..=hi { body }`: the body runs for `i = lo, …, hi` (not at
all if `hi < lo`). -/
def forRangeIncl {σ ρ : Type} (lo hi : UInt64) (s : σ) (body : UInt64 → σ → Out (Ctl σ ρ)) : Out (Ctl σ ρ) :=
  forN (hi.toNat + 1 - lo.toNat) lo s body

/-- `o.filter(p)`. -/
def optFilter {α : Type} (p : α → Bool) (o : Option α) : Option α :=
  match o with
  | .some a => if p a = true then .some a else .none
  | .none => .none

/-- `o.map_or(d, f)` with a pure `f`. -/
def optMapOr {α β : Type} (o : Option α) (d : β) (f : α → β) : β :=
  match o with
  | .some a => f a
  | .none => d

/-- `r.map_err(f)` with a pure `f`. -/
def mapErr {α ε φ : Type} (f : ε → φ) (r : Result α ε) : Result α φ :=
  match r with
  | .ok a => .ok a
  | .err e => .err (f e)

/-- `r.map(f)` with a pure `f`. -/
def mapRes {α β ε : Type} (f : α → β) (r : Result α ε) : Result β ε :=
  match r with
  | .ok a => .ok (f a)
  | .err e => .err e

/-- `r.map(f)`, `f` using the state. -/
def mapResM {α β ε σ : Type} (f : α → σ → Out (β × σ)) (r : Result α ε) (s : σ) : Out (Result β ε × σ) :=
  match r with
  | .ok a => bind (f a s) (fun q => .ok (.ok q.1, q.2))
  | .err e => .ok (.err e, s)

/-- `r.and_then(f)`, `f` using the state. -/
def andThenM {α β ε σ : Type} (f : α → σ → Out (Result β ε × σ)) (r : Result α ε) (s : σ) : Out (Result β ε × σ) :=
  match r with
  | .ok a => f a s
  | .err e => .ok (.err e, s)

/-- `o.is_some_and(f)`, `f` using the state. -/
def isSomeAndM {α σ : Type} (f : α → σ → Out (Bool × σ)) (o : Option α) (s : σ) : Out (Bool × σ) :=
  match o with
  | .some a => f a s
  | .none => .ok (false, s)

/-- `r.is_ok_and(f)`, `f` using the state. -/
def isOkAndM {α ε σ : Type} (f : α → σ → Out (Bool × σ)) (r : Result α ε) (s : σ) : Out (Bool × σ) :=
  match r with
  | .ok a => f a s
  | .err _ => .ok (false, s)

/-- The drop of an `Option` of a value whose drop is `d`. -/
def dropOptM {α σ : Type} (d : α → σ → Out (Unit × σ)) (o : Option α) (s : σ) : Out (Unit × σ) :=
  match o with
  | .some a => d a s
  | .none => .ok ((), s)

/-- The drop of a `Result` whose `Ok` value's drop is `d` (the error owns
nothing). -/
def dropResM {α ε σ : Type} (d : α → σ → Out (Unit × σ)) (r : Result α ε) (s : σ) : Out (Unit × σ) :=
  match r with
  | .ok a => d a s
  | .err _ => .ok ((), s)

/-- The drop of a `Vec` of values whose drop is `d`: front to back. -/
def dropListM {α σ : Type} (d : α → σ → Out (Unit × σ)) : List α → σ → Out (Unit × σ)
  | [], s => .ok ((), s)
  | a :: l, s => bind (d a s) (fun q => dropListM d l q.2)

/-! ## Process creation (`os/src/process.rs`, `Mm::setup_stack`) -/

/-- `l.iter().map(f).sum()` of `usize`s: `f` of each element in turn, added
up from `acc` with `+` (which overflows as the build says, `add`). -/
def sumMapM {α σ : Type} (ov : Overflow) (f : α → σ → Out (UInt64 × σ)) : List α → UInt64 → σ → Out (UInt64 × σ)
  | [], acc, s => .ok (acc, s)
  | x :: l, acc, s => bind (f x s) (fun r => bind (add ov acc r.1) (fun a => sumMapM ov f l a r.2))

/-- `v.resize(n, x)`: the first `n` elements of `v`, or `v` filled up to
`n` elements with `x`. -/
def resize {α : Type} (l : List α) (n : UInt64) (x : α) : List α :=
  if n.toNat ≤ l.length then l.take n.toNat else l ++ replicate (n.toNat - l.length) x

/-! A `BTreeMap<K, V>` is a list of key-value pairs, keys ascending. -/

/-- `m.get(&k)`: the value at `k`, if any. -/
def mapGet {κ ν : Type} [DecidableEq κ] (k : κ) : List (κ × ν) → Option ν
  | [] => .none
  | p :: l => if decide (p.1 = k) = true then .some p.2 else mapGet k l

/-- `m.insert(k, v)`: the value that was at `k`, if any, and the map with
`v` at `k` (keys kept ascending by `lt`). -/
def mapInsert {κ ν : Type} [DecidableEq κ] (lt : κ → κ → Bool) (k : κ) (v : ν) : List (κ × ν) → Option ν × List (κ × ν)
  | [] => (.none, [(k, v)])
  | p :: l =>
    if decide (p.1 = k) = true then (.some p.2, (k, v) :: l)
    else if lt k p.1 = true then (.none, (k, v) :: p :: l)
    else ((mapInsert lt k v l).1, p :: (mapInsert lt k v l).2)

/-- `m.remove(&k)`: the value that was at `k`, if any, and the map without
it. -/
def mapRemove {κ ν : Type} [DecidableEq κ] (k : κ) : List (κ × ν) → Option ν × List (κ × ν)
  | [] => (.none, [])
  | p :: l => if decide (p.1 = k) = true then (.some p.2, l) else ((mapRemove k l).1, p :: (mapRemove k l).2)

/-- `m.values()`: the values, by ascending key. -/
def mapValues {κ ν : Type} (l : List (κ × ν)) : List ν := l.map Prod.snd

/-- `l.filter(f).count()`, `f` using the state (called on each element in
turn). -/
def filterCountM {α σ : Type} (f : α → σ → Out (Bool × σ)) : List α → σ → Out (UInt64 × σ)
  | [], s => .ok (0, s)
  | x :: l, s => bind (f x s) (fun r => bind (filterCountM f l r.2) (fun q => .ok (if r.1 = true then q.1 + 1 else q.1, q.2)))

/-- `it.filter(f).map(g).collect()`: for each element in order, `f`, and `g`
if `f` holds; the values of `g`, in order. -/
def filterMapM {α β σ : Type} (f : α → σ → Out (Bool × σ)) (g : α → σ → Out (β × σ)) : List α → σ → Out (List β × σ)
  | [], s => .ok ([], s)
  | a :: l, s => bind (f a s) (fun r =>
      if r.1 = true then bind (g a r.2) (fun q => bind (filterMapM f g l q.2) (fun t => .ok (q.1 :: t.1, t.2)))
      else filterMapM f g l r.2)

/-- The objects of the run (`Arc::new`): the address of the `k`-th (an
input, as the heap's answers are), and how many were made so far. -/
structure Objs where
  addr : Nat → UInt64
  n : Nat

/-- `Arc::new(v)` of an object whose strong counts are `n`: the next address
of the run, its count 1; undefined if that address is null or an object's
that is alive (count above 0): the allocator returns a free block. -/
def Arc.new (n : Field Nat) (o : Objs) : Out (UInt64 × Field Nat × Objs) :=
  let a := o.addr o.n
  if a.toNat = 0 ∨ n a ≠ 0 then .ub else .ok (a, Field.set n a 1, { o with n := o.n + 1 })

/-- `o.map_or(d, f)`, `f` using the state. -/
def mapOrM {α β σ : Type} (d : β) (f : α → σ → Out (β × σ)) (o : Option α) (s : σ) : Out (β × σ) :=
  match o with
  | .none => .ok (d, s)
  | .some a => f a s

/-- The decimal digits of `n`, at most `fuel` of them (`digits` gives enough). -/
def decimalAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n < 10 then UInt8.ofNat (48 + n) :: acc else decimalAux fuel (n / 10) (UInt8.ofNat (48 + n % 10) :: acc)

/-- `n` in decimal, as `format!("{}", n)` writes it (20 digits suffice for
a `u64`). -/
def decimal (n : Nat) : List UInt8 := decimalAux 20 n []

def hexAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let d := fun (x : Nat) => UInt8.ofNat (if x < 10 then 48 + x else 87 + x)
    if n < 16 then d n :: acc else hexAux fuel (n / 16) (d (n % 16) :: acc)

/-- `n` in hexadecimal with the prefix `0x`, as `format!("{:#x}", n)` writes
it (16 digits suffice for a `u64`). -/
def hexAlt (n : Nat) : List UInt8 := [48, 120] ++ hexAux 16 n []

/-- `q.wait_until(f)` for a wait queue `q`: `f` (a function of the state `S`
it passes along) is called; while it returns `false` the thread blocks on
`q` (`block`: what the rest of the system does meanwhile, as the thread sees
it) and calls it again. `n` bounds how often it blocks (an input of the run:
a run blocking more often claims nothing, `ub`). -/
def waitUntil {S σ : Type} (block : σ → Out (Unit × σ)) (f : S → σ → Out (Bool × S × σ)) : Nat → S → σ → Out (S × σ)
  | 0, x, s => bind (f x s) (fun r => if r.1 = true then .ok (r.2.1, r.2.2) else .ub)
  | n + 1, x, s => bind (f x s) (fun r =>
      if r.1 = true then .ok (r.2.1, r.2.2) else bind (block r.2.2) (fun b => waitUntil block f n r.2.1 b.2))

/-- `q.wait_until_interruptible(f)`: as `waitUntil`, but before blocking
the thread checks whether it was interrupted (`intr`), and then gives up
with `Err(())`. -/
def waitUntilI {S σ : Type} (intr : σ → Out (Bool × σ)) (block : σ → Out (Unit × σ)) (f : S → σ → Out (Bool × S × σ)) :
    Nat → S → σ → Out ((Result Unit Unit × S) × σ)
  | 0, x, s => bind (f x s) (fun r =>
      if r.1 = true then .ok ((.ok (), r.2.1), r.2.2)
      else bind (intr r.2.2) (fun i => if i.1 = true then .ok ((.err (), r.2.1), i.2) else .ub))
  | n + 1, x, s => bind (f x s) (fun r =>
      if r.1 = true then .ok ((.ok (), r.2.1), r.2.2)
      else bind (intr r.2.2) (fun i =>
        if i.1 = true then .ok ((.err (), r.2.1), i.2) else bind (block i.2) (fun b => waitUntilI intr block f n r.2.1 b.2)))

end Rust

/-- `o.is_none()` (the standard library has `Option.isSome` only). -/
def Option.isNone {α : Type} : Option α → Bool
  | .none => true
  | .some _ => false

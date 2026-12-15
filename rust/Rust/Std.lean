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

/-! ## Devices -/

/-- `platform::send_resched_ipi(cpu)`: a write to the interrupt controller
(the GIC's `GICD_SGIR` on `virt`, the BCM2836 mailbox on `rpi`). Those
registers are MMIO outside the memory the model contains, and the write
changes nothing the model holds: the target core takes an interrupt
later, which the model of that core's run accounts for. -/
def sendReschedIpi (_cpu : UInt64) : Out Unit := .ok ()

end Rust

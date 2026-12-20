# `basalt-rust`: safe Rust into Basalt

`basalt-rust` translates a small subset of Rust into Basalt definitions,
so that properties of Rust code can be proved in Basalt. Its units:
- pt-os's physical frame allocator (`src/mem/frame.rs`), refined in
  `ptos-spec/PtOs/Frame*.lean`;
- pt-os's page tables (`src/arch/mmu.rs`), which call the allocator,
  refined in `ptos-spec/PtOs/Mmu{Bits,Refine}.lean`;
- the Rust functions pt-os's exception paths call, a few items each of
  `src/arch/mod.rs` (`irq_save`, `irq_restore`), `src/sched/percpu.rs`
  (`this_cpu`, `irq_stack_top`), `src/sched/mod.rs` (`with_current`,
  `take_user_interrupt`, `irq_exit`, `load_ttbr0`, `set_address_space`),
  `src/arch/user.rs` (`el0_irq_leave`) and `src/kernel.rs` (`irq_exit`),
  proved to be steps of the isolation theorem in
  `ptos-spec/PtOs/El1Rust.lean` (units `ptos-arch`, `ptos-percpu`,
  `ptos-sched`, `ptos-user`, `ptos-kernel`);
- pt-os's scheduler core, `schedule_impl` with what it calls
  (`pick_next`, `try_steal_work`, the run queue, `finish_switch`,
  `reap`, `StackPool::release`, the timer read, ...), from six files
  (unit `ptos-schedule`, `ptos-spec/PtOs/Generated/Schedule.lean`),
  proved accepted in `ptos-spec/PtOs/SchedRust.lean`;
- pt-os's interrupt dispatch, `irq_dispatch` (`src/kernel.rs`) with what
  it calls on the timer and GIC paths of the QEMU `virt` board: the GICv2
  driver's `ack`/`eoi`, `platform::dispatch_irqs`, the scheduler's tick
  `on_tick`, the sleep queue's `wake_expired`, `wake`, `make_ready`,
  `select_cpu` and the run queue, from ten files (unit `ptos-irq`,
  `ptos-spec/PtOs/Generated/Irq.lean`), proved accepted and, under
  stated conditions, to return in `ptos-spec/PtOs/IrqRust.lean`;
- the memory map of a process in pt-os's `os` crate, `os/src/mm.rs` with
  the error numbers of `os/src/errno.rs`: `Mm` over an `AddressSpace` of
  the `ptos-mmu` unit, `map_region`, `sbrk`, `translate`, `check` and the
  copies between user and kernel memory, and the ELF loader
  `os/src/elf.rs` (`load`, with its three reads of the image as opaque
  functions) and the argument reads `read_u64`/`read_cstr` (unit `ptos-mm`,
  `ptos-spec/PtOs/Generated/Mm.lean`), proved in
  `ptos-spec/PtOs/{MmRust,ElfRust,ArgsRust}.lean` to change page
  tables only through the refined `map`/`unmap`/`new` and to copy only to
  and from the process's own frames; the same unit translates the system
  call layer, `os/src/syscall.rs` (`dispatch` and every `sys_*`), with the
  calling `Process` an object (its `mm`, `files`, `cwd`, `pid`, `sid`,
  `group_killed`, `thread`, `parent`, `status`, `kill_status`, `detached`,
  `fault` and `in_syscall` fields, its `Arc`s counted) and the VFS,
  pipes, the console and the process table's accessors opaque (from
  `os/src/process.rs`, `os/src/vfs.rs`, `os/src/lib.rs` and the core
  crate's `src/kernel.rs`, `src/platform/mod.rs`, `src/arch/vectors.rs`,
  `src/arch/user.rs`: the types and the records it reads), and process
  creation and reaping:
  `process::spawn`, `Mm::setup_stack`, `wait_child`, `count`, a process's
  thread `process_main` (its run loop split into iterations) and
  `exit_process`, with the
  process table `TABLE` (a `BTreeMap`) and the exit wait queue `EXITED`,
  proved in `ptos-spec/PtOs/Syscall*.lean`, `ProcDrop.lean`,
  `WaitRust.lean`, `SpawnRust.lean` to reach user memory only through the
  calling process's memory map and to be accepted steps keeping `Mmu.Rel`;
- pt-os's Rust boot path on the `virt` board, `boot_primary`
  (`src/kernel.rs`) up to its call of the application's `kernel_main`:
  `percpu::init_this_cpu`, the PSCI conduit, the PL011's `init`, the
  GICv2's `init_distributor` and `init_cpu`, and the frame allocator's
  `init` (a call into `ptos-frame`), from seven files (unit `ptos-init`,
  `ptos-spec/PtOs/Generated/Init.lean`), proved to return and to
  establish `Mmu.Rel` from reset in `ptos-spec/PtOs/Init{Rust,Main}.lean`;
- pt-os's fatal-exception handler, `fatal_exception`
  (`src/arch/vectors.rs`) with what it calls on the `virt` board:
  `exception_class` and the table `KINDS`, `arch::cpu_id`,
  `kernel::fatal_stop` and `platform::panic_blink`, from seven files (unit
  `ptos-fatal`, `ptos-spec/PtOs/Generated/Fatal.lean`); its `writeln!`s
  into the console's `PanicWriter` are `Rust.writeFmt` with `core::fmt`
  and `PanicWriter::write_str` as parameters, and `arch::halt` is opaque.
  Proved to print its report and stop, writing nothing the isolation
  theorem sees, and composed with the fatal vector stubs' byte-level
  proofs, in `ptos-spec/PtOs/FatalRust.lean`.

```
basalt-rust ptos-frame --root PT_OS_CHECKOUT --out ptos-spec/PtOs/Generated/Frame.lean
basalt-rust ptos-mmu --root PT_OS_CHECKOUT --out ptos-spec/PtOs/Generated/Mmu.lean
basalt-rust ptos-mmu --root PT_OS_CHECKOUT --check
```

**The translation is trusted.** Nothing proves that the Basalt
definitions mean what rustc compiles the Rust to. A theorem about
`PtOs.Frame.alloc_frame` is a theorem about pt-os's `alloc_frame` only
under the assumption that this translator, and the semantics of the
primitives in `Rust/Core.lean`, are faithful. That assumption is part of
the trusted base listed below, next to the kernel. Ending it would mean
relating the translation to the compiled code (in the style of
`PtOs.Switch`, which is proved on the bytes of the ELF); that is future
work.

## How the output is pinned

- The generated file records the SHA-256 of every source file it read:
  the unit's file, the files of the units it depends on (directly or
  not), and the board files whose constants it imports.
- `rust/tests/ptos-src/` holds copies of those files at the pt-os
  revision named in the header (pt-os is MIT-licensed; its licence is
  copied alongside).
- `rust/tests/ptos_frame.rs`, `rust/tests/ptos_mmu.rs`,
  `rust/tests/ptos_kernel.rs`, `rust/tests/ptos_schedule.rs`,
  `rust/tests/ptos_irq.rs`, `rust/tests/ptos_mm.rs`, `rust/tests/ptos_init.rs`
  and `rust/tests/ptos_fatal.rs` check
  three things:
  - the copies have the recorded hashes;
  - translating the copies again gives the checked-in file byte for byte;
  - with `PTOS_SRC=<pt-os checkout>` set, the checkout's files have the
    recorded hashes too, so the proofs are about that checkout's code.
- `rust/tests/translate.rs` tests the translator on small programs,
  including programs outside the subset, which it must refuse.

When pt-os changes one of these files, refresh the copies, regenerate
the files, and re-run the proofs.

A unit lists, besides its file (`src/units.rs`):
- `deps`: units it calls into (`mmu.rs` calls `crate::mem::frame`);
- `ignored_imports`: imports it does not use;
- `skip`: functions left out, each with the reason. For `mmu.rs`:
  `is_mapped` (an `AT S1E1R` address-translation probe read back from
  `PAR_EL1`, which the model does not have, and calls to
  `irq_save`/`irq_restore`), and `el1_executable`, whose `let mut shift
  = 30;` is an `i32`: no later use fixes its type, so rustc's default
  applies, and the subset has no signed integers. The translator refuses
  unsuffixed literals without a type rather than infer one;
- `loop_hints`: the measure of each `loop` and `while` (`func` for all
  of a function's loops, `func#n` for its `n`-th `loop` or `while` in
  source order, from 1);
- `sys_regs`: the system registers `asm!` may read with `mrs` (for
  `mmu.rs`, `ctr_el0`; for `percpu.rs`, `tpidr_el1`, which holds the
  core's `PerCpu` address from boot on), each a field of `Ctx`;
- `rust_module`: the module the file is (`crate::sched`), against which
  `use` declarations and the paths of calls are resolved
  (`arch::mmu::set_ttbr0` in `sched/mod.rs` is a call into the unit of
  `crate::arch::mmu`);
- `only`: if not empty, the items of the file that are translated; the
  rest is not looked at, and the `use` declarations only matter where
  translated code uses what they import (which must then resolve to
  something the translation knows);
- `objects`: structs used through shared references, with the fields
  translated code may use (below);
- `opaque`: functions of the file that are not translated but that
  translated functions call: they become parameters (below);
- `files`: further files of the unit, each with its module
  (`src/sched/runqueue.rs` is `crate::sched::runqueue`): the unit is
  then one Lean file translated from all of them, so functions of
  mutually dependent modules (`sched` and `sched::runqueue`) can call
  each other; `only` names their items as `file:item`
  (`src/sched/runqueue.rs:RunQueue::push`);
- `features`: the cargo features on (`#[cfg(feature = ..)]` items and
  statements whose condition is false are left out; any other `cfg` is
  refused);
- `prims`: functions of other modules that are named primitives of
  `Rust/Std.lean` (`platform::send_resched_ipi` is `Rust.sendReschedIpi`);
- `extern_opaque`: functions of other modules that are not translated,
  with their signature: they become parameters, as `opaque` functions
  (`arch::context::switch_context`, the assembly context switch);
- `heap`: the unit uses the kernel heap (`Rust.Heap`, below);
- `arcs`: the objects counted by `Arc` (below);
- `mmio`: the functions (`file:fn`) whose volatile 32-bit accesses are
  device accesses (below; for pt-os, the GIC driver's `rd` and `wr`);
- `dev_regs`: system registers read as devices (below; the physical
  counter `CNTPCT_EL0`).

## The subset and its meaning

The translator parses the source with `syn` and translates each function
on its own, in continuation-passing style. Anything outside the subset is
an error, never a silent approximation: labelled loops, `while let` (but for a device loop, below),
`for` over anything but a `usize` range or a local `Vec`, a `loop` or `while` without a
measure, closures other than the argument of a closure parameter,
generics other than the result type of a closure parameter, traits
(but `impl Drop` and `impl From`),
references other than `self`, those to objects, byte slices and `&T` of a
`Copy` struct, heap allocation, a
`static mut` used other than through `addr_of!`, locals of types with
`Drop` or drop glue, `let` of an unsuffixed literal without a type (unless
a later use fixes it), `let` without an
initializer (except a `u64` an `asm!` output sets), unknown methods or
macros, `?` that would need `From` without an `impl From` of the unit,
ABIs other than `extern "C"` (which
changes the calling convention only), and attributes other than `doc`,
`derive`, `allow` and (on functions) `inline`.

**Outcomes.** Every function returns a `Rust.Out α`:
- `.ok v`: it returned `v`.
- `.panic`: it panicked. pt-os builds with `panic = "abort"`, so a panic
  ends the run.
- `.ub`: its behaviour is undefined (only raw-pointer operations can
  produce this).

`Rust.bind` sequences outcomes. The first panic or undefined behaviour
ends the computation.

**Integers.**
- `usize` and `u64` are `UInt64` (pt-os runs only on 64-bit ARM); `u8` is
  `UInt8`.
- Arithmetic that can overflow (`+`, `-`, `*`, `<<`, `>>` by a non-literal
  amount) goes through `Rust.add`/`sub`/`mul`/`shl`/`shr c.ov`. These
  overflow according to the build:
  - `c.ov = .panic`: overflow checks on (debug builds); overflow panics.
  - `c.ov = .wrap`: overflow checks off (pt-os's release profile); the
    result wraps.

  Every theorem in `ptos-spec/PtOs/Frame*.lean` is proved for both modes.
- `/` and `%` by zero panic in both modes (`Rust.div`, `Rust.rem`).
- Bitwise operators and comparisons cannot fail, so they translate to the
  pure `UInt64` operations.
- `is_multiple_of`, `max`, `min`, `div_ceil` and `next_multiple_of` have
  definitions in `Rust/Core.lean`.

**Constants.**
- `const` items, array lengths and `static` initializers are evaluated
  in a pure "const mode" with wrapping arithmetic. rustc rejects a
  constant that overflows, so wrapping never changes a program rustc
  accepts.
- Imported constants are fields of the context `c : Ctx`. Their values
  for each board (`Ctx.virt`, `Ctx.rpi`) are read from the board files.

**Data.**
- Structs with named fields become structures.
- Enums of unit variants become inductives.
- `Option` and `Result` become `Option` and `Rust.Result`.
- A fixed-size array `[T; N]` becomes `Rust.Arr T`, a function from `Nat`,
  with its length `N` attached to every access:
  - indexing is `Rust.index N a i`, which panics if `i ≥ N`;
  - assignment through an index is `Rust.update N a i v`.

  Elements beyond `N` exist in the model but are never read through a
  checked index.

**State.**
- `&self` is an argument.
- `&mut self` is state passing: the method also returns the new `self`.
- Assignments to places (`self.used[w] |= m`) become functional updates.
- A `static` behind a lock (`IrqSpinLock<T>`) is a field of the state
  `St`, together with raw memory `mem : Rust.Mem` (bytes indexed by
  address).
- A function that touches a `static` or raw memory takes the state and
  returns the new one. `lock()` reads the field. The guard's contents are
  written back when the guard goes out of scope, or at an early `return`.

- A `static mut` (pt-os's boot tables `BOOT_L1/L2/L3`) is reached only
  through `addr_of!`/`addr_of_mut!`, which give its address, a field of
  `Ctx`; its contents are raw memory. Naming it directly is refused.
  `addr_of!(S.0[i])`, for `S` of a `#[repr(C)]` tuple struct whose one
  field is an array of `n` elements of a known size, is
  `Rust.elemAddr n size c.S i`: the address of element `i`, a panic if
  `i ≥ n` (the place's bounds check), `.ub` if the address wraps
  (`IRQ_STACKS.0[pcpu.id]` in `irq_stack_top`).

**Objects** (`Unit::objects`: pt-os's `PerCpu` and `Tcb`) are structs the
code reaches only through shared references: `&T`, `&'static T`,
`&Arc<T>`, or `&*(p as *const T)` (in `unsafe`; `Rust.objRef p`, `.ub` if
`p` is null or misaligned). A reference is the object's address (for
`&Arc<T>`, the `Arc`'s pointer: the identity of the `T`), and each
modelled field `f` of `T` is a field `St.T_f : Rust.Field τ` of the
state, the field's value in every object, by address. Fields the unit
does not list cannot be used. A modelled field is:
- a plain `usize`/`u64`/`u8`/`bool` (or an `Option` of one), read only
  (`x.f` is `st.T_f x`);
- an `AtomicBool`/`AtomicU8`/`AtomicU64`/`AtomicUsize`
  (`core::sync::atomic`), used only through `load(o)` (`st.T_f x`),
  `store(v, o)` (`T_f := Rust.Field.set st.T_f x v`) and `swap(v, o)`
  (both, the old value first); the `Ordering` `o` must be one but has no
  meaning here (trusted base item 11);
- an `UnsafeCell<Option<Arc<U>>>` (`core::cell`, `alloc::sync`), used
  as `(*x.f.get()).as_ref()` (in `unsafe`): a reference to the `U`, if
  any; in a unit that counts `Arc<U>` (`arcs`) also `.take()`,
  `.clone()` and assignment `*x.f.get() = v` (which drops the old
  value). In other units `Arc`s are never cloned, taken or dropped;
- in a unit of several files: an `AtomicU32`, an `UnsafeCell<usize>` (as
  `*x.f.get()`, read and assigned, or `x.f.get()`, the field's address,
  passed on to an opaque function), an `UnsafeCell<Option<S>>` of a
  struct, an `IrqSpinLock<S>` of a struct (`x.f.lock_irqs_off()` gives a
  guard through which `S`'s fields are read and assigned in place: the
  field is `St.T_f : Rust.Field S`), or a plain struct.

No operator applies to references or closures (`==` on references
compares the values, not the addresses). The object fields are not part
of `St.mem`: nothing relates them to bytes (trusted base item 11).

**Closures.** A parameter `f: impl FnOnce(A, ..) -> B` (or `Fn`, `FnMut`)
is a function `A → .. → St → Rust.Out (B × St)`; a function with one is
stateful. Its type parameters (`<R>`, without bounds) may only be the
result of a closure parameter and of the function; it is a Lean
definition with `{R : Type}`, called as `@f τ c ..`. Its argument must
be a closure expression, translated as `fun x st => ..` with the state
as a parameter: it may read the variables it captures, but not assign
them, `return`, use `?`, loop, lock or define a closure.

**Opaque functions** (`Unit::opaque`: `schedule_impl`) are functions of
the file that are not translated. A translated function calling one
takes it as a parameter of its Lean type (`Bool → St → Rust.Out (Unit ×
St)` for `fn schedule_impl(preempting: bool)`), and so do its callers, in
its unit and in the units depending on it (which pass on the
dependency's `St`). A theorem about the caller holds for any function in
that place, under what it states about it.

**`Arc`** (`Unit::arcs`: `Tcb` for the scheduler). An `Arc<T>` of a
counted object is the address of its `T`, and the strong counts are a
field of the state, `St.T_strong : Rust.Field Nat` (`Rust/Std.lean`).
The translator tracks ownership as rustc does: a local or parameter of a
type holding an `Arc` (`Arc<T>`, `Option<Arc<T>>`, tuples of them) is
moved by a use by value (a call argument, a return, a struct field,
`Some(t)`) and only borrowed by `&t`, a method receiver or a field
access; what is still owned is dropped at the end of its scope and at a
`return`, as is a discarded statement value and the old
value of an assigned place. `x.clone()` is `Rust.Arc.clone` (count + 1;
`.panic` past `isize::MAX`, rustc's abort), a drop is `Rust.Arc.drop`
(count - 1; at zero the object is freed: its address is appended to
`St.heap.frees`), `Arc::into_raw(t) as usize` gives the address and
keeps the count, `Arc::from_raw(p as *const T)` takes it back, and
`Arc::ptr_eq` compares addresses. Each of them, on an object whose count
is 0 (a freed object: a use after free or a double free), is `.ub`.
Refused, because the translation could not follow the ownership: moving a
variable declared outside a loop inside the loop, a loop assigning a
variable that holds an `Arc`, `break`/`continue` while a variable of the
loop body holds one, moving out of a closure, and patterns that would
drop one (`_`, `Some(_)`, `let _ = t`).

**The heap and lists** (`Unit::heap`). `Vec<T>` and `VecDeque<T>` are
`List T` (front first): `len`, `push`/`push_back` (which may allocate:
`Rust.Heap.grow`, a `.panic` if the allocation fails, rustc's
`handle_alloc_error`; whether the `n`-th allocation of the run fails is
the input `St.heap.fails`), `VecDeque::remove(i)` (`Rust.dequeRemove`),
indexing of arrays of them, and `iter().position(f)` (`Rust.positionM`).
`alloc::alloc::dealloc(p, layout)` logs `p` in `St.heap.frees`, and
`Layout::from_size_align(..).unwrap()` checks rustc's conditions. The
contents of heap blocks are the translation's values, not `St.mem`
(trusted base item 13).

**Named primitives** (`Unit::prims`) are calls the model gives a
meaning in `Rust/Std.lean`; for pt-os, `send_resched_ipi(cpu)` (an MMIO
write to the interrupt controller, outside the modelled memory) is
`Rust.sendReschedIpi`, which changes nothing (item 15), and
`arch::halt()` (`-> !`: `msr daifset, #0xf`, then `wfe` for ever) is
`Rust.halt`, `.panic`: the run ends there, as after an abort.

**Another crate, and a dependency's types** (in a unit of several files;
for pt-os's `os` crate, whose files are under `os/src/` of the checkout
and whose `crate::` is that crate). A dependency's module path may be of
another crate (`preemptive_threads::arch::mmu`, the `ptos-mmu` unit). Its
structs and enums are types the unit may use (`PtOs.Mmu.AddressSpace`),
its constants and associated constants values (`(PtOs.Mmu.PAGE_SIZE c.mmu)`,
`PagePerms::RW`), its enums' variants values and patterns, and its methods
and associated functions calls on the dependency's context and its part of
the state (`self.space.map(va, perms)` is `PtOs.Mmu.AddressSpace.map c.mmu
self.space va perms (st's part)`, `&mut self` state passing on the place
`self.space`, the state written back). A struct holding a value of a type
with `Drop` (here the dependency's `AddressSpace`) has drop glue: as for a
type with `Drop`, a local of it is refused (dropping it would run code the
translation does not).

**The memory map's constructs** (in a unit of several files):
- `impl From<A> for B { fn from(x: A) -> Self {..} }` (a pure function,
  `B.from`), used by `x.into()` where a `B` is expected and by `?` from a
  `Result<_, A>` in a function returning `Result<_, B>`;
- a tuple struct's constructor in a constant (`Errno(14)`), associated
  constants listed in `only` as `Type::NAME`;
- `i64` and `i32` as their two's-complement bits (`UInt64`, `UInt32`):
  literals, casts between `i64` and `u64` (the same bits) and from `i32` to
  `i64` (`Rust.sext32`), the signed comparisons (`Rust.slt64`,
  `Rust.sle64`), `==`, `!=` and `unsigned_abs` (`Rust.unsignedAbs64`); no
  other arithmetic;
- byte slices `&[u8]`/`&mut [u8]` (`Rust.Slice`: address and length; their
  bytes are bytes of `St.mem`), `len()`, `as_ptr()`, `as_mut_ptr()`,
  `*mut u8` pointers with `add` (`Rust.ptrAdd 1`), and
  `core::ptr::copy_nonoverlapping(src, dst, n)` of bytes
  (`Rust.copyNonoverlapping`: `.ub` on a null pointer, a range that wraps
  or overlapping ranges);
- `x.checked_add(y)`, `x.checked_sub(y)` (`Rust.checkedAdd`, `checkedSub`),
  `x.saturating_add(y)`, `x.saturating_sub(y)` (`Rust.satAdd`, `satSub`);
- on a `Vec` of `Copy` structs, `v.iter().find(p)` and `v.iter().any(p)`
  with pure closures (`List.find?`, `List.any`; a shared reference `&T` to
  a `Copy` struct of the unit is its value), and `if let Some(h) =
  v.iter_mut().find(p) { h.f = e; .. }` without `else`, whose body only
  assigns the element's fields pure values (`Rust.updateFirst`); `Vec::new()`
  where the element type is known;
- `o.map(|(x, _)| e)` with a pure closure that takes a tuple apart
  (`Option.map`);
- `x == E::V` and `x != E::V` on an enum of unit variants (a `match`: the
  generated inductives derive no equality), and `A | B` arms on an enum
  (one arm per alternative);
- `let x = 0;` (an unsuffixed literal) when a later binary operation or
  compound assignment of `x` with a `usize` operand fixes `x`'s type, as
  rustc's inference does (up to a later `let` hiding `x`).

**The ELF loader's constructs** (in a unit of several files; for
`os/src/elf.rs`, a file of the `ptos-mm` unit):
- `x: &mut T` as the first parameter of a function without `self`, for a
  struct `T` of the unit: state passing, as `&mut self` (the Lean
  definition takes `x : T` and returns its final value with the result).
  A `&mut` parameter anywhere else, and a call of such a function from
  translated code, are refused;
- `u16` (`UInt16`): literals, comparisons, bitwise operators and
  `x as usize` (`Rust.u16ToU64`); no arithmetic;
- on a byte slice `s`: `s[i]` (`Rust.sliceIndex`, the byte of `St.mem` at
  `s.ptr + i`, a panic out of bounds), `s[lo..hi] == *b"…"` and `!=`
  (`Rust.sliceEqBytes`: a panic unless `lo <= hi <= s.len()`, then the
  bytes compared), and `s.get(lo..hi)` (`Rust.sliceGet`, the subslice if
  in bounds); any other subslice is refused;
- `a || b` and `a && b` whose right operand may leave the function (`?`,
  `return`): `if a { true } else { b }` (`if a { b } else { false }`),
  so the early exit of `b` is the function's (before, such an operand
  was not refused but translated as if it could not leave; no translated
  file had one);
- a struct literal of a dependency's struct (`PagePerms { write, exec }`).

**Stack byte arrays** (in a unit of several files; `read_u64` and
`read_cstr` of `os/src/mm.rs`):
- `let x = [0u8; N];` is a stack buffer (`Rust.stackBuf`, trusted base
  item 22): `x` is a mutable byte slice of `N` zero bytes of `St.mem`, and
  the state has `stack : Rust.Stack`; any other array repeat expression
  stays refused;
- `&x`, `&mut x` of a byte slice, and subslices `x[lo..hi]`, `x[..hi]`,
  `x[lo..]` (`Rust.subslice`, a panic out of bounds), also borrowed;
- `s.iter().position(|&b| p)` for a pure `p` (`Rust.slicePosition`);
- `v.extend_from_slice(s)` for a `Vec<u8>` `v` (it may allocate,
  `Rust.Heap.grow`; it counts as an assignment of `v` for the loops that
  carry it), and `let v = Vec::new();` whose element type such a later
  call fixes;
- `u64::from_le_bytes(b)` of an 8-byte stack array (`Rust.readLe64`);
- a `loop` without `break` in a function returning a value: what would
  follow it cannot run (`.ub`).

**Devices** (`Unit::mmio`, `Unit::dev_regs`). In the functions `mmio`
lists, `read_volatile(a as *const u32)` is `Rust.mmioRead32 st.dev a` and
`write_volatile(a as *mut u32, v)` is `Rust.mmioWrite32 st.dev a v`
(`.ub` on a null or misaligned address); anywhere else a volatile 32-bit
access is refused. `St.dev : Rust.Dev` holds what device reads return,
an input of the run (the `k`-th read of the register at `a` returns
`mmio a k`; the `k`-th read of a register in `dev_regs` returns
`regs k`), counts the reads, and logs the MMIO accesses (addresses and
values). They change nothing else: device registers are not memory of
the model (item 17). Every run of the real code is a run of the
translation for the values it read, so a theorem for all inputs covers
whatever the devices do. A read of a register in `dev_regs`
(`isb; mrs {}, cntpct_el0`) is `Rust.Dev.readReg`: each read is the next
value, where `sys_regs` gives one value for the run.

**The system call layer's constructs** (in a unit with a `Mutex` type,
`Unit::mutex_type`: pt-os's `os` crate; `src/translate/os.rs`):
- `String` and `&str` are their UTF-8 bytes (`List UInt8`): string
  literals, `==`/`!=`, `s.len()`, `s.as_bytes()`, `s.clone()`,
  `s.ends_with(c)`, `s.contains(c)` and `s.rsplit(c).next()` for an ASCII
  character `c` (`Rust.strEndsWith`, `strContains`, `strAfterLast`: never
  `None`), `core::str::from_utf8(&v)` (`Rust.fromUtf8`, UTF-8 by Unicode's
  table 3-7);
- an object's field may be a `Mutex<T>` (`T` a struct of the unit, an
  `Option` of one, or a `String`): `x.f.lock()` as a temporary is the
  field's value; `x.f.lock().as_ref().ok_or(e)?.m(..)` calls a `&self`
  method on it, `x.f.lock().m(..)` an opaque `&mut self` method (the field
  written back), `x.f.lock().clone()`, `*x.f.lock() = v`, and
  `x.f.lock().as_mut().ok_or(e).and_then(|v| v.m(..))` a translated `&mut
  self` method (`sbrk`), the field written back with `Some` of its result;
  `let g = x.f.lock();` is a guard as for the unit's lock type;
- **opaque drops** (`Unit::opaque_drops`): an `Arc<T>` (an address) or a
  struct `T` of such a type is owned, moved and dropped as the translator
  tracks `Arc`s, its drop (also of an `Option`, a `Result`'s `Ok` value, a
  `Vec`, a closure's parameter, a temporary method receiver) a call of the
  parameter `drop_T`; a struct's clone is `clone_T`; a local holding one
  may be assigned (the old value dropped if still owned) and carried by a
  loop; an enum whose variants hold other `Arc`s (addresses) is only
  borrowed (`&FileKind`);
- **opaque methods** (`Unit::opaque` entries `T::m`, also associated
  functions): parameters `T_m` taking the receiver (an object's or an
  `Arc`'s address, a struct's value; `&mut self` returns the new value);
- **records** (`Unit::records`): structs of other files read through the
  listed fields only, whose values come from opaque functions
  (`BootInfo`, `KernelStats`): a structure of those fields;
- `Option`/`Result` combinators: `filter`, `map_err`, `map`, `map_or` with
  pure closures; `map`, `and_then`, `is_some_and`, `is_ok_and` with
  closures that use the state, called at once (`Rust.mapResM`,
  `andThenM`, `isSomeAndM`, `isOkAndM`), whose parameter is a name or `_`;
  `as_ref`, `is_err`, `is_some`, `is_none`, `ok_or`, `unwrap_or`; a
  `&self` method's receiver is borrowed;
- `vec![0u8; n]` is a byte buffer on the heap (`Rust.heapBuf`, `St.bufs`),
  a mutable byte slice; a byte list where a `&[u8]` is expected is placed
  in the next buffer (`Rust.placeBytes`), and so is each element of
  `v.iter().map(|a| a.as_slice()).collect()` (`Rust.placeAll`, a
  `&[&[u8]]` being a list of slices); `x.to_le_bytes()` of an integer is a
  byte list (`Rust.leBytes64`, `leBytes32`), `d.copy_from_slice(b)` of a
  byte list into a mutable slice `Rust.copyFromList` (a panic if the
  lengths differ), `l[lo..hi]` of a byte list `Rust.listSlice`,
  `u32::from_le_bytes(s.try_into().unwrap())` of a slice `Rust.readLe32`;
- array literals and `[x; n]` (a literal `n`) are lists of values; `for x
  in` a list, an array's elements (`a.iter()`), `l.into_iter().chain(m)`,
  `v.iter()` and `v.iter().take(n)` of a list (elements borrowed), and `for
  i in lo..=hi` (`Rust.forRangeIncl`); a list changed in a loop's body
  (`push`, `extend_from_slice`, ...) is carried by the loop;
- `match` guards on an `Option`/`Result`, when a guarded arm `C(x) if g` is
  followed by an arm `C(y)` of the same constructor (one arm `C v => if g
  then .. else ..`; `g` pure), and on integers (`i64` too: signed
  literals and `a..`, with `Rust.slt64`); `matches!(e, p)` with a pattern
  that binds nothing; tuple patterns `(a, b)`;
- casts between the integer types (`u64`/`i64` to `u32`/`i32`: the low 32
  bits, `i32` to `u64`: sign extension, `bool` and enums with explicit
  discriminants to integers), `-x` of an `i64` (`Rust.negI64`: overflows
  for `i64::MIN`), `usize::try_from`, `u32::try_from` of a `u64`;
- the core crate's `Duration` is its nanoseconds (`Nat`: `from_nanos`,
  `as_nanos`, a `u128` cast to `u64`/`i64` by truncation) and `Instant` its
  counter value; a method of one may be an opaque function of the unit
  (`Instant::checked_add`);
- inline modules of constants (`mod nr { pub const EXIT: u64 = 0; }`,
  Lean `nr.EXIT`), a `use` inside a function, paths into other files of
  the unit (`vfs::Kind::Dir`, `crate::process::Pid`), lifetimes of enums
  (`Image<'a>`), `..Default::default()` for a struct that derives
  `Default` (the missing fields' defaults: `None`, `false`, `0`, an enum's
  `#[default]` variant), generic `&self` methods of objects (`with_mm<R>`);
- `Unit::type_hints` give the type of a `let` rustc infers from a later
  use the translator does not follow (`let mut pgid = None;`), which the
  translation of that use then checks; an opaque function's parameter is
  named by its signature, and two may not share a name.

Not modelled (a run that returns had none fail): whether the allocations
of strings, `Vec::with_capacity` and the byte lists fail (a failed
allocation aborts the kernel).

**Process creation and reaping** (in the `os` crate;
`src/translate/procs.rs`; what `process::spawn`, `Mm::setup_stack` and
`wait_child` use):
- lists: `l.iter().map(f).sum()` of `usize`s (`Rust.sumMapM`: `f` on each
  element in turn, added up from 0 with `+`, which overflows as the build
  says; `f` may use the state), `Vec::with_capacity(n)` whose element type a
  later `push` fixes, `for x in &v` (as `v.iter()`), `v.resize(n, x)`
  (`Rust.resize`; it may allocate, `Rust.Heap.grow`), `&[a, ..]` where a
  `&[u8]` is expected (the bytes placed, `Rust.placeBytes`);
- a field of an owned struct (`opts.cwd`) is read; one that owns a value
  (an `Arc`, a struct with an opaque drop) only borrowed (a method's
  receiver, `&`): moving it out is refused;
- **maps**: `BTreeMap<K, V>` is a list of key-value pairs, keys ascending
  (`List (K × V)`); in a `static` lock (`static TABLE:
  IrqSpinLock<BTreeMap<..>>`, initially `BTreeMap::new()`, the empty list)
  its guard keeps the contents in the state, `St.TABLE`, which is read and
  written in place, so functions called while it is held (opaque accessors,
  `alloc_pid(&t)`, given the map as a value) see them. On it: `len()`,
  `get(&k).cloned()` (`Rust.mapGet`, a new reference: `Rust.Arc.cloneOpt`),
  `insert(k, v)` and `remove(&k)` (`Rust.mapInsert` with the key order,
  `Rust.mapRemove`: the value moved in, the old one given back, owned),
  `values().filter(f).count()` and `values().any(f)` (`Rust.filterCountM`,
  `Rust.anyM` over `Rust.mapValues`, `f` using the state, in order), `for
  (k, v) in t.iter()` (the pairs, an `Arc` value as its object's address);
  `*g = v` through such a guard (or an object field's) only of a value that
  owns nothing;
- `Option`s: `o.clone()` (of a value that owns nothing: the same value; of a
  struct with an opaque drop: `clone_T` of it, if any), `o.unwrap_or_else(||
  e)` (`e` translated in place, in the `None` branch: the closure is called
  at most once, right away; it may not `return`, use `?` or define a
  closure), `o.map_or(d, f)` of an object reference, `f` reading its fields
  (`Rust.mapOrM`); `match (a, b, ..)` of components owning nothing (`&x`
  of an `Option<Arc<T>>` borrowed) with arms of `_`, names, `Some(p)`,
  `None`, integer literals and `|`, compiled column by column into nested
  `match`es and `if`s in Rust's arm order (each arm's body translated on each
  path reaching it; a guard is refused); `None if g => a` followed by `None
  => b`, one arm;
- **drop glue**: a struct of the unit holding a value with `Drop` (`Mm`, its
  `AddressSpace`) has a generated drop, `S.drop` (its fields' drops in
  declaration order: a dependency's `Drop` translated, an opaque drop,
  `Option`s of them); a local of it is owned, moved and dropped through it
  (`Ty::Glue`); an object whose `Arc`s are counted (`Unit::arcs`: `Process`)
  and whose modelled fields have drops has `T.dropArc`: the count goes
  down, `.ub` at 0; at the last reference the fields with drops are dropped
  in declaration order (an `Option` field left `None`), then the object is
  freed (`heap.frees`); drops of an `Arc<T>` (also in an `Option`, a
  `Result`'s `Ok` value, a `Vec`) call it, and an assigned local's old value
  is dropped through it; a value holding `Arc`s nested in `Option`s,
  `Result`s and `Vec`s (`Result<Option<Arc<File>>, Errno>`) is dropped
  through the nested drops (`Rust.dropResM (Rust.dropOptM drop_File)`), also
  by `let _ = e` of a temporary (a `_` on any other value holding an `Arc`,
  or of a type not known, is refused); `x.clone()` of an `Arc<T>` with an opaque
  drop is the same address (a new reference, dropped through `drop_T`);
- `Arc::new(T { .. })` of a counted object (every field given):
  the fields' values in order, an allocation (`Rust.Heap.grow`) at the
  run's next object address (`Rust.Objs`, `St.objs`; `Rust.Arc.new`: count
  1, `.ub` if the address is null or a live object's), the modelled fields
  set there (a lock's or an atomic's `new(e)` gives `e`); a field the unit
  does not model must have an initializer without effect that owns
  nothing (a literal, `None`, a path, a field of one, `W::new` of one);
- **closure methods**: an opaque `&self` method `fn m<R>(&self, f: impl
  FnOnce(A) -> R) -> Result<R, E>` (`Inode::with_data`) is the parameter
  `T_m : Self → St → Rust.Out (Rust.Result A E × St)`, what the closure is
  called with or the error; a call runs the closure's body in place on
  `Ok` (wrapped in `Ok`), and `x.m(|a| ..)?`, `x.m(|a| ..)??` test the
  results without a second copy of what follows; the body may not
  `return`, use `?` or define a closure, but may assign the caller's
  locals (it runs at once);
- `f(&mut x, ..)` for a translated function whose first parameter is `&mut
  T` (`elf::load(&mut mm, d)`) and a local `x`: state passing, as for a
  `&mut self` method; a join point after branches that rebind a local
  holding drop glue takes it as a parameter;
- `format!("..{}..", x, ..)` of integers: the text with each `{}` the next
  argument in decimal (`Rust.decimal`); any other placeholder is refused;
- a record (`Unit::records`: `TrapFrame`) built by a `const fn` of no
  parameters whose body is a struct expression (`TrapFrame::zeroed()`): the
  listed fields' constant values; its fields assigned as a local's;
- **threads**: the core crate's `Builder`, `JoinHandle` and `Thread` are
  opaque values (`Nat`), their methods opaque functions
  (`Unit::extern_opaque`), `clone()` of one the same value; `b.spawn(move
  || f(x, ..))` for a function `f` of the file and locals `x, ..` is the
  parameter `Builder_spawn_f : Builder → τ.. → St → Rust.Out ((Rust.Result
  JoinHandle Unit) × St)`: the locals are moved into the closure; on `Ok`
  the new thread owns them, on `Err` they are dropped, right after the call;
- **wait queues**: a `static Q: WaitQueue = WaitQueue::new()` of the core
  crate; `let mut f = || body;` (no parameters) is kept by name and
  translated where `Q.wait_until(&mut f)` or
  `Q.wait_until_interruptible(&mut f)` calls it: the body as a function of
  the variables it assigns (`S → St → Rust.Out (Bool × S × St)`; it may lock,
  loop and call, not `return` or use `?`), called until it returns `true`
  (`Rust.waitUntil Q_block`, `Rust.waitUntilI Q_interrupted Q_block`: before
  each block the interruptible wait checks `Q_interrupted` and gives
  `Err(())`), blocking at most `St.waits` times (an input: a run blocking
  more often claims nothing, `.ub`); the variables take the values of the
  last call; `Q.wake_all()` is the parameter `Q_wake_all : St → Rust.Out
  (Unit × St)`.

**Process threads** (in the `os` crate; `process_main` and `exit_process`):
- **a thread's run loop**: a `loop` (also `let x = loop { .. break v .. }`,
  `v` an integer, a `bool` or `()`) in a function whose `LoopHint` is
  `THREAD_MEASURE` (`"@thread"`), outside any loop, closure or lock and
  reached once: the function is emitted as `f.pre` (what precedes the loop,
  giving the loop's initial state), `f.loop_1` (one iteration, from a loop
  state: `Rust.Ctl`), `f.post` (what follows the loop, from its final state)
  and `f`, their composition with at most `St.iters` iterations
  (`Rust.loopFuel`: an input; a run iterating more claims nothing, `.ub`).
  The three take `f`'s parameters (`f.loop_1` and `f.post` the loop state
  instead of `st`); the loop and what follows it may use no other local of
  what precedes the loop unless the loop carries it. `break v`'s value is
  carried in the loop state (a local no source name can reach, initially a
  value no run observes); the loop also carries the records it passes by
  `&mut`;
- an opaque function of another module whose one parameter is `&mut R` for
  a record `R` (`run_user(&mut frame)`): `g : R → St → Rust.Out ((T × R) ×
  St)`, called with the local's value, which it replaces;
- `&x` of a local record `x` of a type that is also an object of the unit,
  where a reference to the object is expected (`dispatch(&p, &frame)`): the
  record is on the stack at the run's next stack address
  (`Rust.stackObj`, `.ub` if null or misaligned), its modelled object
  fields set from the record's;
- `x.f.lock().take()` of an object's `Option` field holding a struct with
  drop glue: the value (owned) and the field `None`; a lock field may hold
  an `Option` of an integer or of a struct of the unit;
- `for c in m.values()` and `m.values().filter(f).map(g).collect()` for a
  map held by a locked `static` (`Rust.mapValues`, `Rust.filterMapM`; the
  new `Vec` allocates one block unless it is empty, `Rust.Heap.collect`);
  `v.extend(o)` of an `Option` (`Rust.optToList`, a push if `Some`); a loop
  may carry a `Vec` of `Arc`s it moves values into;
- enum variants with named fields of integers, `bool`s and enums of the
  unit (`Exception { esr, far }`), matched by name (`E::V { a, .. }`); a
  match on one value with an integer literal inside a variant's pattern
  (`UserTrap::Syscall(0)`) is compiled column by column, as a tuple match;
  a method of an enum taking `self` (`FaultKind::signal`);
- `format!` with `{:#x}` (`Rust.hexAlt`) and `{}` of an enum of the unit
  (its `Display`, the parameter of the unit's `extern_opaque` entry
  `<module>::E::fmt`); `-x` of an `i32` (`Rust.negI32`); `u32` (or a value
  typed only once translated) `as i64`; `fence(o)` does nothing (the model
  is sequential); `AtomicI32` fields; a `mut` parameter of a record type.

**Loops that run while a device answers.** `while let PAT = e { body }`
is accepted only in a function whose `LoopHint` is `DEVICE_MEASURE`
(`"@device"`): `loop { match e { PAT => body, _ => break } }` under
`Rust.loopDec` with the measure `Rust.Dev.left` (the MMIO reads left
before the run's bound `Dev.bound`, an input), so every iteration must
make an MMIO read. A run whose loop ends within the bound is translated
exactly; for one that never ends (a device that keeps answering), the
translation claims nothing (`ub`).

**The interrupt path's other constructs** (in a unit of several files):
- an enum may have variants with integer or `bool` fields (`Other(u32)`),
  constructed as `E::V(x)` and matched as `E::V(p)`;
- an integer `match` may use a constant of another file of the unit
  (`gic::TIMER_INTID =>`); `u64::MAX`/`usize::MAX`;
- `u32` `+` and `-` are checked as `usize`'s (`Rust.add32`, `Rust.sub32`);
- `x.f.compare_exchange(old, new, o1, o2)` on an atomic field (`Ok(old)`
  and the field set, or `Err(v)`), and `r.is_ok()`;
- `asm!` blocks of `msr cntp_cval_el0, {}`, `msr cntp_ctl_el0, {}` and
  `isb` (the EL1 physical timer) may have `options(nomem)`;
- a `static` lock may hold a `Vec` (`IrqSpinLock::new(Vec::new())`), its
  guard may be dropped early with `drop(guard)` (written back then, not
  again at the end of the scope), and on a guarded `Vec`:
  `v.partition_point(p)` (`Rust.partitionPoint`: the prefix satisfying
  `p`, if `v` is partitioned by it, `ub` otherwise, where Rust's binary
  search is unspecified), `let w: Vec<_> = v.drain(..n).collect()`
  (`Rust.drainTo`, a panic past the end; `collect` allocates one block
  if `n > 0`) and `v.first().map_or(d, f)`; `p` and `f` must be pure
  closures (no effect, no failure), whose parameter may be a tuple
  pattern of names and `_` (`*d` is the value of a component);
- `for PAT in v` for a local `Vec` `v` (moved), `PAT` a name or a tuple
  of names and `_` (`Rust.forList`); an element's `Arc` is moved or
  dropped at the end of the iteration, a `_` on one is refused, and a
  `Vec` holding `Arc`s must be moved (dropping one is refused);
- on a `static` array of objects, `S[i]` as a place,
  `for c in S.iter()` (each element's address in turn, `Rust.forList`
  over `Rust.Arr.toList`) and `S.iter().any(f)`, `S.iter().filter(f).find(g)`,
  `S.iter().filter(f).min_by_key(k)` (first least key; integer, `bool`
  and pair keys), with the closures run in Rust's lazy order
  (`Rust.anyM`, `filterFindM`, `filterMinByKeyM`), and on the `Option`
  of an object `o.map(f)` and `o.unwrap_or(d)`; a closure variable may
  take `&&T` for an object `T`;
- a short-circuit operand may call a function that uses the state
  (`if l then r else false` on the value and the state).

**The boot path's constructs** (in a unit of several files):
- a `static` of a struct of the unit whose fields are plain integers and
  `bool`s (no interior mutability: `static UART: Pl011 =
  Pl011::new(0x0900_0000)`) is a constant, `def UART (c : Ctx) : Pl011`;
  in its initializer a `const fn` of the struct whose body is one struct
  expression of its parameters is inlined;
- in a device function, `read_volatile(p)`/`write_volatile(p, v)` may take
  a value `p` of type `*mut u32` (`self.reg(FR)`, a method returning
  `(self.base + off) as *mut u32`), as `a as *const u32`; the read is a
  `u32`;
- `core::hint::spin_loop()` (a `yield` hint) does nothing;
- `u32` `*` and `<<` (`Rust.mul32`, `Rust.shl32`: checked as for `usize`;
  a literal amount below 32 cannot overflow), `u32::MAX`, `u32` to
  `usize` casts (`UInt32.toUInt64`), a `u32` context typing literal
  operands and arguments of `u32`/`u8` parameters;
- `for i in (lo..hi).step_by(k)` over `u32` with a nonzero literal `k`
  (`Rust.forRangeStep32`: `⌈(hi - lo) / k⌉` iterations, structural);
- `&o as *const T` for an object `o` of type `T` (its address), and the
  `asm!` instruction `msr tpidr_el1, {}` (`Rust.Arm.Insn.msrTpidr`, which
  sets `TPIDR_EL1` in the model, `msrTpidr_exec`); a unit whose selected
  functions log an instruction has `St.asm` even if it writes
  `core::arch::asm!` in full;
- a function `-> !` ending in a call that does not return: its result
  type is `()` and its outcome is that call's; an `extern "Rust" { fn
  kernel_main() -> !; }` block inside a function declares a function of
  the unit's `extern_opaque` (by the module's path, with the same
  signature), which the rest of the block calls through its parameter;
- a call into another unit whose function has extern inputs
  (`frame::init` reads `kernel_region()`, `kernel_text()`,
  `ram_end()`): the caller takes them as its own parameters and passes
  them on, each called once in the run.

**Formatted output** (`Unit::fmt_writers`: unit structs of other files
of the unit with an `impl core::fmt::Write` defining `write_str`, which the
translator checks; for pt-os's `fatal_exception`, the console's
`PanicWriter`; `src/translate/fmt.rs`):
- `let mut w = path::W;` for a writer `W` is a local of no data (`()`);
  `use core::fmt::Write;` inside a function (and no other `use`) is the
  trait `write!` calls;
- `write!(w, "..", a, ..)` and `writeln!(w, "..", a, ..)` into such a local
  evaluate the arguments in order, then are `Rust.writeFmt core_fmt
  W_write_str { template, args } st`, a `fmt::Result` (`Rust.Result Unit
  Unit`): `template` is the format string's bytes as written (with
  `writeln!`'s newline), `args` the values (`Rust.FmtArg.int` of an
  integer, `Rust.FmtArg.str` of a `&str`). `core_fmt : Rust.Fmt → List
  (List UInt8)` (the formatter: the strings `core::fmt` hands to
  `write_str`, in order) and `W_write_str : List UInt8 → St → Rust.Out
  (Rust.Result Unit Unit × St)` are parameters of the function and of its
  callers; `writeFmt` calls `write_str` on each string in turn and stops at
  the first error, as `core::fmt::write` does. Every placeholder must be
  `{}` or `{:spec}` whose spec has only fill, alignment, sign, `#`, `0`, a
  literal width and precision and a type among `x`, `X`, `b`, `o` (no
  position, name, `$`, `*` or `?`), one per argument, and no argument may
  be named: anything else would read something other than the next
  argument, and is refused;
- `&str` values: string literals (their UTF-8 bytes, `List UInt8`), `const`
  arrays of them (`const KINDS: [&str; 16]`, `Rust.Arr`), indexing, results
  of functions and arguments of `write!`; no other operation;
- `let (a, b): (u64, u64);` set by one `asm!` of several `mrs {}, <reg>`
  lines, one `out(reg)` each, in order (`ESR_EL1` and `FAR_EL1`), each
  register in `sys_regs`;
- an object of the unit named by its module's path (`*const
  crate::sched::percpu::PerCpu`), `r as *const _ as usize` (or `*const T`)
  for a reference `r` to an object `T` (its address), an object field that
  is an array of integers (`TrapFrame::x`, read only), the full path
  `core::sync::atomic::Ordering::Relaxed`;
- `for i in (lo..hi).step_by(k)` over `usize` when the body indexes with
  `i` (`a[i]`, also inside a macro's arguments), which fixes its type, as
  rustc's inference does (`Rust.forRangeStep`; over `u32` otherwise, as
  before);
- `#[cfg_attr(cond, allow(..))]` (in every unit): a lint attribute whichever
  way the condition goes.

**Join points.** In a unit of several files, when every branch of an
`if`/`match` reaches the code after it with the same variables, that code
is translated once, as a definition `f.j_n` of the variables it uses (and
the context, the opaque functions, the value and the state) that each
branch calls, instead of once per branch.

**Raw pointers** are allowed only inside `unsafe` blocks (or `unsafe fn`;
calling an `unsafe fn` outside `unsafe` is refused), with elements
`usize`/`u64` (`Rust.Ptr`, an address):
- `(a as *const usize).read()`/`read_volatile()` is `Rust.readUsize mem a`;
- `(a as *mut usize).write(v)`/`write_volatile(v)` is
  `Rust.writeUsize mem a v`, little endian;
- `p.add(n)` is `Rust.ptrAdd 8 p n` (`.ub` if it wraps);
- `core::ptr::write_bytes(a as *mut u8, b, n)` is `Rust.writeBytes`.

They are undefined (`.ub`) on a null or misaligned address, or on a range
that wraps around the address space. Page-table stores are therefore
`writeUsize` into the same byte memory the frame allocator writes;
`PtOs.MmuBits.writeUsize_slot` and `readUsize_desc` relate it to the ARM64
model's memory and descriptors.

**Control flow.**
- `if`/`else`, `match` on enums, `Option` and `Result`, blocks, `let`, and
  early `return`.
- `assert!(c, ...)` is `if c then ... else .panic`. `panic!` and
  `unreachable!` are `.panic`. `debug_assert!(c)` follows the build:
  checked when `c.ov = .panic` (debug), skipped when `c.ov = .wrap`
  (release), the same profile switch as overflow checks.
- `&&` and `||` short-circuit.
- `?` on `Option` and `Result` (same error type), and `let ... else` with
  a diverging `else`.
- **Loops.** The state a loop changes is the tuple of the locals it
  assigns (and `St`, if it touches it). Each iteration returns
  `Rust.Ctl`: `.next` (continue), `.brk` (break) or `.ret` (an early
  `return` from the function).
  - `for i in lo..hi` (a `usize` range) is `Rust.forRange`: structural
    recursion on `hi - lo` steps, so it terminates by construction.
  - `loop { ... }` needs a measure in the unit's `loop_hints`, a `usize`
    expression over the loop's locals. It is `Rust.loopDec`, which checks
    before every iteration that the measure strictly decreased (and stops
    with `.ub` otherwise); `loopN` is structural recursion on fuel
    `measure + 1`. If the measure really decreases the fuel never runs
    out, so `loopDec` is the loop. The translation claims nothing about a
    run whose measure does not decrease: a theorem that a call returns
    `.ok` is, among other things, a proof of termination.
  - `while c { ... }` is the same with a measure from `loop_hints`: each
    iteration is `if c then body else brk`, with `c` a `bool`.
  - Locking inside a loop, `while let` (but for a device loop), labels and `break` with a value
    are refused.

**`asm!`** is allowed only inside `unsafe`, with string templates whose
every line is one of the instructions of `Rust/Arm.lean` (`dsb ishst`,
`dsb ish`, `isb`, `tlbi vae1is, {}`, `tlbi aside1is, {}`,
`tlbi vmalle1is`, `msr ttbr0_el1, {}`, `dc cvau, {}`, `ic ialluis`,
`msr daifset, #imm`, `msr daifclr, #imm`, `msr daif, {}`,
`msr cntp_cval_el0, {}`, `msr cntp_ctl_el0, {}`, `msr tpidr_el1, {}`), only
`in(reg)` operands and at most `options(nostack, preserves_flags)`. A
block appends its instructions, in order, to `St.asm`; the translated
code is otherwise unaffected, except that a unit whose `asm!` names
`daif` has a field `St.daif`, the value `mrs Xt, daif` would read, which
the `DAIF` writes update. `mrs {}, daif` may start a block, followed only
by `msr daifset/daifclr, #imm`, with one `out(reg)` `u64` local: the local
is `st.daif` before the writes (`irq_save`). The one other form is a read of a fixed
system register: a block whose only line is `mrs {}, reg`, with `reg`
in the unit's `sys_regs`, one `out(reg)` operand that is a `u64` local
(possibly declared `let x: u64;` without an initializer, which nothing
else may then assign), and options among `nomem, nostack,
preserves_flags`; it is `x := c.REG` and logs nothing. `Rust.Arm.Insn.exec`
gives each instruction its meaning in the ARM64 model:
- `dsb`/`isb` and the cache maintenance `dc cvau`/`ic ialluis` do
  nothing (the model is sequential and has no caches);
- `tlbi vae1is, x`/`aside1is, x`/`vmalle1is` are the model's `tlbi` with
  `VAE1`/`ASIDE1`/`VMALLE1` and operand `x`; `tlbiVae1is_exec` etc. prove
  that this is `Arm64.exec` of the decoded `TLBI` at EL1, and
  `decode_tlbi_*` that the encodings decode to it;
- `msr ttbr0_el1, x` sets `TTBR0_EL1`;
- `msr daifset, #imm`, `msr daifclr, #imm` and `msr daif, x` set
  `PSTATE.{D,A,I,F}` as the model's `exec` does (`daifSet_exec`,
  `daifClr_exec`, `msrDaif_exec`, `decode_daifset2`, `decode_msr_daif`).

What is assumed (trusted base item 9 below): the assembler emits exactly
the instruction the template names, with the operand in the register;
the `IS` (broadcast) TLBIs complete on every core before the `dsb ish`
that follows returns, so that the model's single local TLB stands for all
of them; the barriers are enough to order the table stores before
later walks (the model has no caches and no out-of-order walks); the
cache maintenance makes written code visible to instruction fetch; and a
register in `sys_regs` has one value for the whole run (`CTR_EL0` is
read-only identification).

**Calls into another unit** (`frame::alloc_frame()` from `mmu.rs`,
`arch::mmu::set_ttbr0(v)` from `sched/mod.rs`) call the other unit's
translation, passing its part of the context (`c.frame`) and of the
state (`POOL` and `mem`; its `asm` and `daif`, its objects' fields and
those of the units it depends on in turn), and write the state back. A
unit's `St` has the fields of all the units it depends on, directly or
not.

**Calls to other modules** (`crate::arch::boot::kernel_region`, ...)
become parameters of the functions that make them. A theorem that holds
for every value of the parameter therefore holds whatever the callee
returns. Each generated definition cites its source lines.

## Trusted base

A theorem about a translated function says something about the Rust
function only if all of the following hold.

1. **The translator is faithful** on the code it accepts: Rust's
   evaluation order, the meaning of each construct listed above, and the
   CPS plumbing. It is about 15,000 lines of Rust (`src/translate.rs`,
   `src/translate/os.rs`, `src/translate/procs.rs`).
2. **`Rust/Core.lean` matches rustc and the hardware:**
   - `usize` is 64 bits and memory is little-endian;
   - checked arithmetic panics exactly when rustc's overflow checks fire,
     and unchecked arithmetic wraps;
   - division by zero panics;
   - indexing panics out of bounds.
3. **Constants:** const-mode wrapping agrees with rustc, since rustc
   rejects overflowing constants.
4. **Raw pointers are valid when non-null and aligned.** The model checks
   only null, alignment and wrap-around. That the address is mapped, and
   that the identity map makes a physical frame address a valid kernel
   pointer, is assumed (`frame.rs`'s and `mmu.rs`'s `SAFETY` comments).
   Memory is one flat byte array: the volatile accesses of `mmu.rs` are
   plain accesses, which is what they are on a single core with no
   caches in the model.
5. **Each call of a function that locks a `static` is atomic:**
   - the lock (`IrqSpinLock`: interrupts masked and a spin lock) gives the
     holder exclusive access;
   - no other code touches the `static` (it is private to its module);
   - calls are therefore steps of the state machine on `St`.
6. **Imported functions are inputs.** Whatever `kernel_region`,
   `kernel_text` and `ram_end` return, the definitions take it as given.
   The theorems state what they need of those values: the kernel image
   ends at a non-zero address below 2^48.
7. **`init` runs once**, before any other call (pt-os calls it from
   `kernel.rs:71` at boot). `PtOs.Frame.Runs` starts from it.
8. **Memory between calls is arbitrary.** The rest of the kernel may write
   any memory between calls. `Runs` allows any change to `St.mem`, and
   the theorems hold anyway: the allocator's bitmap, not the in-memory
   free list, decides what is free. (`PtOs.MmuRefine` is stronger: it
   requires the rest of the kernel not to write page tables, the model's
   `KStep.other`.)
9. **`asm!` instructions** mean what `Rust/Arm.lean` says (see `asm!`
   above): the assembler's encoding, broadcast TLBI as local TLBI on a
   single core, barriers as no-ops.
10. **`AddressSpace` is used under its owner's lock** (`Mm`'s `Mutex`,
    `os/src/process.rs`) and the ASID allocator under its spin lock, so
    each call of the translated `mmu.rs` is a step on `St` (as item 5).
11. **Objects.** The modelled fields of `PerCpu` and `Tcb` are accessed
    as if by one core at a time: a core's `PerCpu` (and the `current`
    thread in it) only by that core with IRQs masked, as pt-os's
    `SAFETY` comments say, and an atomic field's operations as
    indivisible steps (`load`/`store`/`swap` with any `Ordering` are the
    sequentially consistent operations of one core; on several cores the
    translation is a claim about each core's accesses only, not about
    their interleaving). A reference is valid (it points to a live object
    of its type: `TPIDR_EL1` holds the core's `PerCpu`, `current` a live
    `Tcb`). The fields live outside `St.mem`, in memory that is not a
    page-table frame (they are in the kernel image and heap), which is
    what `ASSUMPTIONS.md` item 11 states for the isolation proof.
12. **Opaque functions are parameters**, as imported functions (item 6):
    `schedule_impl` is whatever the caller's theorem assumes it is, and
    `switch_context` whatever `SwitchOk` (`PtOs/SchedRust.lean`) says.
13. **The heap.** `Rust/Std.lean` matches `alloc`: every block the
    allocator returns (the `Tcb`s, thread stacks, `VecDeque` buffers) is
    in the kernel heap, disjoint from page-table and user frames and not
    otherwise aliased, and its contents are what the translation keeps
    as values (lists, object fields), not bytes of `St.mem`. A dropped
    `Arc<T>`'s last reference frees the `T`'s block only: what the `T`
    owns (for a `Tcb`, its `name` and `start` closure) is freed with it
    and not logged.
14. **Locks of object fields** (`IrqSpinLock` fields: `PerCpu::rq`)
    give the holder exclusive access, as item 5; their masking of IRQs is
    not modelled (they restore `DAIF` on release, and a `DAIF` write is
    accepted anyway).
15. **Primitives.** `send_resched_ipi` writes only interrupt-controller
    registers, which no translated code reads and which are not memory of
    the model.
16. **Timer.** `CNTPCT_EL0` is read as a context value, as `CTR_EL0`
    and `TPIDR_EL1` (fixed for the run): theorems hold for every value.
    In units that list it in `dev_regs` (the interrupt dispatch) each
    read is a device read instead (item 17). The writes of
    `CNTP_CVAL_EL0` and `CNTP_CTL_EL0` are `Rust.Arm` instructions with
    the model's meaning (`msrCntpCval_exec`, `msrCntpCtl_exec`).
17. **Devices.** A volatile 32-bit access in a function `Unit::mmio`
    lists is an access to a device register at that address, not to
    memory: it reads a value the run supplies and changes no byte of the
    model's memory (`St.mem`, and through it the ARM64 model's). That the
    addresses are device registers is checked where it matters
    (`PtOs.IrqRust`: every address the GIC path accesses is
    `0x0801_000c` or `0x0801_0010`, the GIC's CPU interface in `virt`'s
    first GiB of MMIO, which `dev_not_protected` shows lies in no
    protected frame and no process's frame); that the device does not
    write RAM behind the kernel's back (no DMA from the GIC) is assumed.
    `arch::halt()` stops the core (`Rust.halt`). On the boot path the
    PL011's registers (`0x0900_0000 + off`) and the GIC distributor's
    (`0x0800_0000 + off`) are device registers too.
18. **Byte slices are memory.** A `&[u8]`/`&mut [u8]` is its address and
    length, and its bytes are bytes of `St.mem` at that address (the
    kernel's identity map makes a kernel buffer's address its physical
    address, item 4). Which frames a buffer occupies is not modelled:
    `ptos-spec/PtOs/MmRust.lean` takes it as a hypothesis (`KernelBuf`: a
    kernel buffer is in no page table and no user frame). `pa as *mut u8`
    for a physical address `pa` is a valid pointer (item 4).
19. **Signed integers** are their two's-complement bits; the operations
    listed above have their Rust meaning on them (`Rust/Std.lean`).
20. **Dependencies' methods** are their translations: a call of
    `AddressSpace::map` from the `os` crate is `PtOs.Mmu.AddressSpace.map`
    on the `ptos-mmu` unit's part of the state (as calls into another unit,
    above), under that unit's lock assumption (item 10). `impl From` is
    the conversion `?` and `into` call (rustc's `From::from` for `?`).
21. **The boot path's untranslated calls** are parameters with the
    contract `PtOs.InitRust.Calls` (they return; they log no TTBR0 write,
    write no memory of the translation but, for the heap's `init`, the
    heap region, access devices only below RAM, and leave the frame
    allocator): `print_cpu_breadcrumb` and `print_boot_info` (`println!`
    to the console), `mem::heap::init` (`linked_list_allocator`'s
    `Heap::init` on `__heap_start..__heap_end`) and
    `sched::init_idle_thread` (the idle thread's `Arc<Tcb>` on the heap and
    `PERCPU[0]`'s `current`/`idle`). `kernel_main` is whatever the
    application provides. `msr tpidr_el1` is assumed to be assembled as
    written, as every `asm!` instruction (item 9). A `static`'s value
    when the Rust code starts is its initializer (the loader places
    `.data`; the assembly boot path zeroes `.bss`).
22. **Stack byte arrays are memory.** A local `[0u8; N]` is `N` bytes of
    `St.mem` at an address the run supplies (`Rust.Stack`: the `k`-th such
    array of the run is at `addr k`), zeroed when it is made; the theorems
    hold for every such address under their hypothesis on it (for pt-os,
    `StackOk`: in no page table and no user frame, which
    `ptos-spec/PtOs/ElfRust.lean`'s `reach_kernelBuf` gives for addresses
    in the kernel image). That rustc places the array there, and does not
    reuse the bytes for anything else while it is live, is assumed. A
    `Vec<u8>`'s bytes are values (a list), as every `Vec`'s (item 13);
    `extend_from_slice` copies the slice's bytes of `St.mem` into it.
23. **The ELF reads.** `elf::load`'s `u16_at`, `u32_at` and `u64_at` are
    parameters (their `rd::<N>` has a const generic parameter, outside
    the subset): the theorems hold for whatever they return, given that
    they change no page-table state (`PtOs.MmRust.Pure`).
24. **The system call layer's opaque functions** (the VFS, pipes, the fd
    tables, the process table's accessors, the console, the scheduler's
    blocking calls, the statistics, the drops of `Arc<File>`, `Arc<Inode>`,
    `FdTable`, `SpawnOptions`) are parameters; the theorems assume what
    `ptos-spec/PtOs/SyscallRust.lean` and `ProcDrop.lean` state (`KOnly`:
    no page table, user frame, frame the model has free, allocator, ASID,
    `asm!` log, buffer address, memory map, strong count of a process,
    process's pid or process table change, as the calling thread sees it;
    `FindOk`, `ListOk`, `StatusOk`, `AllocOk` for the functions returning
    references, the exit status and a new pid).
    `process::spawn` and `wait_child` are no longer parameters but
    translated, and the drop of an `Arc<Process>` is the generated
    `Process.dropArc` (item 26). Byte lists borrowed as slices and heap byte buffers are
    at addresses the run gives (`St.bufs`, as stack arrays: item 22),
    assumed kernel memory (`BufsOk`); placing a list's bytes there when it
    is borrowed stands for the `Vec`'s buffer, whose bytes rustc keeps
    there. A record's other fields are not read. `String`s are valid
    UTF-8 by construction, which the translation does not use.
25. **Wait queues.** `WaitQueue::wait_until(_interruptible)` is its
    closure called until it holds, blocking in between; what happens while
    the thread is blocked is the opaque `Q_block` (and the interrupt check
    `Q_interrupted`), whatever the rest of the system does as the thread sees
    it. The closure is called with the wait queue's lock held and interrupts
    masked, as the translation's atomic steps assume (item 5). The bound
    `St.waits` is an input: the theorems hold for every bound.
26. **Objects allocated and freed.** `Arc::new` returns the run's next
    object address (`St.objs`, an input), and the translation assumes the
    allocator's answer is no live object's (`.ub` otherwise, so the theorems
    are about runs where it holds). At the last reference to a counted
    object its modelled fields with drops are dropped (an `Option` field
    then `None`), as `drop_slow`'s `drop_in_place` does; its fields the unit
    does not model (`Process::name`, `status`, ...) are freed without effect
    on the state, and so are values moved into such fields.
27. **Closure methods.** `Inode::with_data(f)` is modelled as the argument
    it would call `f` with (or its error), `Inode_with_data`, then `f`'s body:
    that it calls `f` at most once, right away, with the file's bytes (the
    inode's data lock held meanwhile, not modelled), is read off
    `os/src/vfs.rs:266-272`.
28. **Threads.** `Builder::spawn(f)` makes a thread that will run `f`; on
    `Ok` the new thread owns what `f` captured, on `Err` it was dropped
    (`create_thread` failing drops the closure). The core crate's
    `Builder`, `JoinHandle` and `Thread` are opaque values: their clones and
    drops change only the scheduler's state (the `Tcb`'s count, the join
    packet), which is not part of this unit's state.
29. **`format!` of integers** writes them in decimal, without padding
    (`Rust.decimal`), or in hexadecimal with `0x` (`{:#x}`, `Rust.hexAlt`);
    an enum's `{}` is its `Display`, a parameter; the string's allocation
    does not fail (as for item 24's strings).
30. **Process threads.** A thread's run loop (`process_main`) is a sequence
    of iterations of `f.loop_1`, each a step of its own, bounded by the input
    `St.iters`. `run_user(&mut frame)` runs the user code from the frame's
    registers until it traps or is interrupted and gives back the registers
    it left, whatever it did meanwhile being what its contract says (the
    user code's steps and interrupts: `PtOs/TrapChain.lean`, `El0Step.lean`);
    `classify` decodes the syndrome; `set_address_space(v)` is the core
    crate's (`El1Rust.lean` translates it in the `ptos-sched` unit), as the
    calling thread sees it; `thread::current()` an opaque value.
    `process_main`'s `frame` is on its stack (`Rust.stackObj`: the stack
    slot the run gives is where rustc put it, and nothing else uses it while
    `dispatch` borrows it); `dispatch` reads only its `x` through the
    object's field. `fence` orders memory between cores, which the
    single-core model does not need.
31. **Formatted output.** `write!(w, ..)` is `w.write_fmt(format_args!(..))`,
    and `core::fmt` hands the formatted text to the writer's `write_str` as
    a sequence of strings, which depends only on the template and the
    arguments' values (integers and strings: formatting them cannot fail or
    panic), and stops at the first `write_str` error: `Rust.writeFmt` with
    the formatter `core_fmt` a parameter, so the theorems hold for every
    formatter, `core::fmt` included. The writer's `write_str` is a
    parameter too, under what the theorem states (for pt-os's `PanicWriter`,
    `PtOs.FatalRust.ConsoleOk`: `UART.puts`, MMIO to the PL011, which
    writes no memory of the model, item 17). In `fatal_exception`, the
    registers read with `mrs` are fixed for the run: `ESR_EL1` and
    `FAR_EL1` are set by the exception and change only at another one
    (the handler runs with interrupts masked, and a fault inside it
    re-enters the vector rather than continuing the run), `MPIDR_EL1` is
    read-only and `TPIDR_EL1` is set once at boot (item 16). The trap frame
    is an object (`TrapFrame`: `x`, `elr`, `spsr`, read only), as in the
    `os` crate; the fatal stubs' proof says what its bytes hold
    (`PtOs.El1.fatal_path`). `fatal_stop` is translated without the
    `semihosting` feature (which pt-os's test kernels use to exit QEMU).

The kernel, `export::replay` and `checker2` check the proofs about the
translation as they check every other proof. No axioms beyond the
standard ones are used.

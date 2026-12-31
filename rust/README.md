# `basalt-rust`: safe Rust into Basalt

`basalt-rust` translates a small subset of Rust into Basalt definitions, so
that properties of Rust code can be proved in Basalt. It is used for pt-os's
Rust code; the proofs are in `ptos-spec/PtOs/` and what they assume is in
`ptos-spec/ASSUMPTIONS.md`.

**The translation is trusted.** Nothing proves that the Basalt definitions
mean what rustc compiles the Rust to: a theorem about `PtOs.Frame.alloc_frame`
is a theorem about pt-os's `alloc_frame` only if this translator and the
semantics in `Rust/Core.lean`, `Rust/Std.lean` and `Rust/Arm.lean` are
faithful. That is the trusted base at the end of this file. Ending it would
mean relating the translation to the compiled code, as `PtOs.Switch` does for
the context switch on the ELF's bytes.

## Units

Each unit is declared in `src/units.rs` and translated into one Lean file.

| Unit | Source (pt-os) | Output (`ptos-spec/PtOs/`) | Proved in |
|---|---|---|---|
| `ptos-frame` | `src/mem/frame.rs`, board constants of `virt.rs`, `rpi.rs` | `Generated/Frame.lean` | `Frame*.lean` |
| `ptos-mmu` | `src/arch/mmu.rs` (calls `ptos-frame`) | `Generated/Mmu.lean` | `Mmu*.lean` |
| `ptos-arch`, `ptos-percpu`, `ptos-sched`, `ptos-user`, `ptos-kernel` | `irq_save`/`irq_restore`, `this_cpu`, `irq_stack_top`, `with_current`, `take_user_interrupt`, `irq_exit`, `load_ttbr0`, `set_address_space`, `el0_irq_leave` | `Generated/{Arch,Percpu,Sched,User,Kernel}.lean` | `El1Rust.lean` |
| `ptos-schedule` | `schedule_impl` and its callees (six files) | `Generated/Schedule.lean` | `SchedRust.lean`, `SchedTotal.lean` |
| `ptos-irq` | `irq_dispatch` on `virt`'s timer and GIC paths (ten files) | `Generated/Irq.lean` | `IrqRust.lean` |
| `ptos-mm` | `os/src/mm.rs`, `errno.rs`, `elf.rs`, `syscall.rs`, `process.rs` (`spawn`, `setup_stack`, `wait_child`, `process_main`, `exit_process`), with types from `vfs.rs`, `lib.rs` and the core crate | `Generated/Mm.lean` | `MmRust.lean`, `ElfRust.lean`, `ArgsRust.lean`, `Syscall*.lean`, `ProcDrop.lean`, `WaitRust.lean`, `SpawnRust.lean`, `Lifecycle.lean` |
| `ptos-init` | `boot_primary` up to `kernel_main` on `virt` (seven files) | `Generated/Init.lean` | `InitRust.lean`, `InitMain.lean` |
| `ptos-fatal` | `fatal_exception` and its callees on `virt` (seven files) | `Generated/Fatal.lean` | `FatalRust.lean` |

```
basalt-rust UNIT --root PT_OS_CHECKOUT [--out FILE | --check]
```

Without `--out` the output goes to stdout; `--check` compares it with the
unit's checked-in file (`--root rust/tests/ptos-src` uses the copies).

## How the output is pinned

- Each generated file names the pt-os revision (95dd5b8) and records the
  SHA-256 of every source file it read: the unit's files, those of the units
  it depends on, and the board files whose constants it imports.
- `rust/tests/ptos-src/` holds copies of those files (pt-os is MIT-licensed;
  its licence is copied alongside).
- `rust/tests/ptos_{frame,mmu,kernel,schedule,irq,mm,init,fatal}.rs` check
  that the copies have the recorded hashes, that translating them again gives
  the checked-in file byte for byte, and, with `PTOS_SRC=<pt-os checkout>`,
  that the checkout's files have the recorded hashes too.
- `rust/tests/translate.rs` tests the translator on small programs, including
  programs outside the subset, which it must refuse.

When pt-os changes one of these files: refresh the copies, regenerate the
files, and re-run the proofs.

A unit's fields are documented on `Unit` in `src/translate.rs`. Besides its
files and output, it lists the units it calls into (`deps`), functions left
out with the reason (`skip`: `mmu.rs`'s `is_mapped`, an `AT S1E1R` probe the
model lacks, and `el1_executable`, whose `let mut shift = 30;` is an `i32`),
the measure of each loop (`loop_hints`, with `"@device"` and `"@thread"` for
device loops and run loops), the readable system registers (`sys_regs`), the
items translated (`only`), and what is modelled abstractly: `objects`,
`opaque`/`extern_opaque` functions, named primitives (`prims`), `heap`,
counted `arcs`, devices (`mmio`, `dev_regs`) and the `os` crate's
`opaque_drops`, `records` and `fmt_writers`. Cargo `features` select
`#[cfg(feature)]` items; any other `cfg` is refused.

## The subset and its meaning

The translator parses the source with `syn` and translates each function on
its own, in continuation-passing style. Anything outside the subset is an
error, never a silent approximation. Each generated definition cites its
source lines.

**Outcomes.** Every function returns a `Rust.Out α`: `.ok v`; `.panic`
(pt-os builds with `panic = "abort"`, so a panic ends the run); `.ub`,
undefined behaviour. `Rust.bind` stops at the first panic or `.ub`.

**Integers.** `usize`/`u64` are `UInt64`, `u32`, `u16`, `u8` their widths.
Arithmetic that can overflow goes through `Rust.add`/`sub`/`mul`/`shl`/`shr
c.ov`: `c.ov = .panic` is a debug build (overflow panics), `c.ov = .wrap`
pt-os's release build (it wraps); the `Frame*` theorems hold for both. `/`
and `%` by zero panic. Bitwise operators and comparisons are pure.
`is_multiple_of`, `max`, `min`, `div_ceil`, `next_multiple_of`,
`checked_*`, `saturating_*` are defined in `Rust/Core.lean`. In a unit of
several files, `i64`/`i32` are their two's-complement bits, with casts,
`==` and negation only, and for `i64` signed comparisons and `unsigned_abs`.

**Constants.** `const` items, array lengths and `static` initializers are
evaluated with wrapping arithmetic (rustc rejects overflowing constants).
Imported constants are fields of `c : Ctx`, with each board's values read
from its file (`Ctx.virt`, `Ctx.rpi`).

**Data.** Named structs become structures, enums of unit variants (or of
integer, `bool` or named integer fields) inductives, `Option`/`Result`
`Option`/`Rust.Result`. `[T; N]` is `Rust.Arr T` with `N` attached:
`Rust.index N a i` panics if `i ≥ N`.

**State.** `&self` is an argument; `&mut self` (and a first parameter `x:
&mut T` of a free function) is state passing. A `static` behind the unit's
lock type is a field of `St`, next to raw memory `mem : Rust.Mem`; `lock()`
reads the field and the guard writes it back at the end of its scope, an
early `return` or `drop(guard)`. A `static mut` is reached only through
`addr_of!`/`addr_of_mut!` (its address, a field of `Ctx`; its contents raw
memory); `addr_of!(S.0[i])` is `Rust.elemAddr` (panic out of bounds, `.ub`
on wrap).

**Objects** (`objects`: `PerCpu`, `Tcb`, `Process`, ...) are reached only
through shared references (`&T`, `&Arc<T>`, `&*(p as *const T)`, the last
`.ub` if null or misaligned). A reference is the object's address; each
modelled field `f` is a state field `St.T_f`, the value in every object by
address, outside `St.mem` (trusted base item 11). A field may be a plain
integer or `bool`; an atomic (`load`, `store`, `swap`, `compare_exchange`;
the `Ordering` has no meaning); an `UnsafeCell` of an `Option<Arc<U>>`, a
`usize` or a struct; an `IrqSpinLock` or `Mutex` of a struct; or a plain
struct.

**Closures.** A parameter `f: impl FnOnce(A, ..) -> B` is a function `A → ..
→ St → Rust.Out (B × St)`; its argument must be a closure expression, which
may read but not assign what it captures and may not `return`, use `?`,
loop, lock or define a closure (exceptions below). Generic parameters may
only be the result type of a closure parameter.

**Opaque functions** (`opaque`, `extern_opaque`) become parameters of their
callers, in the unit and in units depending on it; a theorem about a caller
holds for any function in that place, under what it states about it.

**`Arc`** (`arcs`). An `Arc<T>` is the `T`'s address, with the strong counts
in `St.T_strong`. Ownership is tracked as rustc does: moved by a use by
value, borrowed by `&`, a receiver or a field access, dropped at the end of
its scope, at `return`, when discarded or overwritten. `clone` is count + 1
(`.panic` past `isize::MAX`), a drop count - 1, freeing at 0 (logged in
`St.heap.frees`); `into_raw`/`from_raw` keep the count; any of them on a
freed object is `.ub`. Patterns that would drop one implicitly (`_`,
`Some(_)`) and moves the translation could not follow (in or out of loops
and closures) are refused.

**The heap and lists** (`heap`). `Vec<T>`/`VecDeque<T>` are `List T`. An
operation that may allocate (`push`, `push_back`, `extend_from_slice`,
`resize`, `collect`) is `Rust.Heap.grow`, a `.panic` if the run's input
`St.heap.fails` says the allocation fails. `dealloc` logs the block; block
contents are values, not `St.mem` (trusted base item 13).

**Raw pointers**, only in `unsafe`: `read`/`read_volatile` and
`write`/`write_volatile` of `usize`/`u64` are `Rust.readUsize`/`writeUsize`
(little endian), `p.add(n)` is `Rust.ptrAdd`, `write_bytes` is
`Rust.writeBytes`, `copy_nonoverlapping` of bytes `Rust.copyNonoverlapping`.
Each is `.ub` on a null or misaligned address, a range that wraps, or
(copies) overlapping ranges. `PtOs.MmuBits.writeUsize_slot` relates
`writeUsize` to the ARM64 model's memory.

**Control flow.** `if`, `match` (with guards and nested patterns where
listed below), blocks, `let`, `let ... else`, early `return`, `?` (through
an `impl From` of the unit where needed), short-circuit `&&`/`||`.
`assert!` and `panic!`/`unreachable!` panic; `debug_assert!` is checked
only when `c.ov = .panic`. Each loop iteration returns `Rust.Ctl` (`.next`,
`.brk`, `.ret`) and carries the locals it assigns:

- `for i in lo..hi` over `usize` is `Rust.forRange` (structural); `for x in`
  a local `Vec` or a `static` object array's `iter()` is `Rust.forList`;
  `step_by(k)` with a literal `k` is `Rust.forRangeStep`/`forRangeStep32`.
- `loop` and `while` need a measure in `loop_hints`: `Rust.loopDec` checks
  before each iteration that it decreased, and is `.ub` otherwise, so a
  theorem that a call returns `.ok` is also a proof of termination.
- `while let` only under `"@device"` (below); labels, `break` with a value
  (except in a thread's run loop), a `static`'s lock guard bound inside a
  loop and an `asm!` output inside a loop are refused.

**Calls into another unit** (`frame::alloc_frame()` from `mmu.rs`) call its
translation with its part of `Ctx` and `St` and write the state back; a
unit's `St` has the fields of all the units it depends on. **Calls to other
modules** become parameters, so a theorem holding for every value holds
whatever the callee returns. **Join points:** in a unit of several files,
code reached by every branch with the same variables is one definition
`f.j_n`.

### `asm!`

Only inside `unsafe`, with templates whose every line is an instruction of
`Rust/Arm.lean`: `dsb ishst`, `dsb ish`, `isb`, `tlbi vae1is, {}`, `tlbi
aside1is, {}`, `tlbi vmalle1is`, `msr ttbr0_el1, {}`, `dc cvau, {}`, `ic
ialluis`, `msr daifset/daifclr, #imm`, `msr daif, {}`, `msr cntp_cval_el0,
{}`, `msr cntp_ctl_el0, {}`, `msr tpidr_el1, {}`; `in(reg)` operands; options
among `nostack`, `preserves_flags` (and `nomem` for the timer). A block
appends its instructions to `St.asm`. Two read forms: `mrs {}, daif`
followed only by `daifset`/`daifclr` (`irq_save`: the local is `St.daif`
before the writes), and a lone `mrs {}, reg` of a `sys_regs` register (the
constant `c.REG`; `ESR_EL1` and `FAR_EL1` may share one block).
`Rust.Arm.Insn.exec` gives each instruction its meaning in the ARM64 model:
barriers and cache maintenance do nothing; the TLBIs are the model's `tlbi`
(`tlbiVae1is_exec`, `decode_tlbi_*`); `msr ttbr0_el1` and `msr tpidr_el1` set
the register; the `DAIF` writes set `PSTATE.{D,A,I,F}` (`daifSet_exec`,
`daifClr_exec`, `msrDaif_exec`); the timer writes have the model's meaning
(`msrCntpCval_exec`). What is assumed is trusted base item 9.

### Devices and named primitives

In the functions `mmio` lists, volatile 32-bit accesses are
`Rust.mmioRead32`/`mmioWrite32` on `St.dev` (`.ub` if null or misaligned);
elsewhere they are refused. A device read returns the run's next input value
for that register, a write is logged; neither touches memory (item 17). A
`dev_regs` register (`isb; mrs {}, cntpct_el0`) is a device read too.
`while let PAT = e` under `"@device"` is a loop with the measure "MMIO reads
left before the run's bound" (`Rust.Dev.left`): exact for a loop that ends
within the bound, `.ub` (no claim) for one that never ends. Named
primitives (`prims`): `send_resched_ipi` is `Rust.sendReschedIpi`, which
changes nothing (item 15); `arch::halt()` is `Rust.halt`, `.panic`: the run
ends there.

### Other constructs, by the code that needs them

| Area (unit) | Constructs |
|---|---|
| Interrupt path (`ptos-irq`) | enum variants with integer or `bool` fields; constants of other files as `match` arms; `u32` `+`/`-` checked; a locked `Vec` with `partition_point` (`.ub` if not partitioned), `drain(..n).collect()`, `first().map_or`; `static` object arrays with `S[i]`, `iter()`, `any`, `filter().find()`, `filter().min_by_key()` in Rust's lazy order |
| Boot path (`ptos-init`) | a `static` of plain fields is a constant, its `const fn` initializer inlined; `*mut u32` device pointers; `spin_loop()` does nothing; `u32` `*`, `<<`, casts; `&o as *const T`; a `-> !` function ending in a call that does not return; `extern "Rust" { fn kernel_main() -> !; }`; a callee's extern inputs passed on as parameters |
| Memory map (`ptos-mm`) | `impl From` with `into()` and `?`; tuple-struct constants (`Errno(14)`); byte slices `&[u8]`/`&mut [u8]` (`Rust.Slice`, bytes of `St.mem`) with `len`, `as_ptr`, indexing, `get(lo..hi)`, subslices; `iter().find`/`any` and `iter_mut().find` on a `Vec` of `Copy` structs; `==` on unit enums; `u16` without arithmetic |
| Stack byte arrays (`ptos-mm`) | `let x = [0u8; N];` is `N` zero bytes of `St.mem` at the run's next stack address (`Rust.stackBuf`, item 22); `iter().position`, `u64::from_le_bytes`; a `loop` without `break` in a value-returning function (what follows is `.ub`) |

### The system call layer's constructs

In a unit with a `Mutex` type (`mutex_type`: pt-os's `os` crate;
`src/translate/os.rs`):

- `String`/`&str` are UTF-8 byte lists: literals, `==`, `len`, `as_bytes`,
  `clone`, `ends_with`/`contains`/`rsplit` of an ASCII character,
  `from_utf8`.
- An object field `Mutex<T>`: `x.f.lock()` as a temporary is the value; a
  method called through it writes the field back; `let g = x.f.lock();` is a
  guard.
- **Opaque drops** (`opaque_drops`: `Arc<File>`, `FdTable`, ...) are tracked
  as `Arc`s, each drop a call of the parameter `drop_T`; **opaque methods**
  (`T::m`) are parameters `T_m`; **records** (`BootInfo`, `TrapFrame`) are
  structs of other files read through the listed fields only.
- `Option`/`Result` combinators (`map`, `map_err`, `and_then`, `ok_or`,
  `unwrap_or`, `is_some_and`, ...), state-using closures called at once.
- `vec![0u8; n]` is a heap byte buffer at the run's next buffer address
  (`Rust.heapBuf`, `St.bufs`); a byte list borrowed as a slice is placed
  there (`Rust.placeBytes`); `to_le_bytes`, `from_le_bytes`,
  `copy_from_slice`.
- Array literals, `for` over lists, `chain`, `take`, `lo..=hi`; `match`
  guards on `Option`/`Result` and integers; `matches!`; integer casts and
  `try_from`; `Duration` as nanoseconds, `Instant` as a counter value;
  inline constant modules; `..Default::default()`; `type_hints` for `let`s
  rustc types from later uses.

Not modelled: whether allocations of strings and byte lists fail (a failed
allocation aborts the kernel, so a run that returns had none).

### Process creation and reaping

What `process::spawn`, `Mm::setup_stack` and `wait_child` use
(`src/translate/procs.rs`):

- **Maps:** `BTreeMap<K, V>` is a key-ascending `List (K × V)`; in a locked
  `static` (`TABLE`) its contents are state, seen by functions called while
  the lock is held. `len`, `get(&k).cloned()` (a new reference), `insert`,
  `remove`, `values()` with `filter().count()`, `any`, iteration.
- `iter().map(f).sum()`, `Vec::with_capacity`, `resize`, `unwrap_or_else`
  (called at once), tuple `match`es compiled column by column, `format!` of
  integers in decimal (`Rust.decimal`).
- **Drop glue:** a struct holding a value with `Drop` (`Mm`) gets `S.drop`
  (its fields' drops in declaration order); a counted object with such
  fields (`Process`) gets `T.dropArc` (count - 1, `.ub` at 0; at the last
  reference its fields dropped and the object freed). Nested drops of
  `Option`/`Result`/`Vec` of `Arc`s are composed (`Rust.dropOptM`, ...).
- `Arc::new(T { .. })` of a counted object: an allocation at the run's next
  object address (`St.objs`; `.ub` if null or live), count 1.
- **Closure methods** (`Inode::with_data`): the parameter returns what the
  closure would be called with, and the body runs in place.
- **Threads:** `Builder`, `JoinHandle`, `Thread` are opaque values;
  `b.spawn(move || f(x, ..))` is the parameter `Builder_spawn_f`, which on
  `Ok` owns the moved locals and on `Err` has dropped them.
- **Wait queues:** `Q.wait_until(&mut f)` (and `_interruptible`) is
  `Rust.waitUntil`/`waitUntilI`: the closure called until it returns `true`,
  blocking through the parameter `Q_block` at most `St.waits` times (`.ub`
  beyond); `Q.wake_all()` is a parameter.

### Process threads

`process_main` and `exit_process`:

A `loop` under `"@thread"`, outside any loop, closure or lock, splits the
function into `f.pre`, `f.loop_1` (one iteration), `f.post` and `f`, their
composition with at most `St.iters` iterations (`Rust.loopFuel`; `.ub`
beyond). An opaque function taking `&mut R` of a record (`run_user(&mut
frame)`) returns the new record; `&x` of a local record that is also an
object (`dispatch(&p, &frame)`) puts it at the run's next stack address
(`Rust.stackObj`). Also: `x.f.lock().take()`, `filter().map().collect()`,
enum variants with named fields, `format!` with `{:#x}` and an enum's
`Display` (a parameter); `fence(o)` does nothing.

### Formatted output

`fmt_writers`: unit structs of the unit with an `impl core::fmt::Write`
defining `write_str` (for pt-os, the console's `PanicWriter`;
`src/translate/fmt.rs`).

- `let mut w = path::W;` is a local of no data; `use core::fmt::Write;` is
  the only `use` allowed inside the function.
- `write!(w, ..)`/`writeln!(w, ..)` evaluate the arguments in order, then
  are `Rust.writeFmt core_fmt W_write_str { template, args } st`: the
  formatter `core_fmt : Rust.Fmt → List (List UInt8)` and `W_write_str` are
  parameters, and `writeFmt` calls `write_str` on each string in turn,
  stopping at the first error, as `core::fmt::write` does.
- Each placeholder is `{}` or `{:spec}` with only fill, alignment, sign,
  `#`, `0`, a literal width and precision and a type among `x`, `X`, `b`,
  `o`, one per argument, none named; anything else is refused.
- Also: `&str` literals and `const` arrays of them; `let (a, b): (u64,
  u64);` set by one `asm!` of several `mrs`; an object's address as `usize`;
  read-only integer-array fields; `#[cfg_attr(cond, allow(..))]`.

## Tested against rustc

`rust/validate/` runs pt-os's code and its translation on the same calls and
compares them. It covers two units:

| Unit | Functions |
|---|---|
| `ptos-frame` | all 9: the frame allocator and the `Pool` methods |
| `ptos-mmu` | all 22 translated: address spaces (`new`, `map`, `unmap`, `translate`, `drop`, ...), ASIDs, TLB and cache maintenance, `unmap_boot_blocks`, descriptors |

- rustc compiles the sources for the machine the test runs on, next to
  stand-ins for the lock, the board's constants and the linker's symbols
  (`rust/validate/harness/`). They are built twice: with overflow checks,
  debug assertions and no optimization, and without checks and optimized.
- `mem/frame.rs` is compiled unchanged. In `arch/mmu.rs` two lines are
  replaced (`src/compiled.rs`): the import of `asm!`, by a recorder of the
  instructions, and an ELF section name.
- A driver (`rust/validate/lean/`) runs the same calls on the translation.
  `basalt-eval` evaluates it, and the kernel evaluates a few short sequences
  too. The copy it runs writes memory with a function that is faster to
  evaluate, proved equal to `Rust.writeUsize` (`writeUsize_eq`).
- After each call the result, the allocators' state, the address spaces, the
  instructions executed and a few words of memory must be equal; at the end
  of a sequence, words of each of the first frames too. A panic must happen
  at the same call, and ends the sequence.
- 72 translator bugs (`src/mutants.rs`) are planted in the translations, and
  the test fails unless the comparison catches each one.

It does not test the code rustc generates for pt-os's own target, the parts
the stand-ins replace, memory outside the compared words, or the order of an
`asm!` block and the memory writes around it (the translation does not record
it either). Agreement on the generated calls is evidence, not a proof.
`RUST_VALIDATE_SCALE=10 cargo test --release -p basalt-rust-validate` compares
ten times as many random sequences, as the nightly run does.

## Trusted base

A theorem about a translated function says something about the Rust function
only if all of the following hold.

1. **The translator is faithful** on what it accepts: Rust's evaluation
   order, the meaning of each construct above, and the CPS plumbing (about
   15,000 lines: `src/translate.rs` and `src/translate/`).
2. **`Rust/Core.lean` matches rustc and the hardware:** `usize` is 64 bits,
   memory little-endian; checked arithmetic panics exactly when rustc's
   overflow checks fire, unchecked wraps; division by zero and out-of-bounds
   indexing panic.
3. **Constants:** const-mode wrapping agrees with rustc, which rejects
   overflowing constants.
4. **Raw pointers are valid when non-null and aligned.** Only null,
   alignment and wrap are checked; that the address is mapped, and that the
   identity map makes a physical frame address a valid kernel pointer, is
   assumed. Volatile accesses are plain accesses (single core, no caches).
5. **Each call of a function that locks a `static` is atomic:** the lock
   (`IrqSpinLock`) gives exclusive access and the `static` is private to its
   module, so calls are steps on `St`.
6. **Imported functions are inputs:** whatever `kernel_region`,
   `kernel_text` and `ram_end` return; the theorems state what they need (the
   image ends at a non-zero address below 2^48).
7. **`frame::init` runs once**, before any other allocator call
   (`kernel.rs:71`); `PtOs.Frame.Runs` starts from it.
8. **Memory between calls is arbitrary:** `Runs` allows any change to
   `St.mem` and the allocator's bitmap still decides what is free
   (`PtOs.MmuRefine` is stronger: no writes to page tables, `KStep.other`).
9. **`asm!` instructions** mean what `Rust/Arm.lean` says: the assembler
   emits exactly the named instruction with the operand in the register; `IS`
   TLBIs complete on every core before the following `dsb ish`; barriers
   order table stores before later walks; cache maintenance makes written
   code visible to instruction fetch; a `sys_regs` register has one value for
   the run (`CTR_EL0` is read-only identification).
10. **`AddressSpace` is used under its owner's lock** (`Mm`'s `Mutex`) and
    the ASID allocator under its spin lock, so each `mmu.rs` call is a step
    on `St`.
11. **Objects.** Modelled fields of `PerCpu`, `Tcb` and the other objects
    are accessed by one core at a time (a core's `PerCpu` and its `current`
    only by that core with IRQs masked, per pt-os's `SAFETY` comments);
    atomics are indivisible, any `Ordering` sequentially consistent;
    references are valid (`TPIDR_EL1` holds the core's `PerCpu`, `current` a
    live `Tcb`); the fields live outside `St.mem`, in memory that is no
    page-table frame (`ptos-spec/ASSUMPTIONS.md`, pt-os assumption 11).
12. **Opaque functions are parameters:** `schedule_impl` is whatever the
    caller's theorem assumes, `switch_context` whatever `SwitchOk` says.
13. **The heap.** Every block the allocator returns is in the kernel heap,
    disjoint from page-table and user frames and not otherwise aliased; its
    contents are the translation's values. A last `Arc<T>` drop frees the
    `T`'s block; what the `T` owns (a `Tcb`'s `name`, `start`) is freed with
    it and not logged.
14. **Locks of object fields** (`PerCpu::rq`) give exclusive access; their
    IRQ masking is not modelled.
15. **Primitives.** `send_resched_ipi` writes only interrupt-controller
    registers, which no translated code reads and which are not memory.
16. **Timer.** `CNTPCT_EL0` is a context value fixed for the run, as
    `CTR_EL0` and `TPIDR_EL1` (a device read per access where `dev_regs`
    lists it); `CNTP_CVAL_EL0`/`CNTP_CTL_EL0` writes have the model's
    meaning.
17. **Devices.** A volatile 32-bit access in an `mmio` function is a device
    register access that changes no byte of the model's memory; that the
    GIC path's addresses (`0x0801_000c`, `0x0801_0010`) and the boot path's
    (PL011 at `0x0900_0000`, GIC distributor at `0x0800_0000`) lie below RAM
    is checked (`dev_not_protected`), that devices do not write RAM is
    assumed. `arch::halt()` stops the core.
18. **Byte slices are memory:** a slice's bytes are `St.mem` at its address
    (the identity map, item 4); which frames a buffer occupies is the
    hypothesis `KernelBuf` (no page table, user frame or free frame).
19. **Signed integers** are their two's-complement bits, with the listed
    operations' Rust meaning.
20. **Dependencies' methods are their translations** (`AddressSpace::map`
    from the `os` crate is `PtOs.Mmu.AddressSpace.map`, under item 10);
    `impl From` is what `?` and `into` call.
21. **The boot path's untranslated calls** (`print_cpu_breadcrumb`,
    `print_boot_info`, `mem::heap::init`, `sched::init_idle_thread`) meet
    `PtOs.InitRust.Calls`; `kernel_main` is whatever the application
    provides; a `static`'s value when the Rust code starts is its initializer.
22. **Stack byte arrays are memory:** the `k`-th `[0u8; N]` of a run is `N`
    zero bytes of `St.mem` at an input address, under the theorem's
    hypothesis (`StackOk`, given by `reach_kernelBuf` in the kernel image);
    that rustc puts it there and does not reuse the bytes while it is live is
    assumed. A `Vec<u8>`'s bytes are values.
23. **The ELF reads** `u16_at`, `u32_at`, `u64_at` are parameters (their
    const generic `rd::<N>` is outside the subset), assumed to change no
    page-table state (`PtOs.MmRust.Pure`).
24. **The system call layer's opaque functions** (VFS, pipes, fd tables,
    process-table accessors, console, blocking calls, statistics, the drops of
    `Arc<File>`, `Arc<Inode>`, `FdTable`, `SpawnOptions`) meet `KOnly`,
    `FindOk`, `ListOk`, `StatusOk`, `AllocOk` (`SyscallRust.lean`,
    `ProcDrop.lean`). Heap byte buffers are at input addresses assumed kernel
    memory (`BufsOk`); a record's other fields are not read.
25. **Wait queues:** `wait_until` calls its closure, with the queue's lock
    held and IRQs masked, until it holds, blocking (`Q_block`,
    `Q_interrupted`) in between; the bound `St.waits` is an input.
26. **Objects allocated and freed:** `Arc::new` returns the run's next
    object address, assumed no live object's; at the last reference the
    modelled fields with drops are dropped, as `drop_slow` does, and the
    unmodelled fields freed without effect on the state.
27. **Closure methods:** `Inode::with_data(f)` calls `f` at most once, right
    away, with the file's bytes (read off `os/src/vfs.rs:266-272`).
28. **Threads:** `Builder::spawn(f)` makes a thread that owns what `f`
    captured on `Ok` and has dropped it on `Err`; `Builder`, `JoinHandle`
    and `Thread` clones and drops change only the scheduler's state.
29. **`format!`** writes integers in decimal without padding or in hex with
    `0x` (`{:#x}`), an enum by its `Display`, and does not fail to allocate.
30. **Process threads:** a run loop is a sequence of `f.loop_1` steps
    bounded by `St.iters`; `run_user(&mut frame)` runs user code until it
    traps or is interrupted, under its contract (`TrapChain.lean`,
    `El0Step.lean`); `set_address_space` is the core crate's, as the calling
    thread sees it; `classify` decodes the syndrome; `process_main`'s `frame`
    is the stack slot the run gives, unused by anything else while
    `dispatch` borrows it (reading only `x`); `fence` is not needed on one
    core.
31. **Formatted output:** `core::fmt` hands `write_str` a sequence of
    strings that depends only on the template and arguments and stops at the
    first error (the formatter is a parameter, so any formatter is covered);
    `write_str` is a parameter under the theorem's hypothesis (`ConsoleOk`);
    in `fatal_exception` `ESR_EL1`, `FAR_EL1`, `MPIDR_EL1` and `TPIDR_EL1`
    are fixed for the run (the handler runs with IRQs masked, and a fault in
    it re-enters the vector); the trap frame is a read-only object;
    `fatal_stop` is translated without the `semihosting` feature.

The kernel, `export::replay` and `checker2` check the proofs about the
translation as they check every other proof; no axioms beyond the standard
ones are used.

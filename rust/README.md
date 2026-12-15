# `basalt-rust`: safe Rust into Basalt

`basalt-rust` translates a small subset of Rust into Basalt definitions,
so that properties of Rust code can be proved in Basalt. It has two
units:
- pt-os's physical frame allocator (`src/mem/frame.rs`), refined in
  `ptos-spec/PtOs/Frame*.lean`;
- pt-os's page tables (`src/arch/mmu.rs`), which call the allocator,
  refined in `ptos-spec/PtOs/Mmu{Bits,Refine}.lean`.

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
  the unit's file, plus the board files whose constants it imports.
- `rust/tests/ptos-src/` holds copies of those files at the pt-os
  revision named in the header (pt-os is MIT-licensed; its licence is
  copied alongside).
- `rust/tests/ptos_frame.rs` and `rust/tests/ptos_mmu.rs` check three
  things:
  - the copies have the recorded hashes;
  - translating the copies again gives the checked-in file byte for byte;
  - with `PTOS_SRC=<pt-os checkout>` set, the checkout's files have the
    recorded hashes too, so the proofs are about that checkout's code.
- `rust/tests/translate.rs` tests the translator on small programs,
  including programs outside the subset, which it must refuse.

When pt-os changes `frame.rs` or `mmu.rs`, refresh the copies,
regenerate the files, and re-run the proofs.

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
- `loop_hints`: the measure of each `loop` and `while`;
- `sys_regs`: the system registers `asm!` may read with `mrs` (for
  `mmu.rs`, `ctr_el0`), each a field of `Ctx`.

## The subset and its meaning

The translator parses the source with `syn` and translates each function
on its own, in continuation-passing style. Anything outside the subset is
an error, never a silent approximation: labelled loops, `while let`,
`for` over anything but a `usize` range, a `loop` or `while` without a
measure,
closures, generics, traits, references other than `self`, heap
allocation, a `static mut` used other than through `addr_of!`, locals of
types with `Drop`, `let` of an unsuffixed literal without a type, `let`
without an initializer (except a `u64` an `asm!` output sets), unknown
methods or macros, `?` that would need `From`, and attributes other than
`doc`, `derive`, `allow` and (on functions) `inline`.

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
  - Locking inside a loop, `while let`, labels and `break` with a value
    are refused.

**`asm!`** is allowed only inside `unsafe`, with string templates whose
every line is one of the instructions of `Rust/Arm.lean` (`dsb ishst`,
`dsb ish`, `isb`, `tlbi vae1is, {}`, `tlbi aside1is, {}`,
`tlbi vmalle1is`, `msr ttbr0_el1, {}`, `dc cvau, {}`, `ic ialluis`), only
`in(reg)` operands and at most `options(nostack, preserves_flags)`. A
block appends its instructions, in order, to `St.asm`; the translated
code is otherwise unaffected. The one other form is a read of a fixed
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
- `msr ttbr0_el1, x` sets `TTBR0_EL1`.

What is assumed (trusted base item 9 below): the assembler emits exactly
the instruction the template names, with the operand in the register;
the `IS` (broadcast) TLBIs complete on every core before the `dsb ish`
that follows returns, so that the model's single local TLB stands for all
of them; the barriers are enough to order the table stores before
later walks (the model has no caches and no out-of-order walks); the
cache maintenance makes written code visible to instruction fetch; and a
register in `sys_regs` has one value for the whole run (`CTR_EL0` is
read-only identification).

**Calls into another unit** (`frame::alloc_frame()` from `mmu.rs`) call
the other unit's translation, passing its part of the context (`c.frame`)
and of the state (`POOL` and `mem`), and write both back.

**Calls to other modules** (`crate::arch::boot::kernel_region`, ...)
become parameters of the functions that make them. A theorem that holds
for every value of the parameter therefore holds whatever the callee
returns. Each generated definition cites its source lines.

## Trusted base

A theorem about a translated function says something about the Rust
function only if all of the following hold.

1. **The translator is faithful** on the code it accepts: Rust's
   evaluation order, the meaning of each construct listed above, and the
   CPS plumbing. It is about 3,400 lines of Rust (`src/translate.rs`).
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

The kernel, `export::replay` and `checker2` check the proofs about the
translation as they check every other proof. No axioms beyond the
standard ones are used.

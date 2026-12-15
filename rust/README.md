# `basalt-rust`: safe Rust into Basalt

`basalt-rust` translates a small subset of Rust into Basalt definitions,
so that properties of Rust code can be proved in Basalt. Its first unit,
and so far its only one, is pt-os's physical frame allocator
(`src/mem/frame.rs`). The refinement proof built on it is in
`ptos-spec/PtOs/Frame*.lean`.

```
basalt-rust ptos-frame --root PT_OS_CHECKOUT --out ptos-spec/PtOs/Generated/Frame.lean
basalt-rust ptos-frame --root PT_OS_CHECKOUT --check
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
- `rust/tests/ptos_frame.rs` checks three things:
  - the copies have the recorded hashes;
  - translating the copies again gives the checked-in file byte for byte;
  - with `PTOS_SRC=<pt-os checkout>` set, the checkout's files have the
    recorded hashes too, so the proofs are about that checkout's code.
- `rust/tests/translate.rs` tests the translator on small programs,
  including programs outside the subset, which it must refuse.

When pt-os changes `frame.rs`, refresh the copies, regenerate the file,
and re-run the proofs.

## The subset and its meaning

The translator parses the source with `syn` and translates each function
on its own, in continuation-passing style. Anything outside the subset is
an error, never a silent approximation: loops, closures, generics,
traits, references other than `self`, heap allocation, `static mut`,
unknown methods or macros, and attributes other than `doc`, `derive` and
`allow`.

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

**Raw pointers** are allowed only inside `unsafe` blocks, and only in
three forms:
- `(a as *const usize).read()` is `Rust.readUsize mem a`;
- `(a as *mut usize).write(v)` is `Rust.writeUsize mem a v`, little
  endian;
- `core::ptr::write_bytes(a as *mut u8, b, n)` is `Rust.writeBytes`.

They are undefined (`.ub`) on a null or misaligned address, or on a range
that wraps around the address space.

**Control flow.**
- `if`/`else`, `match` on enums, `Option` and `Result`, blocks, `let`, and
  early `return`.
- `assert!(c, ...)` is `if c then ... else .panic`. `panic!` and
  `unreachable!` are `.panic`.
- `&&` and `||` short-circuit.
- Loops are not in the subset, and the translator refuses them. The
  intended translation is well-founded recursion on a decreasing measure
  (Basalt's elaborator supports it), with `break` and `return` as
  outcomes. The allocator has no loops, so this is not implemented yet.

**Calls to other modules** (`crate::arch::boot::kernel_region`, ...)
become parameters of the functions that make them. A theorem that holds
for every value of the parameter therefore holds whatever the callee
returns. Each generated definition cites its source lines.

## Trusted base

A theorem about a translated function says something about the Rust
function only if all of the following hold.

1. **The translator is faithful** on the code it accepts: Rust's
   evaluation order, the meaning of each construct listed above, and the
   CPS plumbing. It is about 2,200 lines of Rust (`src/translate.rs`).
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
   pointer, is assumed (`frame.rs`'s `SAFETY` comments).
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
   free list, decides what is free.

The kernel, `export::replay` and `checker2` check the proofs about the
translation as they check every other proof. No axioms beyond the
standard ones are used.

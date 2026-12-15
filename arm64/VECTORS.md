# The ARM64 test-vector format, version 1.1

This document specifies a stable, line-based text format for **ARM64 test
vectors**. A test vector is one execution recorded on real hardware or QEMU:
the instructions, the machine state before them and the state after them.
The vectors validate the ARM64 model (PHASE2.md, "Validation of the model
itself"). An evaluator runs each vector's instructions from its pre-state in
the model and compares the result with the recorded post-state.

Vector files are produced by the oracle in `arm64/` (`arm64-oracle gen`) and
checked in under `arm64/vectors/*.vec`. The oracle is test tooling, and the
vectors are data, so neither is part of the trusted base. The format is
independent of the oracle: any tool that implements this document can read
or write the files.

The key words MUST, MUST NOT, SHOULD and MAY are used as in RFC 2119.

---

## 1. Overview

```
ARM64-VECTORS 1 0                       header: magic, major, minor
SOURCE native-apple-m4                  where the post-states were recorded
CLASS alu                               instruction class (informative)
SEED 1                                  generator seed (informative)
RESERVED X18 SP                         harness-reserved registers
VECTOR 0                                first vector
INSN 8b020020 add x0, x1, x2            instruction(s), in execution order
PRE X1 0000000000000001                 pre-state items
PRE X2 ffffffffffffffff
PRE NZCV 6
POST X0 0000000000000000                post-state items that changed
VECTOR 1
...
END 2                                   vector count
```

* **One record per line.** Every line is a single token or keyword followed
  by fields, separated by exactly one space.
* **States are sparse.** PRE lists what the instructions may depend on, and
  §6 gives defaults for everything else. POST lists only what changed.
* **Single pass.** Every line can be interpreted with what came before it.

The recommended file extension is `.vec`. The encoding is ASCII.

---

## 2. Lexical rules

1. Lines end with a single LF. The last line (`END n`) MUST end with LF and
   nothing may follow it. CR and TAB are not allowed anywhere.
2. Fields are separated by **exactly one** space. Leading, trailing and
   doubled spaces are not allowed, and neither are blank lines.
3. A **comment line** starts with `#`. It MAY appear anywhere after the
   header line, and readers ignore it.
4. `hex64` is exactly 16 lower-case hexadecimal digits: a 64-bit value,
   zero-padded.
5. `hex32` is exactly 8 lower-case hexadecimal digits: an instruction
   encoding, as the 32-bit little-endian word read as an integer.
6. `nib` is exactly one lower-case hexadecimal digit (a 4-bit value).
7. `bytes` is a non-empty, even-length run of lower-case hexadecimal digits,
   two per byte, in increasing address order.
8. `nat` is a decimal natural number without leading zeros.
9. `hex128` is exactly 32 lower-case hexadecimal digits: a 128-bit value,
   zero-padded (minor version 1).

---

## 3. Grammar

```ebnf
file        = header , { header-line | comment } , { vector } , end ;
header      = "ARM64-VECTORS" , SP , "1" , SP , minor , NL ;
header-line = ( "SOURCE" , SP , source
              | "CLASS" , SP , word
              | "SEED" , SP , nat
              | "RESERVED" , { SP , reserved } ) , NL ;
vector      = "VECTOR" , SP , nat , NL ,
              insn , { insn | comment } ,
              { pre | comment } , { post | comment } , { unchecked | comment } ;
insn        = "INSN" , SP , hex32 , SP , text , NL ;
pre         = "PRE" , SP , item , NL ;
post        = "POST" , SP , item , NL ;
unchecked   = "UNCHECKED" , SP , item-name , SP , reason , NL ;
end         = "END" , SP , nat , NL ;

item        = "X" , regnum , SP , hex64
            | "NZCV" , SP , nib
            | "DAIF" , SP , nib
            | "EL" , SP , ( "0" | "1" | "2" | "3" )
            | "SPSEL" , SP , ( "0" | "1" )
            | "PC" , SP , hex64
            | "SYS" , SP , sysreg , SP , hex64
            | "MEM" , SP , hex64 , SP , bytes
            | "Q" , qregnum , SP , hex128 ;              (* minor 1 *)
item-name   = "X" , regnum | "NZCV" | "DAIF" | "EL" | "SPSEL" | "PC" | "SYS" , SP , sysreg ;
regnum      = "0" | "1" | … | "30" ;                    (* no leading zero *)
qregnum     = "0" | "1" | … | "31" ;                    (* no leading zero *)
sysreg      = "TPIDR_EL1" | "ELR_EL1" | "SPSR_EL1" | "ESR_EL1" | "FAR_EL1"
            | "VBAR_EL1" | "SCTLR_EL1" | "TCR_EL1" | "MAIR_EL1" | "TTBR0_EL1" ;
reason      = "unobservable" | "qemu-deviation" ;
reserved    = "X" , regnum | "SP" ;
source      = word ;                                     (* see §7 *)
text        = printable ASCII, no doubled spaces, not starting or ending with a space ;
```

Further constraints, all checked by the reader (`arm64::vectors`):

* Header lines (`SOURCE`, `CLASS`, `SEED`, `RESERVED`) come before the first
  `VECTOR`. `SOURCE` and `CLASS` are required.
* Vectors are numbered densely from 0, in order. `END n` gives the number of
  vectors, and a mismatch makes the file malformed.
* Within a vector the order is all `INSN` lines, then `PRE`, then `POST`,
  then `UNCHECKED`. Each vector has at least one `INSN`.
* An item kind (`X3`, `NZCV`, `SYS ELR_EL1`, ...) appears at most once in a
  vector's PRE list and at most once in its POST list. `MEM` items in one
  list MUST NOT overlap.
* An `UNCHECKED` item MUST NOT also appear in the vector's POST list, and
  appears at most once.
* **Writers** MUST emit items in canonical order: X registers ascending,
  then NZCV, DAIF, EL, SPSEL, PC, then SYS in the order of `sysreg` above,
  then MEM by address, then Q registers ascending. **Readers** MAY accept
  any order.

The minor version is incremented for backward-compatible additions (new
items, system registers or reasons). Readers MUST reject an unknown major
version. Minor version 1 added the `Q<n>` items; writers emit `1 1` for a
file that uses them and `1 0` otherwise, so every 1.0 file is unchanged.

---

## 4. Items

| Item | Meaning |
|---|---|
| `X<n> v` | general register Xn, n in 0..30 |
| `NZCV f` | PSTATE.{N,Z,C,V} as a nibble: N = 8, Z = 4, C = 2, V = 1 |
| `DAIF f` | PSTATE.{D,A,I,F} as a nibble: D = 8, A = 4, I = 2, F = 1 |
| `EL e` | PSTATE.EL |
| `SPSEL s` | PSTATE.SP (1: SP_ELx, 0: SP_EL0) |
| `PC v` | the program counter |
| `SYS R v` | the 64-bit system register R |
| `MEM a bytes` | the bytes at addresses a, a+1, ... |
| `Q<n> v` | the 128-bit SIMD&FP register Vn, n in 0..31 (minor 1) |

The instruction words of the `INSN` lines are the input. If the vector gives
a `PC`, the instructions sit at PC, PC+4, ... in execution order. An
evaluator MUST NOT read them from `MEM`, and their addresses need not be
listed there. The assembler text is informative: it is `llvm-mc` syntax, and
it MAY use aliases (`cmp`, `lsl`, `ubfx`, `cset`, ...).

---

## 5. Execution

A vector's step executes the `INSN` instructions in order, starting from the
pre-state. It ends after the last instruction, or **as soon as an
instruction takes an exception or returns from one** (`eret`). The post-state
is the state at that point. After an exception it is the state at the first
instruction of the handler: PC is the vector address, and ELR_EL1,
SPSR_EL1, ESR_EL1 etc. hold their new values. After `eret` it is the state
at the return address.

Every vector starts with the local exclusive monitor in the Open Access
state: the harnesses execute `clrex` before each case. A store-exclusive may
fail spuriously in the architecture. The vectors record the observed
outcome, which is always success when the monitor holds a matching
reservation. A model with a non-deterministic monitor treats this as one
allowed outcome.

---

## 6. States

### 6.1 Pre-state

The pre-state is the PRE items plus these defaults:

* a general register Xn that is not listed and not reserved (§6.4) holds
  **`fill(n) = 0x5a5a5a5a5a5a5a00 + n`**, a value distinct per register and
  unlikely to arise by accident;
* NZCV, if not listed, is 0;
* every other item that is not listed (DAIF, EL, SPSEL, PC, system
  registers, memory, SIMD&FP registers) is **unspecified**. A correct execution does not depend
  on it. If the model needs an unspecified value, the vector is not
  applicable to it, and the evaluator SHOULD report that as an error, not a
  mismatch.

**Memory.** Memory is specified only at the bytes that `MEM` items list. A
correct execution reads only listed bytes. Its writes either touch listed
bytes or are recorded in POST.

**Address translation.** If PRE lists `SYS TTBR0_EL1`, translation is on.
SCTLR_EL1, TCR_EL1, MAIR_EL1 and TTBR0_EL1 are then all listed, and `MEM`
addresses are **physical**. PRE also lists the translation-table descriptors
that a walk of each accessed address reads, so a model performs the walk
itself. If PRE does not list `SYS TTBR0_EL1`, memory is **flat**: addresses
are used as given, with no translation and no permission checks. (Under QEMU
these vectors do run with the MMU on, but through mappings that are Normal,
read/write and invisible to the instructions tested.)

### 6.2 Post-state

The expected post-state is the pre-state updated by the POST items:

* an item listed in POST has that value afterwards;
* an item that is specified in the pre-state, not listed in POST and not
  `UNCHECKED` is **unchanged**;
* an item that is unspecified in the pre-state, not listed in POST and not
  `UNCHECKED` is unspecified afterwards, and the evaluator MUST NOT compare
  it.

POST lists exactly the specified items whose value changed, plus the items
that the step newly defines (for example ESR_EL1 after an exception). A write
of a value equal to the old one is therefore invisible. Memory in POST is
given as runs of changed bytes.

### 6.3 UNCHECKED

`UNCHECKED <item> <reason>` says that the recorded run does not give the
item's post value, so evaluators MUST NOT compare it. Reasons:

* `unobservable`: the harness cannot observe the item at the point where
  the post-state is taken. After an `eret` to EL0, for instance, EL0 code
  cannot read ELR_EL1 or SPSR_EL1, and EL1 can only regain control by taking
  another exception, which overwrites them.
* `qemu-deviation`: the source (QEMU) is known to disagree with the
  architecture on this item, so its value is not a reference (§8).

### 6.4 Reserved registers

`RESERVED` names registers that the harness owns. They are never operands of
the tested instructions and are unspecified in both states. Every file the
oracle currently writes reserves:

* `SP`. The harnesses point SP (SP_EL0 and SP_EL1 under QEMU) at the frame
  holding the case's state while the instructions run.
* `X18`, the platform register on Apple platforms, which the kernel may
  clobber at any time. QEMU vectors reserve it too, so that vectors replay
  unchanged on both runners.

---

## 7. Sources and classes

`SOURCE` names where the post-states were recorded:

* `native-<cpu>` (e.g. `native-apple-m4`): run natively at EL0 on an AArch64
  host. Integer classes only.
* `qemu-<version>-cortex-a53` (e.g. `qemu-11.1.3-cortex-a53`):
  `qemu-system-aarch64 -M virt -cpu cortex-a53`, TCG, with the cases run at
  EL1 (or dropped to EL0) by the bare-metal image in `arm64/src/qemu.rs`.
  The virt board implements EL0 and EL1 only, so there is no EL2 or EL3.

`CLASS` (informative) is the generator class:

| class | contents | flat/translated | source |
|---|---|---|---|
| `alu` | ADD/SUB/ADDS/SUBS (immediate, shifted, extended register), ADC/SBC(S), CMP/CMN/NEG/NGC | flat | native |
| `logic` | AND/ORR/EOR/ANDS (bitmask immediate) and AND/BIC/ORR/ORN/EOR/EON/ANDS/BICS (shifted register), MOV/MVN/TST | flat | native |
| `shift` | LSLV/LSRV/ASRV/RORV, LSL/LSR/ASR/ROR by immediate | flat | native |
| `muldiv` | MADD/MSUB/MUL/MNEG, S/UMADDL, S/UMSUBL, S/UMULL, S/UMULH, UDIV/SDIV | flat | native |
| `cond` | CSEL/CSINC/CSINV/CSNEG and aliases, CCMP/CCMN (register and immediate) | flat | native |
| `bitfield` | SBFM/BFM/UBFM and aliases, EXTR, CLZ/CLS/RBIT/REV/REV16/REV32 | flat | native |
| `movw` | MOVZ/MOVN/MOVK | flat | native |
| `ldst` | LDR/STR in all widths, sign-extending loads, LDP/STP/LDPSW; unsigned offset, pre/post-index, unscaled, register offset; over a 64-byte sandbox | flat | native |
| `seq` | straight-line sequences of 2–4 integer instructions | flat | native |
| `sysreg` | MRS/MSR of NZCV, DAIF, TPIDR_EL1, ELR_EL1, SPSR_EL1; MSR DAIFSet/DAIFClr; MRS CurrentEL/SPSel; at EL1 | flat | qemu |
| `exc` | SVC, BRK, UDF at EL0 and EL1, HVC at EL0, an EL1 register read from EL0; ERET to EL0t/EL1t/EL1h | flat | qemu |
| `excl` | LDXR/LDAXR/STXR/STLXR (B/H/W/X), CLREX, LDAR/STLR; misaligned exclusives | flat | qemu |
| `mmu` | LDR/STR/BR through pt-os's stage-1 configuration: page and block descriptors, AP, UXN/PXN, access flag, invalid entries, out-of-range VA | translated | qemu |
| `fppair` | STP/LDP of SIMD&FP pairs, `Dt1, Dt2` and `Qt1, Qt2`, signed offset from an X register, aligned and unaligned, over the sandbox (minor 1) | flat | qemu |

Integer vectors carry their memory at the sandbox address
`0x0000000800000000`, which both runners map (natively with a fixed `mmap`,
and under QEMU through a stage-1 block). `ldst` vectors therefore replay
unchanged on both runners.

`fppair` vectors are recorded at EL1 under QEMU with `CPACR_EL1.FPEN = 0b11`
(no SIMD&FP trap). The harness loads the instruction's two registers from
the frame immediately before it and stores them back immediately after it,
so PRE and POST list exactly those two registers as `Q` items (one, for
`STP Qt, Qt`). `LDP` with `t1 = t2` (CONSTRAINED UNPREDICTABLE) is not
generated, and every access lies in the sandbox, so no vector faults. A D
load shows the zero-extension of the upper 64 bits. The base register is
never SP (reserved, §6.4).

`sysreg`, `exc`, `excl` and `mmu` vectors always list `EL`, `PC`, `TPIDR_EL1`
and `VBAR_EL1` in PRE. EL1 vectors also list `SPSEL`, `DAIF`, `ELR_EL1` and
`SPSR_EL1`. `exc` vectors list `SCTLR_EL1`, because EL0 access to DAIF
depends on SCTLR_EL1.UMA. The configuration registers (VBAR_EL1, and for
`mmu` also SCTLR_EL1, TCR_EL1, MAIR_EL1 and TTBR0_EL1) are read back after
every step, so "unchanged" is observed, not assumed. The harness does not
re-read descriptor memory. The model in PHASE2.md is Armv8.0 and so performs
no hardware access-flag or dirty-bit updates, which means descriptors stay
unchanged.

---

## 8. Known deviations of the sources

* **QEMU clears NZCV on exception entry.** QEMU 11.1.3 writes PSTATE with
  `pstate_write(env, PSTATE_DAIF | new_mode)` in
  `arm_cpu_do_interrupt_aarch64`, which zeroes N, Z, C and V. The
  architecture leaves them unchanged: `AArch64.TakeException` assigns EL,
  nRW, SP, SS, D, A, I, F and IL, but not NZCV. QEMU vectors that take an
  exception therefore carry `UNCHECKED NZCV qemu-deviation`. The SPSR_EL1
  they record holds the correct pre-exception NZCV.
* **HVC at EL1 is not tested.** Without EL2 it is UNDEFINED, but QEMU's virt
  board routes it to its built-in PSCI firmware, which returns
  `X0 = 0xffffffffffffffff` (NOT_SUPPORTED). HVC from EL0 is tested, and is
  UNDEFINED.
* SPSR_EL1 is written only with bits defined in Armv8.0 (mask
  `0xf03003df`). Whether its RES0 bits are stored is an implementation
  choice, so vectors do not depend on it.

Apart from these, the checked-in vectors show no disagreement between the
native host, QEMU and `refsim`: every integer vector replays identically on
both runners, and refsim agrees with every vector it models.

---

## 9. Checking

A vector file *agrees* with an evaluator when, for every vector, the
evaluator's post-state equals the expected post-state (§6.2) on every item
that the expected post-state specifies and that is not `UNCHECKED`, and the
evaluator wrote no memory outside the expected post-state's memory.

`arm64-oracle check --refsim FILE` runs the reference interpreter
`arm64/src/refsim.rs`, an independent opinion written from the Arm ARM
pseudocode. It covers every class except `mmu` and `fppair`. `check
--native` and `check --qemu` replay a file on a runner and compare the
results the same way. The QEMU image is deterministic, so the replayed instructions land at
the recorded PCs.

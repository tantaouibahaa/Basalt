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
| `simdq` | LDR/STR `Qt, [Xn, #imm]` (128-bit, unsigned offset), aligned and unaligned, over the sandbox | flat | qemu |
| `simddup` | DUP `Dd, Vn.D[i]` (`MOV Dd, Vn.D[i]`), both elements | flat | qemu |
| `fppost` | STP/LDP `Dt1, Dt2, [Xn], #imm` (post-index), aligned and unaligned, over the sandbox | flat | qemu |
| `fppre` | STP/LDP `Dt1, Dt2, [Xn, #imm]!` (pre-index), aligned and unaligned, over the sandbox | flat | qemu |
| `adr` | ADR/ADRP, offsets across the whole range | flat | qemu |
| `hint` | every HINT encoding (NOP, YIELD, WFE, SEV, ..., unallocated hints) at EL1 and EL0; WFI at EL0 (it traps) | flat | qemu |
| `barrier` | DSB/DMB/ISB with every CRm, CLREX, at EL1 and EL0 | flat | qemu |
| `cache` | the DC and IC operations the decoder accepts, by set/way or on a mapped address, and DC CVAP (Armv8.2: UNDEFINED), at EL1 | flat | qemu |
| `tlbi` | every TLBI operation the decoder accepts (VMALLE1, VAE1, ASIDE1, VAAE1, VALE1, VAALE1, and their IS forms), at EL1, and at EL0 (UNDEFINED) | flat | qemu |
| `prfm` | PRFM (immediate, register, literal) and PRFUM, any operation and address | flat | qemu |
| `ldnp` | STNP/LDNP (W and X) over the sandbox, aligned and unaligned | flat | qemu |
| `sysreg2` | MRS of VBAR/SCTLR/TCR/MAIR/TTBR0_EL1; MSR then MRS of ESR_EL1 and FAR_EL1; MSR SPSel (and MRS SPSel); EL0 accesses to EL1 registers, CurrentEL, SPSel (UNDEFINED) and to NZCV/DAIF | flat | qemu |
| `undef` | UDF and unallocated encodings inside the model's instruction groups, at EL1 and EL0 | flat | qemu |
| `mmuldst` | every single-register and pair load/store, LDNP/STNP, LDAR/STLR and the exclusives through pt-os's stage-1 configuration (the `mmu` pages), at EL0 and EL1, aligned and misaligned | translated | qemu |
| `branch` | B, BL, B.cond, CBZ/CBNZ, TBZ/TBNZ, BR, BLR, RET from the probe region (below) | translated | qemu |
| `literal` | LDR (literal) W/X, LDRSW (literal), PRFM (literal) from the probe region | translated | qemu |

Integer vectors carry their memory at the sandbox address
`0x0000000800000000`, which both runners map (natively with a fixed `mmap`,
and under QEMU through a stage-1 block). `ldst` vectors therefore replay
unchanged on both runners.

`fppair` vectors are recorded at EL1 under QEMU with `CPACR_EL1.FPEN = 0b11`
(no SIMD&FP trap). The harness loads the instruction's two registers from
the frame immediately before it and stores them back immediately after it,
so PRE and POST list exactly those two registers as `Q` items (one, for
`STP Qt, Qt`). The `simdq`, `simddup`, `fppost` and `fppre` vectors are
recorded the same way, with the instruction's vector registers (`Qt` for
`LDR`/`STR Q`, `Dd` and `Vn` for `DUP`, `Dt1` and `Dt2` for the pairs). `LDP` with `t1 = t2` (CONSTRAINED UNPREDICTABLE) is not
generated, and every access lies in the sandbox, so no vector faults. A D
load shows the zero-extension of the upper 64 bits. The base register is
never SP (reserved, §6.4).

The classes from `adr` on were added for the validation bar (§10) and
are recorded by the same harness as `sysreg`, `exc`, `excl` and `mmu`
(`arm64/src/extra.rs`), except `branch` and `literal`
(`arm64/src/probe.rs`), whose effect depends on their own address. Those
run from the **probe region**: a 2 MiB block at VA `0x180000000` (PA
`0x4a000000`, EL1 read/write/execute, UXN) that the image fills with
`brk #0` at boot. The harness writes the instruction at the middle of the
region (`0x180100000`), performs the cache maintenance for modified code,
and `eret`s to it at EL1t or EL1h with the case's NZCV and DAIF. The
instruction's successor is always an exception at the *next* PC: a
`brk #0` there means the instruction completed, and the post-state is the
dumped registers with NZCV, DAIF, EL and SPSel from SPSR_EL1 and the PC
from ELR_EL1 (the BRK's own effects are not part of the vector, so PRE does
not list ELR_EL1 or SPSR_EL1); an instruction abort or PC alignment fault
at the target is recorded as the exception it is, which the model takes
too (§9: after a taken branch under translation the evaluator fetches at
the target). Branch offsets are never 0, register targets are never the
probe's own address or an executable part of the image, and immediate
targets beyond the region fault (unmapped). Probe vectors are translated:
PRE lists the configuration registers, the walks of the probe's address
and of its target, and, for a literal load, the bytes it reads (the
region's `brk #0` words or the probe word itself).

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
* **WFI at EL1 is not tested**: nothing wakes the CPU, so QEMU halts. WFI
  at EL0 traps (pt-os's SCTLR_EL1 has nTWI = 0) and is tested.
* **WFE runs with the event register set.** Whether WFE completes or (at
  EL0, with nTWE = 0) traps depends on the event register, which is not
  part of the vector state and which the model does not have; the model
  behaves as when it is set. The harness executes `SEVL` before every case
  so that QEMU starts there too (and WFE at EL1 cannot halt it).
* **HLT is not tested**: QEMU runs with semihosting, which intercepts
  `hlt #0xf000` (the harness's own exit path); without a halting debug
  mode HLT is UNDEFINED, as the model has it. SMC is tested (UNDEFINED
  without EL3), HVC only from EL0 (above).
* DC and IC are not tested at EL0: the model treats them as no-ops at any
  EL and does not model the `SCTLR_EL1.UCI` trap (`arm64/model/README.md`).

Apart from these, the checked-in vectors show no disagreement between the
native host, QEMU and `refsim`: every integer vector replays identically on
both runners, and refsim agrees with every vector it models (refsim is not
run on the classes added for §10, which are checked against the model
itself).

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

`arm64-validate check FILE...` (crate `arm64/validate`) checks files
against the Lean model itself, by the fast path of §10 (`--kernel`: by the
kernel); `tactic/tests/arm64_model.rs` checks a sample of every file by
`decide`.

---

## 10. The validation bar: 10^5 executions per opcode

PHASE2.md milestone 2.1 asks that the model match QEMU on 10^5 random
instruction executions per opcode. This section says what an opcode is,
how the executions are generated, recorded and checked against the Lean
model, why the fast checker can be trusted, and what the full run found.

### 10.1 Opcodes

An opcode is an instruction of the Arm ARM's A64 index (one instruction
page: `ADD (immediate)`, `LDR (register)`, `CBNZ`, ...) that the model's
decoder (`Arm64.decode`, and `decodeFpPair` of the SIMD&FP pair
extension) accepts. W and X forms and the addressing variants of one page
are one opcode; WFE and WFI are opcodes of their own (WFI traps at EL0) and
`HINT` is every other hint; every word the decoder maps to `UNDEFINED` is
the opcode `UNDEFINED`. The inventory is `arm64/src/opcodes.rs`
(`arm64-validate inventory` prints it): 155 opcodes (150 when the full run
of §10.4 was made; the 5 of the second SIMD&FP extension are validated in
§10.5), each with the decoder
constructor it must decode to.

`opcodes::classify` maps a word to its opcode. It is written from the A64
encoding tables, so it is a second opinion on the decoder rather than a
copy of it: the full run evaluates the Lean decoder on every distinct word
it executes and requires the constructor to be the classifier's, and a
test does the same on about 70,000 words (every word of the checked-in vectors,
and random words in every major encoding group).

### 10.2 Generation and recording

Every class of §7 is a seeded stream of random cases
(`arm64/src/suite.rs`): random registers, flags and immediates, with edge
values (0, all-ones, sign boundaries) favoured; aligned and unaligned
addresses; EL0 and EL1; and the faults each class can take (alignment,
translation, permission and access-flag faults, UNDEFINED, traps). A
vector counts for the opcode of its last instruction.

For each opcode the run takes `per_opcode` vectors from the classes that
produce it. A first pass draws 20,000 cases of every class (from a separate
stream) to see which opcodes it produces and how often. The classes are
then run in a fixed order; each keeps a case if its opcode still needs
vectors from it, its share being proportional to how often it produces the
opcode among the classes still to run. The vectors are therefore a
deterministic function of the seed and the target. Kept cases are recorded
under QEMU, 1,024 per QEMU process, by the harness and the vector
construction of `arm64-oracle gen --qemu` (integer classes too: in the
full run every post-state comes from QEMU).

The full run is not checked in. The repository has the generator seeds
(seed 1 for every class), samples of every class (500 to 2,000 vectors, 28,000 in all) in
`arm64/vectors/` (regenerated and replayed under QEMU by the ignored
`qemu_replays_every_vector_and_regenerates_system_vectors` test), and the
command that regenerates and checks everything:

```
cargo run --release -p basalt-arm64-validate --bin arm64-validate -- \
    full --seed 1 --per-opcode 100000 --out arm64-validation
```

(or `ARM64_FULL=100000 cargo test --release -p basalt-arm64-validate
--test validate -- full --nocapture`). It needs `qemu-system-aarch64`,
`llvm-mc` and `llvm-objcopy`, writes `report.md` (the tables below) and the
mismatching vectors as `.vec` files, and fails if any vector, decoder
check, kernel check or control fails. A run takes hours, so the driver
keeps two files in `--out` as it goes: `report.partial.md`, rewritten every
five minutes, and `checkpoint.txt`, written after each class once all of
that class's vectors are checked. `--resume` continues an interrupted run
from the checkpoint: it skips the finished classes and resumes the
following ones on the same cases. A QEMU batch that fails as a whole
(assembling, linking or starting the emulator, e.g. on a full disk) is
retried for up to half an hour before its cases count as harness errors.

### 10.3 Checking against the Lean model: the fast path

What is checked is the model's own vector checker: the Lean term
`Arm64.runVector v` (`runFpVector v` for `fppair`), where `v` is the vector
as a Lean value. `decide` checks the same term in
`tactic/tests/arm64_model.rs`, but `decide` evaluates by substitution in
both the elaborator and the kernel, at 20–200 ms a vector, and 1.5×10^7
vectors would take weeks. The fast path (`eval/`, crate `basalt-eval`) is
a call-by-need evaluator for closed terms of the kernel-checked
environment:

* It interprets the environment's definitions; it contains no ARM64
  semantics. The model is loaded from `arm64/model/` by the elaborator, and
  every declaration goes through the kernel, exactly as for the proofs.
* Every step is one of the kernel's reduction rules on the term the
  environment represents: beta, zeta, delta (the stored value), iota (the
  recursor rule's right-hand side, as stored in the kernel's
  `RecursorVal`), projections of constructor applications, quotient
  reduction, and the Nat-literal operations the kernel itself accelerates,
  computed by the kernel's own `NatOp::eval` (only those whose definitions
  the kernel matched against its reference bodies). So a result
  `Bool.true` means `runVector v` reduces to `true` by the kernel's
  definitional unfolding, which is what `decide` establishes. The one
  shortcut is in K-like recursors (`Eq.rec` and the like), whose proof
  argument is not evaluated; on closed well-typed terms that is the
  kernel's result whenever the kernel's check succeeds.
* A term that does not reduce to a constructor (an axiom, an `opaque`
  constant, a `Nat.pow` too large for the kernel) is an error, not a
  verdict. Errors fail the run.

The vector term is built directly as a kernel expression
(`arm64/validate/src/term.rs`). Its construction is checked three ways.
On a sample the kernel type-checks it (its type must be `Bool`) and
reduces it with `TypeChecker::whnf`, and that verdict must equal the fast
path's: every 1,024th vector of each batch and the first four of every
opcode in the full run, and six of every checked-in file in CI. On the
same sample a **negative control** (the vector with one expected register
value changed) must be rejected by both, so the checker cannot pass by
accepting everything. And the `decide` test builds the same vectors as
Lean source text through the elaborator, independently of `term.rs`.

The evaluator and the term builder are test tooling: no proof uses them,
and they add nothing to the trusted base. A bug in them could hide a model
mismatch (a false "agree"); the kernel sample and the controls bound that
risk, and every vector that the evaluator accepts is one that the kernel
would accept by the same rules.

One change to `Arm64/Vector.lean` serves the fast path: the memory
comparison walks each `MEM` item's bytes once, instead of looking every
byte up again in the item lists, which is linear instead of quadratic in
the item size. Because the `MEM` items of one list do not overlap (§3),
it compares exactly the same bytes with the same expected values. The
`decide` test checks the changed definitions.

### 10.4 Results

The full run: seed 1, `--per-opcode 100000`, QEMU 11.1.3 (`-cpu
cortex-a53`) on an Apple M4 shared with other jobs, 9 worker threads, in
one uninterrupted run (no resume):

* **15,000,000 vectors, exactly 100,000 for each of the 150 opcodes, all
  agree with the model.** No mismatches, no evaluation errors, no harness
  errors, no shortfall.
* 15,101 vectors were also type-checked and reduced by the kernel
  (`TypeChecker::whnf`); every kernel verdict equals the fast path's. Their
  15,101 negative controls were all rejected.
* The Lean decoder agreed with the classifier on every word executed
  (11,952,558 decodings, counting each distinct word once per thread).
* Wall time 19,685 s (5 h 28 min); 3,560 s of it in QEMU and 170,008 s
  in the fast path, both summed over threads (11 ms a vector on average).
  The memory classes (`ldst`, `excl`, `mmuldst`: 30% of the vectors)
  take about 60% of the evaluation time, because translation and byte
  memory are slow to evaluate by kernel rules.

Cases drawn and kept per class (a drawn case is dropped when its opcode
needs no more vectors from that class; `hint` draws many because WFE and
WFI are rare in its stream):

| class | drawn | kept |
|---|---:|---:|
| adr | 200258 | 200000 |
| alu | 1385621 | 1364310 |
| barrier | 401645 | 400000 |
| bitfield | 3363966 | 754374 |
| branch | 1806168 | 936821 |
| cache | 368079 | 207496 |
| cond | 866176 | 687648 |
| exc | 1000297 | 316072 |
| excl | 4079514 | 1250521 |
| fppair | 200463 | 200000 |
| hint | 25541535 | 300000 |
| ldnp | 188125 | 187644 |
| ldst | 6182094 | 1560208 |
| literal | 399973 | 249648 |
| logic | 1151103 | 1026675 |
| mmu | 564776 | 416812 |
| mmuldst | 5932915 | 1647994 |
| movw | 300832 | 300000 |
| muldiv | 3191238 | 858791 |
| prfm | 399972 | 350352 |
| seq | 3805342 | 860934 |
| shift | 519951 | 447268 |
| sysreg | 249222 | 167911 |
| sysreg2 | 253653 | 128059 |
| tlbi | 100000 | 100000 |
| undef | 80462 | 80462 |

Mismatches found while the run was being built (the 300-per-opcode trial
runs and the replay of the new classes) were all model bugs, fixed in
`Arm64/Decode.lean` and `Arm64/Exec.lean` before the full run:

* **DC CVAP** (`sys #3, c7, c12, #1`) was decoded as a cache-maintenance
  no-op. It is an Armv8.2 instruction (FEAT_DPB), so on the modelled
  Armv8.0 core (and on QEMU's Cortex-A53) it is UNDEFINED. The decoder
  now maps it to `UNDEFINED`.
* **WFI at EL0** was a no-op in the model. With `SCTLR_EL1.nTWI` = 0 (as
  pt-os runs) it traps to EL1 (EC 0x01, ISS 0x1e00000) on QEMU, as the
  Arm ARM specifies. The model now decodes `WFX (wfe : Bool)`, and WFI at
  EL0 with nTWI clear raises that exception.
* **WFE** depends on the event register, which the model does not have:
  QEMU traps WFE at EL0 (with nTWE clear) only when the register is clear,
  and at EL1 it waits for an event. The harness now executes `SEVL` before
  every case, so WFE completes, and the model treats WFE as a no-op. The
  event register is a documented gap (§8, `arm64/model/README.md`).

No pt-os proof decodes a WFI, WFE or DC CVAP word, so no proof changed;
`StepLemmas.lean` has one new case (`WFX`) for the new constructor.

Per opcode (`kernel checks`: vectors also reduced by the kernel;
`controls`: negative controls, all rejected; `eval time`: fast-path time
summed over threads; `classes`: where the vectors came from):

| opcode | decoder | vectors | agree | mismatch | error | harness | kernel checks | controls | eval time | classes |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| ADD (immediate) | ADD_SUB_IMM | 100000 | 100000 | 0 | 0 | 0 | 96 | 96 | 364.7 s | alu 84442, seq 15558 |
| ADDS (immediate) | ADD_SUB_IMM | 100000 | 100000 | 0 | 0 | 0 | 94 | 94 | 374.3 s | alu 85477, seq 14523 |
| SUB (immediate) | ADD_SUB_IMM | 100000 | 100000 | 0 | 0 | 0 | 104 | 104 | 363.5 s | alu 84983, seq 15017 |
| SUBS (immediate) | ADD_SUB_IMM | 100000 | 100000 | 0 | 0 | 0 | 91 | 91 | 379.9 s | alu 85943, seq 14057 |
| ADD (shifted register) | ADD_SUB_SHIFT | 100000 | 100000 | 0 | 0 | 0 | 112 | 112 | 419.4 s | alu 85776, seq 14224 |
| ADDS (shifted register) | ADD_SUB_SHIFT | 100000 | 100000 | 0 | 0 | 0 | 103 | 103 | 438.6 s | alu 86345, seq 13655 |
| SUB (shifted register) | ADD_SUB_SHIFT | 100000 | 100000 | 0 | 0 | 0 | 101 | 101 | 425.2 s | alu 83578, seq 16422 |
| SUBS (shifted register) | ADD_SUB_SHIFT | 100000 | 100000 | 0 | 0 | 0 | 109 | 109 | 441.2 s | alu 86146, seq 13854 |
| ADD (extended register) | ADD_SUB_EXT | 100000 | 100000 | 0 | 0 | 0 | 112 | 112 | 433.2 s | alu 85010, seq 14990 |
| ADDS (extended register) | ADD_SUB_EXT | 100000 | 100000 | 0 | 0 | 0 | 93 | 93 | 441.8 s | alu 84568, seq 15432 |
| SUB (extended register) | ADD_SUB_EXT | 100000 | 100000 | 0 | 0 | 0 | 89 | 89 | 433.6 s | alu 85095, seq 14905 |
| SUBS (extended register) | ADD_SUB_EXT | 100000 | 100000 | 0 | 0 | 0 | 102 | 102 | 446.5 s | alu 85357, seq 14643 |
| ADC | ADC_SBC | 100000 | 100000 | 0 | 0 | 0 | 101 | 101 | 411.7 s | alu 85577, seq 14423 |
| ADCS | ADC_SBC | 100000 | 100000 | 0 | 0 | 0 | 100 | 100 | 425.0 s | alu 86173, seq 13827 |
| SBC | ADC_SBC | 100000 | 100000 | 0 | 0 | 0 | 113 | 113 | 406.8 s | alu 85964, seq 14036 |
| SBCS | ADC_SBC | 100000 | 100000 | 0 | 0 | 0 | 99 | 99 | 432.0 s | alu 83876, seq 16124 |
| AND (immediate) | LOGICAL_IMM | 100000 | 100000 | 0 | 0 | 0 | 115 | 115 | 337.4 s | logic 85852, seq 14148 |
| ORR (immediate) | LOGICAL_IMM | 100000 | 100000 | 0 | 0 | 0 | 102 | 102 | 339.4 s | logic 85615, seq 14385 |
| EOR (immediate) | LOGICAL_IMM | 100000 | 100000 | 0 | 0 | 0 | 100 | 100 | 337.5 s | logic 86167, seq 13833 |
| ANDS (immediate) | LOGICAL_IMM | 100000 | 100000 | 0 | 0 | 0 | 97 | 97 | 342.8 s | logic 86309, seq 13691 |
| AND (shifted register) | LOGICAL_SHIFT | 100000 | 100000 | 0 | 0 | 0 | 100 | 100 | 352.4 s | logic 85410, seq 14590 |
| BIC (shifted register) | LOGICAL_SHIFT | 100000 | 100000 | 0 | 0 | 0 | 97 | 97 | 355.1 s | logic 85255, seq 14745 |
| ORR (shifted register) | LOGICAL_SHIFT | 100000 | 100000 | 0 | 0 | 0 | 96 | 96 | 353.9 s | logic 85175, seq 14825 |
| ORN (shifted register) | LOGICAL_SHIFT | 100000 | 100000 | 0 | 0 | 0 | 112 | 112 | 355.3 s | logic 85250, seq 14750 |
| EOR (shifted register) | LOGICAL_SHIFT | 100000 | 100000 | 0 | 0 | 0 | 91 | 91 | 352.7 s | logic 85788, seq 14212 |
| EON (shifted register) | LOGICAL_SHIFT | 100000 | 100000 | 0 | 0 | 0 | 81 | 81 | 351.7 s | logic 86490, seq 13510 |
| ANDS (shifted register) | LOGICAL_SHIFT | 100000 | 100000 | 0 | 0 | 0 | 100 | 100 | 362.3 s | logic 84522, seq 15478 |
| BICS (shifted register) | LOGICAL_SHIFT | 100000 | 100000 | 0 | 0 | 0 | 103 | 103 | 362.4 s | logic 84842, seq 15158 |
| MOVN | MOVE_WIDE | 100000 | 100000 | 0 | 0 | 0 | 91 | 91 | 224.6 s | movw 100000 |
| MOVZ | MOVE_WIDE | 100000 | 100000 | 0 | 0 | 0 | 97 | 97 | 222.8 s | movw 100000 |
| MOVK | MOVE_WIDE | 100000 | 100000 | 0 | 0 | 0 | 110 | 110 | 228.0 s | movw 100000 |
| SBFM | BITFIELD | 100000 | 100000 | 0 | 0 | 0 | 105 | 105 | 306.7 s | bitfield 60387, seq 15220, shift 24393 |
| BFM | BITFIELD | 100000 | 100000 | 0 | 0 | 0 | 88 | 88 | 310.0 s | bitfield 85973, seq 14027 |
| UBFM | BITFIELD | 100000 | 100000 | 0 | 0 | 0 | 96 | 96 | 298.8 s | bitfield 46297, seq 14637, shift 39066 |
| EXTR | EXTR | 100000 | 100000 | 0 | 0 | 0 | 95 | 95 | 312.9 s | bitfield 47163, seq 14009, shift 38828 |
| LSLV | SHIFTV | 100000 | 100000 | 0 | 0 | 0 | 83 | 83 | 332.5 s | seq 13458, shift 86542 |
| LSRV | SHIFTV | 100000 | 100000 | 0 | 0 | 0 | 102 | 102 | 331.2 s | seq 13089, shift 86911 |
| ASRV | SHIFTV | 100000 | 100000 | 0 | 0 | 0 | 123 | 123 | 338.3 s | seq 13947, shift 86053 |
| RORV | SHIFTV | 100000 | 100000 | 0 | 0 | 0 | 110 | 110 | 340.0 s | seq 14525, shift 85475 |
| RBIT | RBIT | 100000 | 100000 | 0 | 0 | 0 | 94 | 94 | 314.3 s | bitfield 87236, seq 12764 |
| REV16 | REV | 100000 | 100000 | 0 | 0 | 0 | 113 | 113 | 302.4 s | bitfield 86688, seq 13312 |
| REV32 | REV | 100000 | 100000 | 0 | 0 | 0 | 97 | 97 | 323.6 s | bitfield 84099, seq 15901 |
| REV | REV | 100000 | 100000 | 0 | 0 | 0 | 115 | 115 | 306.9 s | bitfield 85495, seq 14505 |
| CLZ | CLZ | 100000 | 100000 | 0 | 0 | 0 | 107 | 107 | 311.5 s | bitfield 83738, seq 16262 |
| CLS | CLS | 100000 | 100000 | 0 | 0 | 0 | 97 | 97 | 302.6 s | bitfield 87298, seq 12702 |
| UDIV | DIV | 100000 | 100000 | 0 | 0 | 0 | 89 | 89 | 351.3 s | muldiv 85711, seq 14289 |
| SDIV | DIV | 100000 | 100000 | 0 | 0 | 0 | 90 | 90 | 358.2 s | muldiv 85722, seq 14278 |
| MADD | MADD_MSUB | 100000 | 100000 | 0 | 0 | 0 | 115 | 115 | 389.2 s | muldiv 86338, seq 13662 |
| MSUB | MADD_MSUB | 100000 | 100000 | 0 | 0 | 0 | 101 | 101 | 393.4 s | muldiv 85927, seq 14073 |
| SMADDL | MADDL | 100000 | 100000 | 0 | 0 | 0 | 113 | 113 | 378.8 s | muldiv 87442, seq 12558 |
| SMSUBL | MADDL | 100000 | 100000 | 0 | 0 | 0 | 96 | 96 | 387.9 s | muldiv 83382, seq 16618 |
| UMADDL | MADDL | 100000 | 100000 | 0 | 0 | 0 | 111 | 111 | 376.8 s | muldiv 88927, seq 11073 |
| UMSUBL | MADDL | 100000 | 100000 | 0 | 0 | 0 | 88 | 88 | 386.1 s | muldiv 83439, seq 16561 |
| SMULH | MULH | 100000 | 100000 | 0 | 0 | 0 | 99 | 99 | 339.7 s | muldiv 86410, seq 13590 |
| UMULH | MULH | 100000 | 100000 | 0 | 0 | 0 | 101 | 101 | 339.0 s | muldiv 85493, seq 14507 |
| CSEL | CSEL | 100000 | 100000 | 0 | 0 | 0 | 96 | 96 | 287.7 s | cond 85441, seq 14559 |
| CSINC | CSEL | 100000 | 100000 | 0 | 0 | 0 | 106 | 106 | 290.2 s | cond 85585, seq 14415 |
| CSINV | CSEL | 100000 | 100000 | 0 | 0 | 0 | 98 | 98 | 285.8 s | cond 86658, seq 13342 |
| CSNEG | CSEL | 100000 | 100000 | 0 | 0 | 0 | 96 | 96 | 286.9 s | cond 86398, seq 13602 |
| CCMN (register) | CCMP | 100000 | 100000 | 0 | 0 | 0 | 110 | 110 | 268.4 s | cond 86171, seq 13829 |
| CCMN (immediate) | CCMP | 100000 | 100000 | 0 | 0 | 0 | 101 | 101 | 236.7 s | cond 86664, seq 13336 |
| CCMP (register) | CCMP | 100000 | 100000 | 0 | 0 | 0 | 104 | 104 | 272.7 s | cond 85077, seq 14923 |
| CCMP (immediate) | CCMP | 100000 | 100000 | 0 | 0 | 0 | 101 | 101 | 241.0 s | cond 85654, seq 14346 |
| STRB (immediate) | LDST | 100000 | 100000 | 0 | 0 | 0 | 110 | 110 | 2394.9 s | ldst 15961, mmu 70622, mmuldst 13417 |
| STRB (register) | LDST | 100000 | 100000 | 0 | 0 | 0 | 102 | 102 | 2267.3 s | ldst 62335, mmuldst 37665 |
| STURB | LDST | 100000 | 100000 | 0 | 0 | 0 | 102 | 102 | 2339.2 s | ldst 55859, mmuldst 44141 |
| STRH (immediate) | LDST | 100000 | 100000 | 0 | 0 | 0 | 102 | 102 | 2177.7 s | ldst 54659, mmuldst 45341 |
| STRH (register) | LDST | 100000 | 100000 | 0 | 0 | 0 | 96 | 96 | 2390.2 s | ldst 57413, mmuldst 42587 |
| STURH | LDST | 100000 | 100000 | 0 | 0 | 0 | 102 | 102 | 2381.4 s | ldst 54381, mmuldst 45619 |
| STR (immediate) | LDST | 100000 | 100000 | 0 | 0 | 0 | 103 | 103 | 2223.6 s | ldst 16189, mmu 70668, mmuldst 13143 |
| STR (register) | LDST | 100000 | 100000 | 0 | 0 | 0 | 109 | 109 | 2382.2 s | ldst 59623, mmuldst 40377 |
| STUR | LDST | 100000 | 100000 | 0 | 0 | 0 | 119 | 119 | 2321.9 s | ldst 59942, mmuldst 40058 |
| LDRB (immediate) | LDST | 100000 | 100000 | 0 | 0 | 0 | 113 | 113 | 2325.0 s | ldst 16467, mmu 70240, mmuldst 13293 |
| LDRB (register) | LDST | 100000 | 100000 | 0 | 0 | 0 | 104 | 104 | 2211.9 s | ldst 59678, mmuldst 40322 |
| LDURB | LDST | 100000 | 100000 | 0 | 0 | 0 | 105 | 105 | 2220.6 s | ldst 57479, mmuldst 42521 |
| LDRH (immediate) | LDST | 100000 | 100000 | 0 | 0 | 0 | 92 | 92 | 2344.0 s | ldst 16150, mmu 70942, mmuldst 12908 |
| LDRH (register) | LDST | 100000 | 100000 | 0 | 0 | 0 | 116 | 116 | 2288.6 s | ldst 58313, mmuldst 41687 |
| LDURH | LDST | 100000 | 100000 | 0 | 0 | 0 | 94 | 94 | 2258.5 s | ldst 58084, mmuldst 41916 |
| LDR (immediate) | LDST | 100000 | 100000 | 0 | 0 | 0 | 99 | 99 | 2225.2 s | ldst 15877, mmu 71161, mmuldst 12962 |
| LDR (register) | LDST | 100000 | 100000 | 0 | 0 | 0 | 106 | 106 | 2181.8 s | ldst 63144, mmuldst 36856 |
| LDUR | LDST | 100000 | 100000 | 0 | 0 | 0 | 103 | 103 | 2491.3 s | ldst 55539, mmuldst 44461 |
| LDRSB (immediate) | LDST | 100000 | 100000 | 0 | 0 | 0 | 112 | 112 | 2033.4 s | ldst 54550, mmuldst 45450 |
| LDRSB (register) | LDST | 100000 | 100000 | 0 | 0 | 0 | 97 | 97 | 2000.9 s | ldst 60537, mmuldst 39463 |
| LDURSB | LDST | 100000 | 100000 | 0 | 0 | 0 | 99 | 99 | 2120.4 s | ldst 55945, mmuldst 44055 |
| LDRSH (immediate) | LDST | 100000 | 100000 | 0 | 0 | 0 | 93 | 93 | 2035.5 s | ldst 56581, mmuldst 43419 |
| LDRSH (register) | LDST | 100000 | 100000 | 0 | 0 | 0 | 91 | 91 | 2177.6 s | ldst 57951, mmuldst 42049 |
| LDURSH | LDST | 100000 | 100000 | 0 | 0 | 0 | 114 | 114 | 2329.1 s | ldst 51715, mmuldst 48285 |
| LDRSW (immediate) | LDST | 100000 | 100000 | 0 | 0 | 0 | 91 | 91 | 2245.2 s | ldst 54581, mmuldst 45419 |
| LDRSW (register) | LDST | 100000 | 100000 | 0 | 0 | 0 | 109 | 109 | 2535.0 s | ldst 55182, mmuldst 44818 |
| LDURSW | LDST | 100000 | 100000 | 0 | 0 | 0 | 96 | 96 | 2381.2 s | ldst 59611, mmuldst 40389 |
| LDARB | LDST | 100000 | 100000 | 0 | 0 | 0 | 99 | 99 | 2525.8 s | excl 53178, mmuldst 46822 |
| LDARH | LDST | 100000 | 100000 | 0 | 0 | 0 | 96 | 96 | 2488.1 s | excl 52364, mmuldst 47636 |
| LDAR | LDST | 100000 | 100000 | 0 | 0 | 0 | 111 | 111 | 2322.5 s | excl 51347, mmuldst 48653 |
| STLRB | LDST | 100000 | 100000 | 0 | 0 | 0 | 105 | 105 | 2535.3 s | excl 56667, mmuldst 43333 |
| STLRH | LDST | 100000 | 100000 | 0 | 0 | 0 | 100 | 100 | 2519.7 s | excl 53833, mmuldst 46167 |
| STLR | LDST | 100000 | 100000 | 0 | 0 | 0 | 94 | 94 | 2346.7 s | excl 52425, mmuldst 47575 |
| PRFM (immediate) | NOP | 100000 | 100000 | 0 | 0 | 0 | 95 | 95 | 554.0 s | prfm 100000 |
| PRFM (register) | NOP | 100000 | 100000 | 0 | 0 | 0 | 83 | 83 | 601.4 s | prfm 100000 |
| PRFUM | NOP | 100000 | 100000 | 0 | 0 | 0 | 110 | 110 | 558.2 s | prfm 100000 |
| PRFM (literal) | NOP | 100000 | 100000 | 0 | 0 | 0 | 114 | 114 | 799.4 s | literal 49648, prfm 50352 |
| STP | LDST_PAIR | 100000 | 100000 | 0 | 0 | 0 | 88 | 88 | 2121.2 s | ldst 71853, mmuldst 28147 |
| LDP | LDST_PAIR | 100000 | 100000 | 0 | 0 | 0 | 94 | 94 | 1995.4 s | ldst 74176, mmuldst 25824 |
| LDPSW | LDST_PAIR | 100000 | 100000 | 0 | 0 | 0 | 86 | 86 | 2132.2 s | ldst 70433, mmuldst 29567 |
| STNP | LDST_PAIR | 100000 | 100000 | 0 | 0 | 0 | 99 | 99 | 2075.9 s | ldnp 93770, mmuldst 6230 |
| LDNP | LDST_PAIR | 100000 | 100000 | 0 | 0 | 0 | 99 | 99 | 1890.2 s | ldnp 93874, mmuldst 6126 |
| LDR (literal) | LDR_LIT | 100000 | 100000 | 0 | 0 | 0 | 100 | 100 | 2694.2 s | literal 100000 |
| LDRSW (literal) | LDR_LIT | 100000 | 100000 | 0 | 0 | 0 | 94 | 94 | 1726.5 s | literal 100000 |
| LDXRB | LDXR | 100000 | 100000 | 0 | 0 | 0 | 120 | 120 | 2176.7 s | excl 66867, mmuldst 33133 |
| LDXRH | LDXR | 100000 | 100000 | 0 | 0 | 0 | 108 | 108 | 2045.3 s | excl 68993, mmuldst 31007 |
| LDXR | LDXR | 100000 | 100000 | 0 | 0 | 0 | 106 | 106 | 2151.1 s | excl 69022, mmuldst 30978 |
| LDAXRB | LDXR | 100000 | 100000 | 0 | 0 | 0 | 108 | 108 | 2114.5 s | excl 67889, mmuldst 32111 |
| LDAXRH | LDXR | 100000 | 100000 | 0 | 0 | 0 | 81 | 81 | 2115.4 s | excl 67845, mmuldst 32155 |
| LDAXR | LDXR | 100000 | 100000 | 0 | 0 | 0 | 97 | 97 | 2141.4 s | excl 69668, mmuldst 30332 |
| STXRB | STXR | 100000 | 100000 | 0 | 0 | 0 | 90 | 90 | 2145.1 s | excl 83923, mmuldst 16077 |
| STXRH | STXR | 100000 | 100000 | 0 | 0 | 0 | 102 | 102 | 2084.7 s | excl 85715, mmuldst 14285 |
| STXR | STXR | 100000 | 100000 | 0 | 0 | 0 | 93 | 93 | 2132.0 s | excl 85400, mmuldst 14600 |
| STLXRB | STXR | 100000 | 100000 | 0 | 0 | 0 | 105 | 105 | 2096.9 s | excl 88740, mmuldst 11260 |
| STLXRH | STXR | 100000 | 100000 | 0 | 0 | 0 | 101 | 101 | 2095.1 s | excl 88120, mmuldst 11880 |
| STLXR | STXR | 100000 | 100000 | 0 | 0 | 0 | 91 | 91 | 2130.8 s | excl 88525, mmuldst 11475 |
| B | B | 100000 | 100000 | 0 | 0 | 0 | 94 | 94 | 1591.3 s | branch 100000 |
| BL | B | 100000 | 100000 | 0 | 0 | 0 | 92 | 92 | 1644.5 s | branch 100000 |
| B.cond | B_COND | 100000 | 100000 | 0 | 0 | 0 | 95 | 95 | 1410.5 s | branch 100000 |
| BR | BRANCH_REG | 100000 | 100000 | 0 | 0 | 0 | 114 | 114 | 2242.2 s | branch 36821, mmu 63179 |
| BLR | BRANCH_REG | 100000 | 100000 | 0 | 0 | 0 | 109 | 109 | 1648.3 s | branch 100000 |
| RET | BRANCH_REG | 100000 | 100000 | 0 | 0 | 0 | 103 | 103 | 1597.5 s | branch 100000 |
| CBZ | CBZ | 100000 | 100000 | 0 | 0 | 0 | 116 | 116 | 1352.8 s | branch 100000 |
| CBNZ | CBZ | 100000 | 100000 | 0 | 0 | 0 | 101 | 101 | 1407.0 s | branch 100000 |
| TBZ | TBZ | 100000 | 100000 | 0 | 0 | 0 | 96 | 96 | 1492.1 s | branch 100000 |
| TBNZ | TBZ | 100000 | 100000 | 0 | 0 | 0 | 96 | 96 | 1294.1 s | branch 100000 |
| ADR | ADR | 100000 | 100000 | 0 | 0 | 0 | 94 | 94 | 407.7 s | adr 100000 |
| ADRP | ADR | 100000 | 100000 | 0 | 0 | 0 | 102 | 102 | 408.5 s | adr 100000 |
| HINT | NOP | 100000 | 100000 | 0 | 0 | 0 | 97 | 97 | 365.5 s | hint 100000 |
| WFE | WFX | 100000 | 100000 | 0 | 0 | 0 | 102 | 102 | 423.5 s | hint 100000 |
| WFI | WFX | 100000 | 100000 | 0 | 0 | 0 | 102 | 102 | 469.9 s | hint 100000 |
| DSB | NOP | 100000 | 100000 | 0 | 0 | 0 | 103 | 103 | 502.0 s | barrier 100000 |
| DMB | NOP | 100000 | 100000 | 0 | 0 | 0 | 88 | 88 | 506.0 s | barrier 100000 |
| ISB | NOP | 100000 | 100000 | 0 | 0 | 0 | 107 | 107 | 508.5 s | barrier 100000 |
| DC | NOP | 100000 | 100000 | 0 | 0 | 0 | 105 | 105 | 447.1 s | cache 100000 |
| IC | NOP | 100000 | 100000 | 0 | 0 | 0 | 94 | 94 | 477.3 s | cache 100000 |
| CLREX | CLREX | 100000 | 100000 | 0 | 0 | 0 | 101 | 101 | 499.7 s | barrier 100000 |
| MRS | MRS | 100000 | 100000 | 0 | 0 | 0 | 106 | 106 | 735.8 s | exc 4030, sysreg 37997, sysreg2 57973 |
| MSR (register) | MSR_REG | 100000 | 100000 | 0 | 0 | 0 | 92 | 92 | 570.1 s | sysreg 82682, sysreg2 17318 |
| MSR (immediate) | MSR_IMM | 100000 | 100000 | 0 | 0 | 0 | 101 | 101 | 608.3 s | sysreg 47232, sysreg2 52768 |
| SVC | SVC | 100000 | 100000 | 0 | 0 | 0 | 96 | 96 | 589.0 s | exc 100000 |
| BRK | BRK | 100000 | 100000 | 0 | 0 | 0 | 105 | 105 | 609.3 s | exc 100000 |
| ERET | ERET | 100000 | 100000 | 0 | 0 | 0 | 95 | 95 | 581.3 s | exc 100000 |
| TLBI | TLBI | 100000 | 100000 | 0 | 0 | 0 | 99 | 99 | 433.2 s | tlbi 100000 |
| UNDEFINED | UNDEFINED | 100000 | 100000 | 0 | 0 | 0 | 101 | 101 | 510.4 s | cache 7496, exc 12042, undef 80462 |
| STP (SIMD&FP) | FpPair | 100000 | 100000 | 0 | 0 | 0 | 93 | 93 | 2692.6 s | fppair 100000 |
| LDP (SIMD&FP) | FpPair | 100000 | 100000 | 0 | 0 | 0 | 103 | 103 | 1565.9 s | fppair 100000 |

### 10.5 The second SIMD&FP extension

`irq_dispatch`'s vectorized copy (pt-os's `wake_expired`) uses three
SIMD&FP forms the model decoded as `UNDEFINED`. The second extension of
`Arm64/FpExt.lean` (`decodeSimd`, `execSimd`) adds them, with three
neighbours that cost nothing more to validate: `LDR`/`STR Qt, [Xn|SP,
#imm]` (128-bit, unsigned offset), `DUP Dd, Vn.D[i]`, and `STP`/`LDP Dt1,
Dt2` with post-index and pre-index. Five opcodes join the inventory:
`LDR (immediate, SIMD&FP)`, `STR (immediate, SIMD&FP)`, `DUP (element)`,
and `STP`/`LDP (SIMD&FP, pre/post-index)`, separate from the signed-offset
pairs because their decoder constructor differs (`SimdOp.dpairWb`, not
`FpPair`). The extension is conservative: every word `decodeSimd` accepts
is `UNDEFINED` in the core model (`decodeSimd_undefined`), `xstep` tries
it only on words `decodeFpPair` rejects, and `xstep_conservative` covers
both extensions.

Each form is a class of its own (`simdq`, `simddup`, `fppost`, `fppre`,
`arm64/src/simd.rs`), so a run of one class counts the executions of that
form exactly. The run, seed 1, `--per-opcode 10000`, QEMU 11.1.3
(`-cpu cortex-a53`), in two invocations (`--class simdq --class simddup
--class fppost`, then `--class fppre`, since the pre- and post-index pairs
are the same opcodes):

* **70,000 vectors, 10,000 for each of the seven forms (`LDR Q`, `STR Q`,
  `DUP`, post-index `STP D` and `LDP D`, pre-index `STP D` and `LDP D`),
  all agree with the model.** No mismatches, no evaluation errors, no
  harness errors.
* 107 vectors were also reduced by the kernel, with the same verdict, and
  their 107 negative controls were all rejected.
* The Lean decoder agreed with the classifier on every word executed
  (67,241 decodings).

| opcode | decoder | vectors | agree | mismatch | error | harness | kernel checks | controls | eval time | classes |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| STP (SIMD&FP, pre/post-index) | SimdOp.dpairWb | 20000 | 20000 | 0 | 0 | 0 | 23 | 23 | 360.9 s | fppost 10000, fppre 10000 |
| LDP (SIMD&FP, pre/post-index) | SimdOp.dpairWb | 20000 | 20000 | 0 | 0 | 0 | 19 | 19 | 244.8 s | fppost 10000, fppre 10000 |
| LDR (immediate, SIMD&FP) | SimdOp.ldstQ | 10000 | 10000 | 0 | 0 | 0 | 12 | 12 | 120.4 s | simdq 10000 |
| STR (immediate, SIMD&FP) | SimdOp.ldstQ | 10000 | 10000 | 0 | 0 | 0 | 10 | 10 | 184.5 s | simdq 10000 |
| DUP (element) | SimdOp.dupD | 10000 | 10000 | 0 | 0 | 0 | 10 | 10 | 80.1 s | simddup 10000 |

The checked-in samples (`arm64/vectors/{simdq,simddup,fppost,fppre}.vec`,
1,000 vectors each) are checked by `decide` in
`tactic/tests/arm64_model.rs` like the other classes.

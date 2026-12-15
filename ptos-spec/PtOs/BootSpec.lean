/-!
# The boot path of pt-os: what is assumed at entry

The boot core enters `_start` (`src/arch/boot.rs:32`) with the ELF loaded
(QEMU's `-kernel`, or the Pi firmware), and runs the table-building code
(`boot.rs:63-103`) and `__pt_cpu_setup` (`boot.rs:205-238`) with the MMU
off. `BootPre s0` is all that is assumed of the entry state `s0`:

* the PC at `_start`, EL1h (`SPSel = 1`), `PSTATE.IL = 0`;
* the MMU off (`SCTLR_EL1.M = 0`); nothing else of `SCTLR_EL1` matters;
* `MPIDR_EL1.Aff0 = 0`: this is the boot core;
* the loaded image: the words of `_start`, `__pt_el_to_el1` and
  `__pt_cpu_setup` (with its literal pool) and the initial contents of
  `BOOT_L1` and `BOOT_L2`, as extracted from the pinned ELF
  (`PtOs/Generated/Pt{Start,ElToEl1,CpuSetup,BootL1,BootL2}.lean`).

Entering at EL1 is what QEMU's `virt` machine does with `-kernel` (no
EL2/EL3 there); entering at EL2 or EL3 runs `__pt_el_to_el1`'s `eret`
paths, which the model (EL0 and EL1 only) does not have.

The addresses below are the pinned ELF's: the code computes each of them
(`adr`/`adrp`, `ldr =`), so the proofs check them against the words.
-/

import PtOs.BootSym
import PtOs.Generated.PtStart
import PtOs.Generated.PtElToEl1
import PtOs.Generated.PtCpuSetup
import PtOs.Generated.PtBootL1
import PtOs.Generated.PtBootL2

namespace PtOs.Boot

open Arm64

/-! ## The image's addresses -/

/-- `_start` = `__kernel_start` (`qemu_virt.ld`: the image starts with
`.text.boot`). -/
def KSTART : Nat := 0x40080000
/-- `__pt_el_to_el1`. -/
def EL1FN : Nat := 0x40080134
/-- `__pt_cpu_setup`. -/
def SETUP : Nat := 0x400801e0
/-- `__pt_vectors`. -/
def VECTORS : Nat := 0x40080800
/-- `__text_end`. -/
def TEXT_END : Nat := 0x400ab000
/-- `__pt_boot_dtb`. -/
def DTB : Nat := 0x40117000
/-- `BOOT_L1`, `BOOT_L2`, `BOOT_L3`. -/
def L1A : Nat := 0x40118000
def L2A : Nat := 0x40119000
def L3A : Nat := 0x4011a000
/-- `__bss_start`, `__bss_end`. -/
def BSS0 : Nat := 0x4011c000
def BSS1 : Nat := 0x40130260
/-- `__boot_stacks_top`. -/
def STACK : Nat := 0x40171000
/-- `boot_primary`. -/
def PRIMARY : Nat := 0x4008e770

/-! ## The loaded image -/

/-- 64-bit entries `ds` stored little-endian from `addr` on. -/
def tableAt (mem : BitVec 64 → BitVec 8) (addr : BitVec 64) : List (BitVec 64) → Prop
  | [] => True
  | d :: ds => readLE mem addr 8 = d.toNat ∧ tableAt mem (addr + 8) ds

structure BootPre (s0 : State) : Prop where
  pc : s0.PC = BitVec.ofNat 64 KSTART
  el : s0.PSTATE.EL = .EL1
  spsel : s0.PSTATE.SPSel = true
  il : s0.PSTATE.IL = false
  mmu : bit s0.sys.SCTLR_EL1 0 = false
  core0 : s0.sys.MPIDR_EL1 &&& 0xff = 0
  start : codeAt s0.mem ptStartAddr ptStartCode
  el1 : codeAt s0.mem ptElToEl1Addr ptElToEl1Code
  setup : codeAt s0.mem ptCpuSetupAddr ptCpuSetupCode
  l1 : tableAt s0.mem ptBootL1Addr ptBootL1Data
  l2 : tableAt s0.mem ptBootL2Addr ptBootL2Data

/-! ## Code words -/

def inC (A len pc : Nat) : Bool := decide (A ≤ pc) && decide (pc < A + 4 * len) && pc % 4 == 0

/-- The word the image holds at `pc`, if `pc` is in one of the three code
regions. -/
def codeWord (pc : Nat) : Option (BitVec 32) :=
  match inC KSTART 65 pc, inC EL1FN 43 pc, inC SETUP 42 pc with
  | true, _, _ => .some (wordAt ptStartCode ((pc - KSTART) / 4))
  | false, true, _ => .some (wordAt ptElToEl1Code ((pc - EL1FN) / 4))
  | false, false, true => .some (wordAt ptCpuSetupCode ((pc - SETUP) / 4))
  | false, false, false => .none

theorem band_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · cases h
  · exact ⟨rfl, h⟩

theorem inC_spec {A len pc : Nat} (h : inC A len pc = true) : A ≤ pc ∧ pc < A + 4 * len ∧ pc % 4 = 0 := by
  obtain ⟨h12, h3⟩ := band_true h
  obtain ⟨h1, h2⟩ := band_true h12
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, Nat.eq_of_beq_eq_true _ _ h3⟩

/-- A word of a code region, read from memory. -/
theorem code_read {mem : BitVec 64 → BitVec 8} {A : Nat} {ws : List (BitVec 32)} (hc : codeAt mem (BitVec.ofNat 64 A) ws)
    {len pc : Nat} (hlen : ws.length = len) (hA : A % 4 = 0) (h : inC A len pc = true) :
    readLE mem (BitVec.ofNat 64 pc) 4 = (wordAt ws ((pc - A) / 4)).toNat := by
  obtain ⟨h1, h2, h3⟩ := inC_spec h
  have e : pc = A + 4 * ((pc - A) / 4) := by omega
  have hk : (pc - A) / 4 < ws.length := by omega
  have r := codeAt_wordAt mem ws A hc ((pc - A) / 4) hk
  rw [← e] at r
  exact r

/-- Everything the fetch of a code word needs from the image. -/
theorem code_word {s0 : State} (h : BootPre s0) {pc : Nat} {w : BitVec 32} (hw : codeWord pc = .some w) :
    readLE s0.mem (BitVec.ofNat 64 pc) 4 = w.toNat ∧ pc % 4 = 0 ∧ KSTART ≤ pc ∧ pc + 4 ≤ SETUP + 4 * 42 := by
  unfold codeWord at hw
  cases c1 : inC KSTART 65 pc
  · cases c2 : inC EL1FN 43 pc
    · cases c3 : inC SETUP 42 pc
      · rw [c1, c2, c3] at hw
        cases hw
      · rw [c1, c2, c3] at hw
        cases hw
        obtain ⟨a, b, c⟩ := inC_spec c3
        exact ⟨code_read h.setup rfl rfl c3, c, by unfold KSTART; unfold SETUP at a; omega,
          by unfold SETUP at b; unfold SETUP; omega⟩
    · rw [c1, c2] at hw
      cases hw
      obtain ⟨a, b, c⟩ := inC_spec c2
      exact ⟨code_read h.el1 rfl rfl c2, c, by unfold KSTART; unfold EL1FN at a; omega,
        by unfold SETUP; unfold EL1FN at b; omega⟩
  · rw [c1] at hw
    cases hw
    obtain ⟨a, b, c⟩ := inC_spec c1
    exact ⟨code_read h.start rfl rfl c1, c, a, by unfold SETUP; unfold KSTART at b; omega⟩

/-! ## Memory written by the boot code -/

/-- The bytes the boot code writes, `__pt_boot_dtb` to `__boot_stacks_top`
(`.data` and `.bss`): none of the code. -/
def Wb (y : Nat) : Prop := DTB ≤ y ∧ y < STACK

theorem mmu_off {s0 : State} (h : BootPre s0) {l : List (Nat × BitVec 64)} (hl : noSctlr l = true) :
    bit (applySys l s0.sys).SCTLR_EL1 0 = false := by
  rw [applySys_sctlr _ l hl]
  exact h.mmu

/-- A fetch with the MMU off from a memory that differs from the image
only in `Wb`. -/
theorem fetchOff {s0 : State} (h : BootPre s0) {p : Pt} {m : BitVec 64 → BitVec 8} (hag : Agree m s0.mem Wb)
    (hM : bit (applySys p.sysw s0.sys).SCTLR_EL1 0 = false) {N : Nat} (hN : p.pc = N) {w : BitVec 32}
    (hw : codeWord N = .some w) : Fetch s0 p m w := by
  rw [← hN] at hw
  obtain ⟨hr, hal, hlo, hhi⟩ := code_word h hw
  have hlt : p.pc < 2 ^ 48 := by unfold SETUP at hhi; omega
  refine ⟨?_, hal, by omega, idT_off .FETCH hM hlt⟩
  rw [readLE_of_agree hag p.pc 4 (by omega) (fun y h1 h2 hy => by
    unfold Wb DTB at hy
    unfold SETUP at hhi
    omega)]
  exact hr

/-- A doubleword of `__pt_cpu_setup`'s literal pool, from a memory that
differs from the image only in `Wb`. -/
theorem lit_read {s0 : State} (h : BootPre s0) {m : BitVec 64 → BitVec 8} (hag : Agree m s0.mem Wb) (k : Nat)
    {A : Nat} (hA : SETUP + 4 * k = A) (hk : k + 1 < 42) :
    readLE m (BitVec.ofNat 64 A) 8 = (wordAt ptCpuSetupCode k).toNat + 2 ^ 32 * (wordAt ptCpuSetupCode (k + 1)).toNat := by
  unfold SETUP at hA
  have e := readLE_add m 4 4 A
  rw [e, readLE_of_agree hag A 4 (by omega) (fun y h1 h2 hy => by unfold Wb DTB at hy; omega),
    readLE_of_agree hag (A + 4) 4 (by omega) (fun y h1 h2 hy => by unfold Wb DTB at hy; omega)]
  have r1 := codeAt_wordAt s0.mem ptCpuSetupCode 0x400801e0 h.setup k (by show k < 42; omega)
  have r2 := codeAt_wordAt s0.mem ptCpuSetupCode 0x400801e0 h.setup (k + 1) (by show k + 1 < 42; omega)
  have e1 : 0x400801e0 + 4 * k = A := hA
  have e2 : 0x400801e0 + 4 * (k + 1) = A + 4 := by omega
  rw [e1] at r1
  rw [e2] at r2
  rw [r1, r2]

end PtOs.Boot

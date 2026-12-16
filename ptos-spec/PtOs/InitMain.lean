/-!
# From reset to `Mmu.Rel`: the assembly boot path, then the Rust one

`PtOs.Boot.boot_correct` runs the boot core from reset (`BootPre`) to the
call of `boot_primary` on the machine code (`BootPost`).
`PtOs.InitRust.boot_primary_spec` runs the Rust code from there to its
call of `kernel_main` on the translation. This file joins the two:

* `memOf`: the translation's memory read off the machine's
  (`armMem (memOf m) = m`), so the Rust code starts on the machine's
  memory.
* `heap_not_protected`, `heap_not_pool`: the heap region
  `__heap_start..__heap_end` (the only memory of the translation the Rust
  code writes, through the heap's `init`) contains no frame of the boot
  tables, no other protected frame of `σBoot`, and no frame of the pool
  `frame::init` sets up: it lies inside the kernel image, after the boot
  stacks and before `__kernel_end`.
* `init_rel`: from `BootPost`, the machine after the Rust code (its
  logged instructions run on the machine, its memory the translation's)
  is reached by `Steps` of the isolation model, with `TTBR0_EL1`,
  `TCR_EL1`, `SCTLR_EL1` and `VBAR_EL1` unchanged, and is in `Mmu.Rel`
  with `σBoot` and the allocators' states at `kernel_main` (`mmuOf`: the
  ASID allocator in its initial state, the frame allocator as
  `frame::init` left it).
* `reset_to_rel`: the whole path, from `BootPre`.
-/

import PtOs.InitRust
import PtOs.BootMain

namespace PtOs.InitRust

open Arm64
open PtOs.MmuBits
open PtOs.Boot

/-! ## The machine's memory as the translation's -/

/-- The translation's memory (bytes by address) read off the machine's. -/
def memOf (m : BitVec 64 → BitVec 8) : Rust.Mem := fun n => UInt8.ofNat (m (BitVec.ofNat 64 n)).toNat

theorem armMem_memOf (m : BitVec 64 → BitVec 8) : armMem (memOf m) = m := by
  funext x
  show BitVec.ofNat 8 (UInt8.ofNat (m (BitVec.ofNat 64 x.toNat)).toNat).toNat = m x
  rw [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (m (BitVec.ofNat 64 x.toNat)).isLt, BitVec.ofNat_toNat, BitVec.ofNat_toNat]

/-! ## The heap region -/

/-- **The heap region holds no protected frame**: the boot tables are at
frames `0x40118`-`0x4011a` (`.data`), the heap from `0x40171` on, and
`σBoot` has no other table. -/
theorem heap_not_protected {x : Nat} (h : InHeap x) : ¬Protected σBoot (x / 4096) := by
  intro hp
  have h1 : 0x40171 ≤ x / 4096 := by unfold InHeap at h; omega
  rcases hp with e | e | e | e
  · have e1 : σBoot.K.l1f = 0x40118 := rfl
    omega
  · have e1 : σBoot.K.l2f = 0x40119 := rfl
    omega
  · have e1 : σBoot.K.l3f = 0x4011a := rfl
    omega
  · have e' : (if 0x40080 ≤ x / 4096 ∧ x / 4096 < 0x44171 then Owner.kernel else Owner.free).isTable = true := e
    by_cases c : 0x40080 ≤ x / 4096 ∧ x / 4096 < 0x44171
    · rw [if_pos c] at e'
      cases e'
    · rw [if_neg c] at e'
      cases e'

/-- **The heap region holds no frame of the pool** `frame::init` sets up:
the pool starts at `__kernel_end`, where the heap ends. -/
theorem heap_not_pool {fc : Frame.Ctx} (hc : Frame.CtxOk fc) {kr kt : UInt64 × UInt64} {re : UInt64} {fs fs' : Frame.St}
    (hk : kr.2.toNat = 0x44171000) (ht : kt.2.toNat < 2 ^ 48) (h : Frame.init fc kr kt re fs = .ok ((), fs'))
    {x b : Nat} (hx : InHeap x) (hb : Frame.InPool fs'.POOL b) : x / 4096 ≠ b / 4096 := by
  have hs := init_start hc (by rw [hk]; decide) ht h
  have := hb.2.1
  unfold InHeap at hx
  omega

/-! ## Instructions -/

theorem steps_one {σ σ' : Sys} {s s' : State} (h : KStep σ s σ' s') : Steps σ s σ' s' :=
  Steps.step h (Steps.refl σ' s')

/-- An instruction other than a TTBR0 write is a run of `Steps` that
keeps the abstract state. -/
theorem insn_steps (σ : Sys) (s : State) : ∀ (i : Rust.Arm.Insn), NoTtbr i → Steps σ s σ (i.exec s)
  | .msrTtbr0 _, h => h.elim
  | .dsbIshst, _ => Steps.refl σ s
  | .dsbIsh, _ => Steps.refl σ s
  | .isb, _ => Steps.refl σ s
  | .tlbiVae1is x, _ => steps_one (KStep.tlbiAny .VAE1 (Rust.Arm.bv x))
  | .tlbiAside1is x, _ => steps_one (KStep.tlbiAny .ASIDE1 (Rust.Arm.bv x))
  | .tlbiVmalle1is, _ => steps_one (KStep.tlbiAny .VMALLE1 0)
  | .dcCvau _, _ => Steps.refl σ s
  | .icIalluis, _ => Steps.refl σ s
  | .daifSet _, _ => steps_one (KStep.other rfl rfl rfl rfl (fun _ _ => rfl))
  | .daifClr _, _ => steps_one (KStep.other rfl rfl rfl rfl (fun _ _ => rfl))
  | .msrDaif _, _ => steps_one (KStep.other rfl rfl rfl rfl (fun _ _ => rfl))
  | .msrCntpCval _, _ => steps_one (KStep.other rfl rfl rfl rfl (fun _ _ => rfl))
  | .msrCntpCtl _, _ => steps_one (KStep.other rfl rfl rfl rfl (fun _ _ => rfl))
  | .msrTpidr _, _ => steps_one (KStep.other rfl rfl rfl rfl (fun _ _ => rfl))

theorem run_steps (σ : Sys) : ∀ (ins : List Rust.Arm.Insn) (s : State), AllNoTtbr ins → Steps σ s σ (Rust.Arm.run ins s)
  | [], s, _ => Steps.refl σ s
  | i :: is, s, h => Mmu.steps_trans (insn_steps σ s i h.1) (run_steps σ is (i.exec s) h.2)

/-- The translation registers and the vector base unchanged. -/
structure Same (s s' : State) : Prop where
  ttbr : s'.sys.TTBR0_EL1 = s.sys.TTBR0_EL1
  tcr : s'.sys.TCR_EL1 = s.sys.TCR_EL1
  sctlr : s'.sys.SCTLR_EL1 = s.sys.SCTLR_EL1
  vbar : s'.sys.VBAR_EL1 = s.sys.VBAR_EL1

theorem insn_same (s : State) : ∀ (i : Rust.Arm.Insn), NoTtbr i → Same s (i.exec s)
  | .msrTtbr0 _, h => h.elim
  | .dsbIshst, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .dsbIsh, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .isb, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .tlbiVae1is _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .tlbiAside1is _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .tlbiVmalle1is, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .dcCvau _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .icIalluis, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .daifSet _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .daifClr _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .msrDaif _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .msrCntpCval _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .msrCntpCtl _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .msrTpidr _, _ => ⟨rfl, rfl, rfl, rfl⟩

theorem run_same : ∀ (ins : List Rust.Arm.Insn) (s : State), AllNoTtbr ins → Same s (Rust.Arm.run ins s)
  | [], _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | i :: is, s, h => by
    have a := insn_same s i h.1
    have b := run_same is (i.exec s) h.2
    exact ⟨b.ttbr.trans a.ttbr, b.tcr.trans a.tcr, b.sctlr.trans a.sctlr, b.vbar.trans a.vbar⟩

theorem insn_mem (s : State) (i : Rust.Arm.Insn) : (i.exec s).mem = s.mem := by
  cases i <;> rfl

theorem run_mem : ∀ (ins : List Rust.Arm.Insn) (s : State), (Rust.Arm.run ins s).mem = s.mem
  | [], _ => rfl
  | i :: is, s => (run_mem is (i.exec s)).trans (insn_mem s i)

/-! ## The Rust boot path on the machine -/

/-- The state of `PtOs.Generated.Mmu` at `kernel_main`: the ASID
allocator in its initial state (no code before touches `ASIDS`, private
to `mmu.rs`), the frame allocator, memory and instruction log of the
boot path's. -/
def mmuOf (cm : Mmu.Ctx) (st : S) : Mmu.St :=
  { ASIDS := Mmu.ASIDS.init cm, POOL := st.POOL, mem := st.mem, asm := st.asm }

/-- **The Rust boot path keeps the isolation invariant and establishes
`Mmu.Rel`.** From the state `boot_primary` is entered in (`BootPost`),
with the translation starting on the machine's memory and an empty
instruction log, the Rust code reaches `kernel_main` on a state `st1`
(for every device input, whatever the initial values of the `static`s
it sets), and the machine after it (`Mmu.after`: its instructions run,
its memory the translation's):

* is reached from `s` by `Steps` of the isolation model with `σBoot`
  (no page-table frame or other protected frame written: the only
  memory written is the heap region's, `heap_not_protected`);
* has `TTBR0_EL1`, `TCR_EL1`, `SCTLR_EL1` and `VBAR_EL1` as at
  `boot_primary` (the kernel's tables, `__pt_vectors`);
* is in `Mmu.Rel` with `σBoot`, the ASID allocator in its initial state
  and the frame allocator as `frame::init` left it. -/
theorem init_rel {s0 s : State} (hp : BootPost s0 s) {c : Init.Ctx} {cm : Mmu.Ctx} {kr kt : UInt64 × UInt64}
    {re : UInt64} (hl : Link c kr kt re) (hcm : cm.frame = c.frame) (hb1 : cm.BOOT_L1.toNat = L1A)
    {pcb : UInt8 → S → Rust.Out (Unit × S)} {hi pbi : S → Rust.Out (Unit × S)} {iit : UInt64 → S → Rust.Out (Unit × S)}
    (hpcb : ∀ b, Calls NoMem (pcb b)) (hhi : Calls InHeap hi) (hpbi : Calls NoMem pbi) (hiit : ∀ p, Calls NoMem (iit p))
    (st : S) (hm : st.mem = memOf s.mem) (ha : st.asm = []) :
    ∃ st1, (∀ km, Init.boot_primary c pcb hi pbi iit km kr kt re (UInt64.ofNat (s.rX 0).toNat) st = km st1) ∧
      Steps σBoot s σBoot (Mmu.after st1.asm s (mmuOf cm st1)) ∧
      Mmu.Rel cm σBoot (mmuOf cm st1) (Mmu.after st1.asm s (mmuOf cm st1)) ∧
      Same s (Mmu.after st1.asm s (mmuOf cm st1)) ∧
      ∃ acc, st1.dev.log = st.dev.log ++ acc ∧ AllDev acc := by
  obtain ⟨st1, heq, hk, fs, fs', e, hpool⟩ := boot_primary_spec hl hpcb hhi hpbi hiit (UInt64.ofNat (s.rX 0).toNat) st
  obtain ⟨ins, hins, hn⟩ := hk.log
  rw [ha, List.nil_append] at hins
  rw [← hins] at hn
  have hsm : s.mem = armMem st.mem := by rw [hm, armMem_memOf]
  have hsame := run_same st1.asm s hn
  have hprot : ∀ x : BitVec 64, Protected σBoot (x.toNat / 4096) →
      (Mmu.after st1.asm s (mmuOf cm st1)).mem x = (Rust.Arm.run st1.asm s).mem x := by
    intro x hx
    rw [run_mem, hsm]
    show BitVec.ofNat 8 (st1.mem x.toNat).toNat = BitVec.ofNat 8 (st.mem x.toNat).toNat
    rw [hk.mem x.toNat (fun h => heap_not_protected h hx)]
  have hsteps : Steps σBoot s σBoot (Mmu.after st1.asm s (mmuOf cm st1)) :=
    Mmu.steps_trans (run_steps σBoot st1.asm s hn) (steps_one (KStep.other rfl rfl rfl rfl hprot))
  have hg := steps_good (boot_good hp) hsteps
  have hfc := link_frame_ok hl
  have hk0 : 0 < kr.2.toNat := by rw [hl.kend]; decide
  have hk48 : kr.2.toNat < 2 ^ 48 := by rw [hl.kend]; decide
  have ht48 : kt.2.toNat < 2 ^ 48 := by rw [hl.tend]; decide
  have hinv := (Frame.init_inv hfc hk0 hk48 ht48 e).1
  have hp' : Frame.PoolInv cm.frame (mmuOf cm st1).POOL := by
    show Frame.PoolInv cm.frame st1.POOL
    rw [hcm, hpool]
    exact hinv
  have hpool' : ∀ b, Frame.InPool (mmuOf cm st1).POOL b → σBoot.owner (b / 4096) = .free := by
    intro b hb
    have hb' : Frame.InPool fs'.POOL b := by rw [← hpool]; exact hb
    exact boot_pool hfc hl.kend ht48 e b hb'
  refine ⟨st1, heq, hsteps, boot_rel hg rfl rfl hp' hpool' hb1, ⟨?_, ?_, ?_, ?_⟩, hk.dev⟩
  · exact hsame.ttbr
  · exact hsame.tcr
  · exact hsame.sctlr
  · exact hsame.vbar

/-- **From reset to `Mmu.Rel`.** From any entry state the loader can
produce (`BootPre`), the boot core runs the assembly boot path to the call
of `boot_primary` (`boot_correct`, on the machine code), and from there,
for every way the Rust code's translation can start on that machine state
(its memory, an empty instruction log; any device input), the Rust code
reaches `kernel_main` on a state that, with the machine after it, is in
`Mmu.Rel` for `σBoot` (the kernel image owned by the kernel, no address
space), reached by `Steps` of the isolation model, with the translation
registers and the vector base as the assembly code set them.

The hypotheses besides `BootPre`: the link-time and board facts (`Link`,
`hcm`, `hb1`: symbols of the pinned ELF and `virt.rs` constants), and
what the untranslated calls of the Rust path do (`Calls`: the boot
breadcrumbs and the idle thread write no memory of the translation, the
heap's `init` only the heap region). -/
theorem reset_to_rel {s0 : State} (h : BootPre s0) {c : Init.Ctx} {cm : Mmu.Ctx} {kr kt : UInt64 × UInt64}
    {re : UInt64} (hl : Link c kr kt re) (hcm : cm.frame = c.frame) (hb1 : cm.BOOT_L1.toNat = L1A)
    {pcb : UInt8 → S → Rust.Out (Unit × S)} {hi pbi : S → Rust.Out (Unit × S)} {iit : UInt64 → S → Rust.Out (Unit × S)}
    (hpcb : ∀ b, Calls NoMem (pcb b)) (hhi : Calls InHeap hi) (hpbi : Calls NoMem pbi) (hiit : ∀ p, Calls NoMem (iit p)) :
    ∃ n s, run n s0 = .normal s ∧ BootPost s0 s ∧
      ∀ st : S, st.mem = memOf s.mem → st.asm = [] →
        ∃ st1, (∀ km, Init.boot_primary c pcb hi pbi iit km kr kt re (UInt64.ofNat (s.rX 0).toNat) st = km st1) ∧
          Steps σBoot s σBoot (Mmu.after st1.asm s (mmuOf cm st1)) ∧
          Mmu.Rel cm σBoot (mmuOf cm st1) (Mmu.after st1.asm s (mmuOf cm st1)) ∧
          Same s (Mmu.after st1.asm s (mmuOf cm st1)) := by
  obtain ⟨n, s, r, hp⟩ := boot_correct h
  refine ⟨n, s, r, hp, fun st hm ha => ?_⟩
  obtain ⟨st1, h1, h2, h3, h4, _⟩ := init_rel hp hl hcm hb1 hpcb hhi hpbi hiit st hm ha
  exact ⟨st1, h1, h2, h3, h4⟩

/-! ## The pinned ELF's contexts -/

/-- The translation's context for the pinned `virt` ELF: `MAX_CPUS = 4`,
the board's frame-allocator constants; `PERCPU`'s element addresses (the
`static` is at `0x4011b1b0`) are left as a parameter: nothing here
depends on them. -/
def initElf (ov : Rust.Overflow) (percpu : Rust.Arr UInt64) : Init.Ctx :=
  { ov := ov, MAX_CPUS := 4, PERCPU := percpu, frame := Frame.Ctx.virt ov }

/-- `PtOs.Generated.Mmu`'s context for the pinned ELF: the boot tables'
symbols (`BOOT_L1 = 0x40118000`, ...); `CTR_EL0` is a parameter. -/
def mmuElf (ov : Rust.Overflow) (ctr : UInt64) : Mmu.Ctx :=
  { ov := ov, BOOT_L1 := 0x40118000, BOOT_L2 := 0x40119000, BOOT_L3 := 0x4011a000, CTR_EL0 := ctr,
    frame := Frame.Ctx.virt ov }

/-- What `kernel_region()`, `kernel_text()` and `ram_end()` return in the
pinned ELF. -/
def kregion : UInt64 × UInt64 := (0x40080000, 0x44171000)
def ktext : UInt64 × UInt64 := (0x40080000, 0x400ab000)

theorem link_elf (ov : Rust.Overflow) (percpu : Rust.Arr UInt64) :
    Link (initElf ov percpu) kregion ktext (Frame.Ctx.virt ov).RAM_END :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A call that does nothing satisfies `Calls`: the assumptions on the
untranslated calls can hold. -/
theorem calls_skip (R : Nat → Prop) : Calls R (fun st => .ok ((), st)) := fun st => okP_ok (calm_refl R st)

/-- **`reset_to_rel` for the pinned ELF**: its hypotheses are `BootPre`
and the `Calls` assumptions on the untranslated calls; the link-time
facts are the ELF's (`initElf`, `mmuElf`, `kregion`, `ktext`; checked
against the ELF by `arm64/tests/extract.rs`). -/
theorem reset_to_rel_elf {s0 : State} (h : BootPre s0) (ov : Rust.Overflow) (percpu : Rust.Arr UInt64) (ctr : UInt64)
    {pcb : UInt8 → S → Rust.Out (Unit × S)} {hi pbi : S → Rust.Out (Unit × S)} {iit : UInt64 → S → Rust.Out (Unit × S)}
    (hpcb : ∀ b, Calls NoMem (pcb b)) (hhi : Calls InHeap hi) (hpbi : Calls NoMem pbi) (hiit : ∀ p, Calls NoMem (iit p)) :
    ∃ n s, run n s0 = .normal s ∧ BootPost s0 s ∧
      ∀ st : S, st.mem = memOf s.mem → st.asm = [] →
        ∃ st1, (∀ km, Init.boot_primary (initElf ov percpu) pcb hi pbi iit km kregion ktext (Frame.Ctx.virt ov).RAM_END
            (UInt64.ofNat (s.rX 0).toNat) st = km st1) ∧
          Steps σBoot s σBoot (Mmu.after st1.asm s (mmuOf (mmuElf ov ctr) st1)) ∧
          Mmu.Rel (mmuElf ov ctr) σBoot (mmuOf (mmuElf ov ctr) st1) (Mmu.after st1.asm s (mmuOf (mmuElf ov ctr) st1)) ∧
          Same s (Mmu.after st1.asm s (mmuOf (mmuElf ov ctr) st1)) :=
  reset_to_rel h (link_elf ov percpu) rfl rfl hpcb hhi hpbi hiit

end PtOs.InitRust

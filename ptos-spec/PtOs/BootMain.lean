/-!
# What pt-os's boot path leaves

`boot_correct`: from any entry state satisfying `BootPre` (the boot core
at `_start`, EL1h, MMU off, the image loaded), the machine runs the boot
path's code (`_start`, `__pt_el_to_el1`, the table loops,
`__pt_cpu_setup`, the `.bss` loop) to the call of `boot_primary` and
reaches a state satisfying `BootPost`: the kernel tables `bootK` in
memory (`KernelOk bootK`, `bootK_ok`), the control registers
(`CtrlOk`), `TTBR0_EL1 = kernelTtbr bootK`, an empty TLB,
`VBAR_EL1 = __pt_vectors`, `TPIDR_EL1 = 0` (no per-core data yet),
`SP_EL1 = __boot_stacks_top`, `.bss` zeroed,
and memory outside `[__pt_boot_dtb, __boot_stacks_top)` as loaded.

`boot_good`: that state is `Good` for `σBoot` (the kernel image owned by
the kernel, no address space, no ASID), discharging `init_good`'s
hypotheses. `boot_used`, `boot_own`, `boot_l1` and `boot_pool` discharge
the hypotheses of `PtOs.Mmu.rel_boot` that concern `σBoot`; `boot_rel` is
`rel_boot` with them.
-/

import PtOs.BootLoop
import PtOs.MmuBoot

namespace PtOs.Boot

open Arm64 PtOs.Concrete

/-! ## The whole run -/

theorem at0 {s0 : State} (h : BootPre s0) : At s0 (pa0 s0) s0.mem s0 := by
  refine ⟨h.pc, ?_, fun _ e => by cases e, fun _ e => by cases e, h.el, h.spsel, h.il, ⟨rfl, rfl, rfl, rfl⟩, rfl,
    rfl, rfl, rfl, rfl⟩
  intro n v e
  show s0.rX n = v
  have e' : (if (0 == n) = true then Option.some (s0.rX 0) else Option.none) = Option.some v := e
  by_cases c : (0 == n) = true
  · rw [if_pos c] at e'
    cases e'
    rw [← Nat.eq_of_beq_eq_true _ _ c]
  · rw [if_neg c] at e'
    cases e'

theorem boot_reach {s0 : State} (h : BootPre s0) : Reach (At s0 (pa0 s0) s0.mem) (At s0 pc2 (MB s0 NB)) := by
  have a := triple_weaken (segA h) (q := pL s0 0)
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, Or.inr rfl, Or.inl rfl, rfl, rfl⟩
  have b := triple_weaken (segB h) (q := pB s0 0)
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, Or.inr rfl, Or.inl rfl, rfl, rfl⟩
  exact reach_trans (reach_trans (reach_trans (reach_trans (reach_of a) (l3Loop h)) (reach_of b)) (bssLoop h))
    (reach_of (segC h))

/-! ## `.bss` is zero -/

theorem zero_byte (k : Nat) : BitVec.ofNat 8 (0 >>> k) = 0 := by
  rw [Nat.shiftRight_eq, Nat.zero_div]

theorem bss_zero (s0 : State) : ∀ i, i ≤ NB → ∀ x : BitVec 64, BSS0 ≤ x.toNat → x.toNat < BSS0 + 16 * i → MB s0 i x = 0 := by
  intro i
  induction i with
  | zero => intro _ x h1 h2; omega
  | succ i ih =>
    intro hi x h1 h2
    unfold NB at hi
    show writeLE (writeLE (MB s0 i) (BitVec.ofNat 64 (BSS0 + 16 * i)) 0 8) (BitVec.ofNat 64 (BSS0 + 16 * i + 8)) 0 8 x = 0
    have hx := x.isLt
    have ex : ∀ A, A ≤ x.toNat → x = BitVec.ofNat 64 A + BitVec.ofNat 64 (x.toNat - A) := by
      intro A hA
      rw [ofNat_add_ofNat, show A + (x.toNat - A) = x.toNat by omega]
      exact (BitVec.ofNat_toNat x).symm
    unfold BSS0 at h1 h2 ⊢
    by_cases c2 : 0x4011c000 + 16 * i + 8 ≤ x.toNat
    · rw [ex _ c2, writeLE_at _ _ 0 8 _ (by omega) (by omega), zero_byte]
    · rw [writeLE_out _ _ 0 8 x (by omega) (Or.inl (by omega))]
      by_cases c1 : 0x4011c000 + 16 * i ≤ x.toNat
      · rw [ex _ c1, writeLE_at _ _ 0 8 _ (by omega) (by omega), zero_byte]
      · rw [writeLE_out _ _ 0 8 x (by omega) (Or.inl (by omega))]
        exact ih (by unfold NB; omega) x h1 (by unfold BSS0; omega)

/-! ## The state at `boot_primary` -/

structure BootPost (s0 s : State) : Prop where
  /-- At `boot_primary`, called from `0x400800fc`. -/
  pc : s.PC = BitVec.ofNat 64 PRIMARY
  lr : s.rX 30 = 0x40080100
  /-- Its argument: `CurrentEL >> 2 = 1`. -/
  x0 : s.rX 0 = 1
  el : s.PSTATE.EL = .EL1
  spsel : s.PSTATE.SPSel = true
  daif : s.PSTATE.D = s0.PSTATE.D ∧ s.PSTATE.A = s0.PSTATE.A ∧ s.PSTATE.I = s0.PSTATE.I ∧ s.PSTATE.F = s0.PSTATE.F
  /-- `__boot_stacks_top`. -/
  sp : s.SP_EL1 = BitVec.ofNat 64 STACK
  tcr : s.sys.TCR_EL1 = TCR
  sctlr : s.sys.SCTLR_EL1 = SCTLR_MMU_ON
  ttbr : s.sys.TTBR0_EL1 = kernelTtbr bootK
  mair : s.sys.MAIR_EL1 = 0xff00
  /-- `__pt_vectors`. -/
  vbar : s.sys.VBAR_EL1 = BitVec.ofNat 64 VECTORS
  cpacr : s.sys.CPACR_EL1 = 0x300000
  /-- No per-core data yet (`msr tpidr_el1, xzr` in `__pt_cpu_setup`):
  `fatal_exception` reads `TPIDR_EL1` as a `&PerCpu` only when it is not 0. -/
  tpidr : s.sys.TPIDR_EL1 = 0
  tlb : s.tlb = []
  kmem : KernelMem s.mem bootK
  /-- The DTB pointer the loader passed in `x0`, in `__pt_boot_dtb`. -/
  dtb : readLE s.mem (BitVec.ofNat 64 DTB) 8 = (s0.rX 0).toNat
  bss : ∀ x : BitVec 64, BSS0 ≤ x.toNat → x.toNat < BSS1 → s.mem x = 0
  /-- Nothing outside `[__pt_boot_dtb, __boot_stacks_top)` is written. -/
  rest : Agree s.mem s0.mem Wb

theorem ctrl_post {s0 s : State} (hp : BootPost s0 s) : CtrlOk s := ptos_ctrlOk hp.tcr hp.sctlr

theorem post_of {s0 s : State} (h : BootPre s0) (hs : At s0 pc2 (MB s0 NB) s) : BootPost s0 s := by
  have hsys := hs.sys
  have r := fun n v (e : getR pc2.regs n = .some v) => hs.regs n v e
  refine ⟨hs.pc, r 30 _ rfl, r 0 _ rfl, hs.el, hs.spsel, hs.daif, hs.sp _ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsys]; exact (onB (s0 := s0)).tcr
  · rw [hsys]; exact (onB (s0 := s0)).sctlr
  · rw [hsys]; exact (onB (s0 := s0)).ttbr
  · rw [hsys]; rfl
  · rw [hsys]; rfl
  · rw [hsys]; rfl
  · rw [hsys]; rfl
  · rw [hs.tlb]; rfl
  · rw [hs.mem]; exact bootK_mem h NB (Nat.le_refl _)
  · rw [hs.mem, rd_MB_out s0 _ (by decide) NB (Nat.le_refl _), rd_ML_out s0 _ (by decide) 512 (by decide)]
    unfold M3
    rw [rd_w _ _ _ _ (by decide) (by decide) (Or.inl (by decide))]
    unfold M2
    rw [rd_w _ _ _ _ (by decide) (by decide) (Or.inl (by decide))]
    exact rd_same _ _ _
  · intro x h1 h2
    rw [hs.mem]
    exact bss_zero s0 NB (Nat.le_refl _) x h1 (by rw [nb_eq]; exact h2)
  · rw [hs.mem]; exact agree_MB s0 NB (Nat.le_refl _)

/-- **The boot path, proved on its machine code.** From any entry state
the loader can produce (`BootPre`), the boot core runs to the call of
`boot_primary` without an exception and leaves `BootPost`. -/
theorem boot_correct {s0 : State} (h : BootPre s0) : ∃ n s, run n s0 = .normal s ∧ BootPost s0 s := by
  obtain ⟨n, t⟩ := boot_reach h
  obtain ⟨s, r, hs⟩ := t s0 (at0 h)
  exact ⟨n, s, r, post_of h hs⟩

/-! ## The isolation invariant holds at `boot_primary` -/

/-- The kernel image `[__kernel_start, __kernel_end)` (code, data, the
boot tables, heap and stacks) belongs to the kernel; nothing else is
owned; no address space, no ASID in use. -/
def σBoot : Sys :=
  { K := bootK, procs := fun _ => .none,
    owner := fun f => if 0x40080 ≤ f ∧ f < 0x44171 then .kernel else .free, asidUsed := fun _ => false }

theorem boot_good {s0 s : State} (hp : BootPost s0 s) : Good σBoot s := by
  have own : ∀ f, 0x40080 ≤ f → f < 0x44171 → σBoot.owner f = .kernel := fun f a b => if_pos ⟨a, b⟩
  exact init_good bootK_ok (own _ (by decide) (by decide)) (own _ (by decide) (by decide)) (own _ (by decide) (by decide))
    (fun f a b => own f a (Nat.lt_trans b (by decide))) (fun _ => rfl) (ctrl_post hp) hp.kmem hp.ttbr hp.tlb

/-- Boot, then the isolation invariant: the whole statement. -/
theorem boot_isolation {s0 : State} (h : BootPre s0) :
    ∃ n s, run n s0 = .normal s ∧ BootPost s0 s ∧ Good σBoot s := by
  obtain ⟨n, s, r, hp⟩ := boot_correct h
  exact ⟨n, s, r, hp, boot_good hp⟩

/-! ## `rel_boot`'s hypotheses about `σBoot` -/

theorem boot_used : ∀ a, 0 < a → a < 256 → σBoot.asidUsed a = false := fun _ _ _ => rfl

theorem boot_own : ∀ x q, (σBoot.owner x).belongs q = false := by
  intro x q
  show (if 0x40080 ≤ x ∧ x < 0x44171 then Owner.kernel else Owner.free).belongs q = false
  by_cases c : 0x40080 ≤ x ∧ x < 0x44171
  · rw [if_pos c]; rfl
  · rw [if_neg c]; rfl

theorem boot_l1 {c : PtOs.Mmu.Ctx} (hc : c.BOOT_L1.toNat = L1A) : c.BOOT_L1.toNat = σBoot.K.l1f * 4096 := by
  rw [hc]
  rfl

/-- Frames at or past `__kernel_end` are free in `σBoot`. -/
theorem boot_free {b : Nat} (hb : 0x44171000 ≤ b) : σBoot.owner (b / 4096) = .free := by
  show (if 0x40080 ≤ b / 4096 ∧ b / 4096 < 0x44171 then Owner.kernel else Owner.free) = .free
  rw [if_neg (by omega)]

/-- `frame::init`'s pool starts at or past the kernel image's end
(`start = (max(kernel_end, RAM_START, text_end rounded to 2 MiB))`
rounded up to a frame). -/
theorem init_start {c : PtOs.Frame.Ctx} (hc : PtOs.Frame.CtxOk c) {kr kt : UInt64 × UInt64} {re : UInt64}
    {st st' : PtOs.Frame.St} (hk : kr.2.toNat < 2 ^ 48) (ht : kt.2.toNat < 2 ^ 48)
    (h : PtOs.Frame.init c kr kt re st = .ok ((), st')) : kr.2.toNat ≤ st'.POOL.start.toNat := by
  unfold PtOs.Frame.init at h
  have hlt := hc.lt
  have hle := hc.le
  obtain ⟨t, h1, h⟩ := Rust.bind_eq_ok h
  have e21 : ((1 : UInt64) <<< (21 : UInt64)).toNat = 2 ^ 21 := by decide
  have ht1 := PtOs.Frame.nextMultipleOf_spec h1 (by rw [e21]; decide) (by rw [e21]; omega)
  rw [e21] at ht1
  obtain ⟨start, h2, h⟩ := Rust.bind_eq_ok h
  have hm1 := PtOs.Frame.max_spec kr.2 c.RAM_START
  have hm2 := PtOs.Frame.max_spec (Rust.max kr.2 c.RAM_START) t
  have hs := PtOs.Frame.nextMultipleOf_spec h2 (by rw [PtOs.Frame.frame_size]; decide)
    (by rw [PtOs.Frame.frame_size]; omega)
  rw [PtOs.Frame.frame_size] at hs
  obtain ⟨t2, h3, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t4, _, h⟩ := Rust.bind_eq_ok h
  have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
  subst hst
  show kr.2.toNat ≤ start.toNat
  omega

/-- With the kernel image ending at `__kernel_end = 0x44171000`, every
frame of the pool `frame::init` sets up is free in `σBoot`. -/
theorem boot_pool {c : PtOs.Frame.Ctx} (hc : PtOs.Frame.CtxOk c) {kr kt : UInt64 × UInt64} {re : UInt64}
    {st st' : PtOs.Frame.St} (hk : kr.2.toNat = 0x44171000) (ht : kt.2.toNat < 2 ^ 48)
    (h : PtOs.Frame.init c kr kt re st = .ok ((), st')) :
    ∀ b, PtOs.Frame.InPool st'.POOL b → σBoot.owner (b / 4096) = .free := by
  intro b hb
  have hs := init_start hc (by rw [hk]; decide) ht h
  exact boot_free (by have := hb.2.1; omega)

/-- `rel_boot` for `σBoot`: what remains are the facts about the Rust
state (`hmem`, `hA`, `hp`, `hpool`, e.g. from `boot_pool`) and that the
state is still `Good` for `σBoot` when the Rust code reaches the first
call into the MMU code (`boot_good` gives it at `boot_primary`'s entry). -/
theorem boot_rel {c : PtOs.Mmu.Ctx} {st : PtOs.Mmu.St} {s : State} (hg : Good σBoot s)
    (hmem : s.mem = PtOs.MmuBits.armMem st.mem) (hA : st.ASIDS = PtOs.Mmu.ASIDS.init c)
    (hp : PtOs.Frame.PoolInv c.frame st.POOL) (hpool : ∀ b, PtOs.Frame.InPool st.POOL b → σBoot.owner (b / 4096) = .free)
    (hc : c.BOOT_L1.toNat = L1A) : PtOs.Mmu.Rel c σBoot st s :=
  PtOs.Mmu.rel_boot hg hmem hA boot_used hp hpool boot_own (boot_l1 hc)

end PtOs.Boot

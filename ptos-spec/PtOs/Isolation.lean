/-!
# Address-space isolation

The headline theorems. In every state reachable from a good initial
state by any interleaving of the kernel's page-table operations, TLB
fills, TLBIs, TTBR0 switches and other steps (`Steps`), with the TLB
holding arbitrary stale entries the architecture allows:

* `el0_isolation`: when address space `p` is loaded, every EL0 access
  (load, store or instruction fetch) that any allowed translator
  translates hits a frame owned by `p` (one of its mapped pages);
* `el0_not_kernel`, `el0_not_other`: so never a kernel frame or a page
  table, and never a page of another address space;
* `el0_kernel_tables`: with the kernel's tables loaded, every EL0 access
  faults;
* `el1_no_user_exec`: EL1 never executes from the user window (PXN);
* `el1_fetch_text`, `el1_no_user_frame_exec`: EL1 executes only the
  kernel's code frames, so never a frame owned by a user process, through
  the identity map or the user window.
-/

import PtOs.System

namespace PtOs

open Arm64
open Arm64.Proofs

/-! ## Lookups -/

theorem covers_eq {e : TlbEntry} {va : BitVec 64} (h : e.coversVA va = true) :
    va.toNat >>> blockBits e.level = e.va.toNat >>> blockBits e.level :=
  Nat.eq_of_beq_eq_true _ _ h

theorem band_eq_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl, h⟩

theorem covers_self (e : TlbEntry) : e.coversVA e.va = true := nat_beq_self _

/-- Under `Good`, with address space `p` loaded, a lookup the
architecture allows yields a kernel entry or a translation of one of
`p`'s current pages, for an entry that covers the address. -/
theorem lookup_user {σ : Sys} {s : State} {p : Nat} {P : Proc} {va : BitVec 64} {r : WalkResult} {e : TlbEntry}
    (hg : Good σ s) (hp : σ.procs p = .some P) (ht : s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (hr : LookupChoice s va r)
    (he : r = .ok e) : (KEntry σ.K e ∨ UEntry P.asid P.pages e) ∧ e.coversVA va = true := by
  have ok := hg.inv.procs p P hp
  cases hr with
  | fresh =>
    have hw : walk s va = .ok e := he
    have hv := walk_va hw
    refine ⟨walk_space hg.ctl hg.inv.kernel hg.kmem (hg.smem p P hp) ⟨ok.l2_lt, ok.l3_lt, ok.page_lt⟩ ok.l1_lt
      ok.asid_lt ht hw, ?_⟩
    have c := covers_self e
    rw [hv] at c
    exact c
  | cached e' hm hmatch =>
    injection he with hee
    subst hee
    have hm2 := band_eq_true (hmatch : ((!e'.nG || e'.asid == s.asid) && e'.coversVA va) = true)
    have hcov : e'.coversVA va = true := hm2.2
    refine ⟨?_, hcov⟩
    by_cases hn : e'.nG = true
    · obtain ⟨a, u⟩ := (hg.tlb e' hm).user hn
      have h1 := hm2.1
      rw [hn] at h1
      have htag : e'.asid = s.asid := bv_eq_of_beq h1
      rw [state_asid hg.ctl ht ok.l1_lt ok.asid_lt, u.tag] at htag
      have ha := ofNat16_inj u.lt ok.asid_lt htag
      have ue := u.ok p P hp ha.symm
      rw [← ha]
      exact Or.inr ue
    · exact Or.inl ((hg.tlb e' hm).global (bool_eq_false hn))

/-- With the kernel's tables loaded, every allowed lookup yields a kernel
entry. -/
theorem lookup_kernel {σ : Sys} {s : State} {va : BitVec 64} {r : WalkResult} {e : TlbEntry}
    (hg : Good σ s) (ht : s.sys.TTBR0_EL1 = kernelTtbr σ.K) (hr : LookupChoice s va r) (he : r = .ok e) :
    KEntry σ.K e ∧ e.coversVA va = true := by
  cases hr with
  | fresh =>
    have hw : walk s va = .ok e := he
    have hv := walk_va hw
    refine ⟨walk_kernel hg.ctl hg.inv.kernel hg.kmem ht hw, ?_⟩
    have c := covers_self e
    rw [hv] at c
    exact c
  | cached e' hm hmatch =>
    injection he with hee
    subst hee
    have hm2 := band_eq_true (hmatch : ((!e'.nG || e'.asid == s.asid) && e'.coversVA va) = true)
    have hcov : e'.coversVA va = true := hm2.2
    refine ⟨?_, hcov⟩
    by_cases hn : e'.nG = true
    · exfalso
      obtain ⟨a, u⟩ := (hg.tlb e' hm).user hn
      have h1 := hm2.1
      rw [hn] at h1
      have htag : e'.asid = s.asid := bv_eq_of_beq h1
      rw [state_asid hg.ctl ht hg.inv.kernel.l1f_lt (by decide), u.tag] at htag
      have ha := ofNat16_inj u.lt (by decide) htag
      have hp := u.pos
      rw [ha] at hp
      cases hp
    · exact (hg.tlb e' hm).global (bool_eq_false hn)

/-! ## Translation outcomes -/

theorem translateUsing_fault {s : State} (hM : bit s.sys.SCTLR_EL1 0 = true) (ty : FaultType) (l : Nat) (acc : AccType)
    (va : BitVec 64) : translateUsing s (.fault ty l) acc va = .fault ⟨ty, l, va, acc⟩ := by
  unfold translateUsing
  rw [hM]
  rfl

theorem translateUsing_ok {s : State} (hM : bit s.sys.SCTLR_EL1 0 = true) (e : TlbEntry) (acc : AccType) (va : BitVec 64) :
    translateUsing s (.ok e) acc va =
      if permits e s.PSTATE.EL acc (bit s.sys.SCTLR_EL1 19) then .ok (e.outAddr va) (isDevice s e.attrIndx)
      else .fault ⟨.PERMISSION, e.level, va, acc⟩ := by
  unfold translateUsing
  rw [hM]
  rfl

/-- A successful translation comes from an entry the lookup chose, which
permits the access. -/
theorem translated_entry {s : State} {r : WalkResult} {acc : AccType} {va pa : BitVec 64} {dev : Bool}
    (hM : bit s.sys.SCTLR_EL1 0 = true) (h : translateUsing s r acc va = .ok pa dev) :
    ∃ e, r = .ok e ∧ permits e s.PSTATE.EL acc (bit s.sys.SCTLR_EL1 19) = true ∧ pa = e.outAddr va := by
  cases r with
  | fault ty l =>
    rw [translateUsing_fault hM] at h
    cases h
  | ok e =>
    rw [translateUsing_ok hM] at h
    by_cases hp : permits e s.PSTATE.EL acc (bit s.sys.SCTLR_EL1 19) = true
    · rw [if_pos hp] at h
      injection h with hpa
      exact ⟨e, rfl, hp, hpa.symm⟩
    · rw [if_neg hp] at h
      cases h

/-- Kernel entries permit no EL0 access. -/
theorem kentry_el0 {K : KernelTables} {e : TlbEntry} {acc : AccType} {wxn : Bool} (ke : KEntry K e) :
    permits e .EL0 acc wxn = false := by
  cases acc with
  | FETCH =>
    show (!(e.UXN || _)) = false
    rw [ke.uxn]
    rfl
  | READ =>
    show (e.AP % 2 == 1) = false
    rw [ke.ap]
  | WRITE =>
    show ((e.AP % 2 == 1) && !(e.AP / 2 == 1)) = false
    rw [ke.ap]
    rfl

/-- The address translated by a user page entry: the frame plus the
page offset. -/
theorem outAddr_toNat {e : TlbEntry} {f : Nat} (va : BitVec 64) (hl : e.level = 3)
    (hpa : e.pa = BitVec.ofNat 64 (f * 4096)) (hf : f < 2 ^ 36) :
    (e.outAddr va).toNat = f * 4096 + va.toNat % 2 ^ 12 := by
  have hr : va.toNat % 2 ^ 12 < 4096 := Nat.mod_lt _ (Nat.two_pow_pos 12)
  have h1 : (f + 1) * 4096 ≤ 2 ^ 36 * 4096 := Nat.mul_le_mul_right 4096 hf
  have h2 : (f + 1) * 4096 = f * 4096 + 4096 := Nat.succ_mul f 4096
  rw [h2, two_pow_48] at h1
  have key : ∀ M : Nat, f * 4096 + 4096 ≤ M → ∀ x, x < 4096 → f * 4096 + x < M := fun M h x hx => by omega
  have hlt48 := key _ h1 0 (Nat.two_pow_pos 12)
  rw [Nat.add_zero] at hlt48
  have hlt : f * 4096 < 2 ^ 64 := lt_pow_of_lt hlt48 (by decide)
  have hsum : f * 4096 + va.toNat % 2 ^ 12 < 2 ^ 64 := lt_pow_of_lt (key _ h1 _ hr) (by decide)
  have q1 : e.outAddr va = BitVec.ofNat 64 (e.pa.toNat + va.toNat % 2 ^ blockBits e.level) := rfl
  have q2 := BitVec.toNat_ofNat_of_lt hlt
  rw [← hpa] at q2
  have q3 : blockBits e.level = 12 := by rw [hl]; rfl
  rw [q3, q2] at q1
  exact (congrArg BitVec.toNat q1).trans (BitVec.toNat_ofNat_of_lt hsum)

/-- The frame of an address translated by a user page entry. -/
theorem outAddr_frame {e : TlbEntry} {f : Nat} (va : BitVec 64) (hl : e.level = 3)
    (hpa : e.pa = BitVec.ofNat 64 (f * 4096)) (hf : f < 2 ^ 36) : (e.outAddr va).toNat / 4096 = f := by
  have hr : va.toNat % 2 ^ 12 < 4096 := Nat.mod_lt _ (Nat.two_pow_pos 12)
  have ho := outAddr_toNat va hl hpa hf
  have hd : (f * 4096 + va.toNat % 2 ^ 12) / 4096 = f := Nat.div_eq_of_lt_le (by omega) (by omega)
  exact (congrArg (fun x => x / 4096) ho).trans hd

/-! ## EL0 isolation -/

/-- **Isolation.** In a good state with address space `p` loaded, every
EL0 access that an allowed translator translates (a fresh walk or any
matching TLB entry, however stale) reaches a frame that `p` owns. -/
theorem el0_isolation {σ : Sys} {s : State} {p : Nat} {P : Proc} {tr : Translator} {acc : AccType}
    {va pa : BitVec 64} {dev : Bool} (hg : Good σ s) (hel : s.PSTATE.EL = .EL0) (hp : σ.procs p = .some P)
    (ht : s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (htr : AllowedTranslator s tr) (h : tr acc va = .ok pa dev) :
    σ.owner (pa.toNat / 4096) = .user p := by
  obtain ⟨r, hr, heq⟩ := htr acc va
  rw [heq] at h
  obtain ⟨e, he, hperm, hpa⟩ := translated_entry hg.ctl.mmu h
  rcases (lookup_user hg hp ht hr he).1 with ke | ue
  · rw [hel, kentry_el0 ke] at hperm
    cases hperm
  · obtain ⟨f, q, hpg, hf, hepa, _, _⟩ := ue.page
    rw [hpa, outAddr_frame va ue.level hepa hf]
    exact (hg.inv.procs p P hp).page_own _ _ f q hpg

/-- The translated address is the page offset of `va` in a frame of `p`,
so an aligned access of at most 8 bytes stays in that frame. -/
theorem el0_isolation_offset {σ : Sys} {s : State} {p : Nat} {P : Proc} {tr : Translator} {acc : AccType}
    {va pa : BitVec 64} {dev : Bool} (hg : Good σ s) (hel : s.PSTATE.EL = .EL0) (hp : σ.procs p = .some P)
    (ht : s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (htr : AllowedTranslator s tr) (h : tr acc va = .ok pa dev) :
    ∃ f, σ.owner f = .user p ∧ f < 2 ^ 36 ∧ pa.toNat = f * 4096 + va.toNat % 2 ^ 12 := by
  obtain ⟨r, hr, heq⟩ := htr acc va
  rw [heq] at h
  obtain ⟨e, he, hperm, hpa⟩ := translated_entry hg.ctl.mmu h
  rcases (lookup_user hg hp ht hr he).1 with ke | ue
  · rw [hel, kentry_el0 ke] at hperm
    cases hperm
  · obtain ⟨f, q, hpg, hf, hepa, _, _⟩ := ue.page
    refine ⟨f, (hg.inv.procs p P hp).page_own _ _ f q hpg, hf, ?_⟩
    rw [hpa]
    exact outAddr_toNat va ue.level hepa hf

/-- Hence EL0 never reaches a kernel frame (the kernel image, its heap
and stacks, `BOOT_L1`/`BOOT_L2`/`BOOT_L3`). -/
theorem el0_not_kernel {σ : Sys} {s : State} {p : Nat} {P : Proc} {tr : Translator} {acc : AccType}
    {va pa : BitVec 64} {dev : Bool} (hg : Good σ s) (hel : s.PSTATE.EL = .EL0) (hp : σ.procs p = .some P)
    (ht : s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (htr : AllowedTranslator s tr) (h : tr acc va = .ok pa dev) :
    σ.owner (pa.toNat / 4096) ≠ .kernel := by
  rw [el0_isolation hg hel hp ht htr h]
  exact fun e => by cases e

/-- Nor a page table of any address space. -/
theorem el0_not_table {σ : Sys} {s : State} {p : Nat} {P : Proc} {tr : Translator} {acc : AccType}
    {va pa : BitVec 64} {dev : Bool} (hg : Good σ s) (hel : s.PSTATE.EL = .EL0) (hp : σ.procs p = .some P)
    (ht : s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (htr : AllowedTranslator s tr) (h : tr acc va = .ok pa dev) :
    ¬Protected σ (pa.toNat / 4096) := by
  have ho := el0_isolation hg hel hp ht htr h
  intro hpr
  rcases hpr with h1 | h1 | h1 | h1
  · rw [h1, hg.inv.kl1_own] at ho
    cases ho
  · rw [h1, hg.inv.kl2_own] at ho
    cases ho
  · rw [h1, hg.inv.kl3_own] at ho
    cases ho
  · rw [ho] at h1
    cases h1

/-- Nor a page of any other address space. -/
theorem el0_not_other {σ : Sys} {s : State} {p q : Nat} {P Q : Proc} {tr : Translator} {acc : AccType}
    {va pa : BitVec 64} {dev : Bool} (hg : Good σ s) (hel : s.PSTATE.EL = .EL0) (hp : σ.procs p = .some P)
    (ht : s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (htr : AllowedTranslator s tr) (h : tr acc va = .ok pa dev)
    (hq : σ.procs q = .some Q) (hpq : q ≠ p) {j k : Nat} {r : Perms} (hpg : Q.pages j k = .some (pa.toNat / 4096, r)) :
    False := by
  have h1 := el0_isolation hg hel hp ht htr h
  have h2 := (hg.inv.procs q Q hq).page_own j k _ r hpg
  rw [h1] at h2
  have : p = q := by injection h2
  exact hpq this.symm

/-- With the kernel's tables loaded, EL0 can access nothing. -/
theorem el0_kernel_tables {σ : Sys} {s : State} {tr : Translator} {acc : AccType} {va pa : BitVec 64} {dev : Bool}
    (hg : Good σ s) (hel : s.PSTATE.EL = .EL0) (ht : s.sys.TTBR0_EL1 = kernelTtbr σ.K) (htr : AllowedTranslator s tr)
    (h : tr acc va = .ok pa dev) : False := by
  obtain ⟨r, hr, heq⟩ := htr acc va
  rw [heq] at h
  obtain ⟨e, he, hperm, _⟩ := translated_entry hg.ctl.mmu h
  rw [hel, kentry_el0 (lookup_kernel hg ht hr he).1] at hperm
  cases hperm

/-! ## PXN: the kernel never executes user pages -/

theorem kentry_covers_window {K : KernelTables} {e : TlbEntry} {va : BitVec 64} (ke : KEntry K e)
    (hc : e.coversVA va = true) (hw : va.toNat >>> 30 = USER_L1_INDEX) : False := by
  have hc' := covers_eq hc
  rcases ke.level with hl | hl | hl
  · rw [hl] at hc'
    have h30 : va.toNat >>> 30 = e.va.toNat >>> 30 := hc'
    exact ke.not_user (h30.symm.trans hw)
  · rw [hl] at hc'
    have h21 : va.toNat >>> 21 = e.va.toNat >>> 21 := hc'
    have a1 : va.toNat >>> 30 = va.toNat >>> 21 >>> 9 := Nat.shiftRight_add va.toNat 21 9
    have a2 : e.va.toNat >>> 30 = e.va.toNat >>> 21 >>> 9 := Nat.shiftRight_add e.va.toNat 21 9
    rw [a1, h21, ← a2] at hw
    exact ke.not_user hw
  · rw [hl] at hc'
    have h12 : va.toNat >>> 12 = e.va.toNat >>> 12 := hc'
    have a1 : va.toNat >>> 30 = va.toNat >>> 12 >>> 18 := Nat.shiftRight_add va.toNat 12 18
    have a2 : e.va.toNat >>> 30 = e.va.toNat >>> 12 >>> 18 := Nat.shiftRight_add e.va.toNat 12 18
    rw [a1, h12, ← a2] at hw
    exact ke.not_user hw

theorem pxn_el1_fetch {e : TlbEntry} {wxn : Bool} (h : e.PXN = true) : permits e .EL1 .FETCH wxn = false := by
  show (!(e.PXN || _ || _)) = false
  rw [h]
  rfl

/-- **PXN.** At EL1, every instruction fetch from the user window faults,
whatever the lookup chooses (pt-os sets PXN on every user page and
PXNTable on the user L1 entry). -/
theorem el1_no_user_exec {σ : Sys} {s : State} {tr : Translator} {va pa : BitVec 64} {dev : Bool} (hg : Good σ s)
    (hel : s.PSTATE.EL = .EL1) (hw : va.toNat >>> 30 = USER_L1_INDEX) (htr : AllowedTranslator s tr)
    (h : tr .FETCH va = .ok pa dev) : False := by
  obtain ⟨r, hr, heq⟩ := htr .FETCH va
  rw [heq] at h
  obtain ⟨e, he, hperm, _⟩ := translated_entry hg.ctl.mmu h
  rw [hel] at hperm
  rcases hg.ttbr with hk | ⟨p, P, hp, ht⟩
  · have lk := lookup_kernel hg hk hr he
    exact kentry_covers_window lk.1 lk.2 hw
  · have lu := lookup_user hg hp ht hr he
    rcases lu.1 with ke | ue
    · exact kentry_covers_window ke lu.2 hw
    · rw [pxn_el1_fetch ue.pxn] at hperm
      cases hperm

/-! ## PXN: the kernel executes only its own code -/

/-- An EL1 fetch through a kernel entry is a fetch from one of the
kernel's code frames: the entry is a 4 KiB page of `BOOT_L3` (every other
kernel entry is PXN). -/
theorem kentry_el1_fetch {K : KernelTables} {e : TlbEntry} {wxn : Bool} {va : BitVec 64} (ke : KEntry K e)
    (hperm : permits e .EL1 .FETCH wxn = true) :
    K.textLo ≤ (e.outAddr va).toNat / 4096 ∧ (e.outAddr va).toNat / 4096 < K.textHi := by
  by_cases hx : e.PXN = true
  · rw [pxn_el1_fetch hx] at hperm
    cases hperm
  · obtain ⟨hl, f, hlo, hhi, hf, hpa⟩ := ke.exec (bool_eq_false hx)
    rw [outAddr_frame va hl hpa hf]
    exact ⟨hlo, hhi⟩

/-- **PXN.** At EL1, every instruction fetch that an allowed translator
translates (a fresh walk or any matching TLB entry, however stale), with
the kernel's tables or any live address space loaded, at any VA (the
identity map, the user window or anything else), reaches one of the
kernel's code frames `__kernel_start..__text_end`. -/
theorem el1_fetch_text {σ : Sys} {s : State} {tr : Translator} {va pa : BitVec 64} {dev : Bool} (hg : Good σ s)
    (hel : s.PSTATE.EL = .EL1) (htr : AllowedTranslator s tr) (h : tr .FETCH va = .ok pa dev) :
    σ.K.textLo ≤ pa.toNat / 4096 ∧ pa.toNat / 4096 < σ.K.textHi := by
  obtain ⟨r, hr, heq⟩ := htr .FETCH va
  rw [heq] at h
  obtain ⟨e, he, hperm, hpa⟩ := translated_entry hg.ctl.mmu h
  rw [hel] at hperm
  rw [hpa]
  rcases hg.ttbr with hk | ⟨p, P, hp, ht⟩
  · exact kentry_el1_fetch (lookup_kernel hg hk hr he).1 hperm
  · rcases (lookup_user hg hp ht hr he).1 with ke | ue
    · exact kentry_el1_fetch ke hperm
    · rw [pxn_el1_fetch ue.pxn] at hperm
      cases hperm

/-- So every frame EL1 executes from is the kernel's. -/
theorem el1_fetch_kernel {σ : Sys} {s : State} {tr : Translator} {va pa : BitVec 64} {dev : Bool} (hg : Good σ s)
    (hel : s.PSTATE.EL = .EL1) (htr : AllowedTranslator s tr) (h : tr .FETCH va = .ok pa dev) :
    σ.owner (pa.toNat / 4096) = .kernel := by
  obtain ⟨hlo, hhi⟩ := el1_fetch_text hg hel htr h
  exact hg.inv.text_own _ hlo hhi

/-- **The kernel never executes a user frame.** At EL1, no instruction
fetch that an allowed translator translates (a fresh walk or any allowed
TLB entry, through the identity map or the user window, with any tables
loaded) reaches a frame owned by a user process. -/
theorem el1_no_user_frame_exec {σ : Sys} {s : State} {tr : Translator} {va pa : BitVec 64} {dev : Bool} {p : Nat}
    (hg : Good σ s) (hel : s.PSTATE.EL = .EL1) (htr : AllowedTranslator s tr) (h : tr .FETCH va = .ok pa dev) :
    σ.owner (pa.toNat / 4096) ≠ .user p := by
  rw [el1_fetch_kernel hg hel htr h]
  exact fun e => by cases e

/-! ## Over runs -/

/-- A good initial state: the kernel's tables in place, the kernel's
tables and code frames owned by the kernel, no address space, the
kernel's tables loaded and an empty TLB (`cpu_setup` ends with
`TLBI VMALLE1`, `src/arch/boot.rs:205-241`). -/
theorem init_good {σ : Sys} {s : State} (hK : KernelOk σ.K) (h1 : σ.owner σ.K.l1f = .kernel)
    (h2 : σ.owner σ.K.l2f = .kernel) (h3 : σ.owner σ.K.l3f = .kernel)
    (htext : ∀ f, σ.K.textLo ≤ f → f < σ.K.textHi → σ.owner f = .kernel) (hnone : ∀ p, σ.procs p = .none)
    (hctl : CtrlOk s) (hkm : KernelMem s.mem σ.K) (ht : s.sys.TTBR0_EL1 = kernelTtbr σ.K) (htlb : s.tlb = []) :
    Good σ s := by
  have np : ∀ (p : Nat) (P : Proc), σ.procs p = .some P → False := by
    intro p P hp
    rw [hnone p] at hp
    cases hp
  refine ⟨⟨hK, h1, h2, h3, htext, fun p P hp => (np p P hp).elim, fun p _ P _ hp _ _ => (np p P hp).elim⟩, hctl, hkm,
    fun p P hp => (np p P hp).elim, Or.inl ht, ?_⟩
  intro e he
  rw [htlb] at he
  cases he

/-- Isolation in every reachable state. -/
theorem reachable_isolation {σ0 σ : Sys} {s0 s : State} {p : Nat} {P : Proc} {tr : Translator} {acc : AccType}
    {va pa : BitVec 64} {dev : Bool} (h0 : Good σ0 s0) (hrun : Steps σ0 s0 σ s) (hel : s.PSTATE.EL = .EL0)
    (hp : σ.procs p = .some P) (ht : s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid) (htr : AllowedTranslator s tr)
    (h : tr acc va = .ok pa dev) : σ.owner (pa.toNat / 4096) = .user p :=
  el0_isolation (steps_good h0 hrun) hel hp ht htr h

/-- The kernel never executes a user frame, in every reachable state. -/
theorem reachable_el1_no_user_frame_exec {σ0 σ : Sys} {s0 s : State} {p : Nat} {tr : Translator} {va pa : BitVec 64}
    {dev : Bool} (h0 : Good σ0 s0) (hrun : Steps σ0 s0 σ s) (hel : s.PSTATE.EL = .EL1) (htr : AllowedTranslator s tr)
    (h : tr .FETCH va = .ok pa dev) : σ.owner (pa.toNat / 4096) ≠ .user p :=
  el1_no_user_frame_exec (steps_good h0 hrun) hel htr h

end PtOs

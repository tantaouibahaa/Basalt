/-!
# The machine and the abstract state together

`Good σ s` couples an abstract state `σ` with a machine state `s` of the
ARM64 model: the invariants hold, the control registers are pt-os's
(`CtrlOk`), the kernel's tables and every live address space's tables
are in memory as `σ` says, `TTBR0_EL1` holds the kernel's tables or a
live address space's, and the TLB invariant holds.

`KStep σ s σ' s'` is one step of the system: one of the kernel's
page-table operations with its effect on memory and the TLB, a TLB fill
(at any time), any TLBI, a `TTBR0_EL1` switch, or any other step that
changes neither the translation registers nor the TLB nor a table frame
(the kernel's other work, and, by `PtOs.el0_step_kstep`, any EL0
instruction).
`kstep_good` proves that every step keeps `Good`.
-/

import PtOs.Tlb

namespace PtOs

open Arm64
open Arm64.Proofs

/-! ## Frames that hold page tables -/

def Owner.isTable : Owner → Bool
  | .l1 _ => true
  | .l2 _ => true
  | .l3 _ _ => true
  | _ => false

/-- Frames whose contents translation depends on: the kernel's three
tables and every live address space's tables. -/
def Protected (σ : Sys) (t : Nat) : Prop :=
  t = σ.K.l1f ∨ t = σ.K.l2f ∨ t = σ.K.l3f ∨ (σ.owner t).isTable = true

/-- `TTBR0_EL1` holds the kernel's tables or a live address space's. -/
def TtbrOk (σ : Sys) (ttbr : BitVec 64) : Prop :=
  ttbr = kernelTtbr σ.K ∨ ∃ (p : Nat) (P : Proc), σ.procs p = .some P ∧ ttbr = ttbrOf P.l1 P.asid

structure Good (σ : Sys) (s : State) : Prop where
  inv : Inv σ
  ctl : CtrlOk s
  kmem : KernelMem s.mem σ.K
  smem : ∀ (p : Nat) (P : Proc), σ.procs p = .some P → SpaceMem s.mem σ.K P.l1 P.l2 P.l3 P.pages
  ttbr : TtbrOk σ s.sys.TTBR0_EL1
  tlb : TlbOk σ s.tlb

/-! ## The new L1 table (`AddressSpace::new`, `mmu.rs:390-399`) -/

/-- A copy of `BOOT_L1` with entry 256 pointing at the new L2 table. -/
def l1Init (K : KernelTables) (l2 : Nat) (i : Nat) : BitVec 64 := if i = USER_L1_INDEX then userL1Desc l2 else K.l1 i

/-! ## Steps -/

inductive KStep : Sys → State → Sys → State → Prop where
  /-- `AddressSpace::new`: two zeroed frames, the L1 copied from
  `BOOT_L1` with the user entry, an empty L2. -/
  | create {σ : Sys} {s : State} {p a l1 l2 : Nat} (pre : CreatePre σ p a l1 l2) :
      KStep σ s (σ.create p a l1 l2) { s with mem := writeTable (writeTable s.mem l1 (l1Init σ.K l2)) l2 (fun _ => 0) }
  /-- `AddressSpace::pte` with `alloc`: a zeroed frame becomes the L3
  table for L2 index `j`. -/
  | allocL3 {σ : Sys} {s : State} {p : Nat} {P : Proc} {j t : Nat} (pre : AllocL3Pre σ p P j t) :
      KStep σ s (σ.allocL3 p P j t) { s with mem := writeSlot (writeTable s.mem t (fun _ => 0)) P.l2 j (l3TableDesc t) }
  /-- `AddressSpace::map`: the page descriptor is stored in the L3 table. -/
  | mapLeaf {σ : Sys} {s : State} {p : Nat} {P : Proc} {j k f t : Nat} {r : Perms} (pre : MapLeafPre σ p P j k f r)
      (ht : P.l3 j = .some t) :
      KStep σ s (σ.mapLeaf p P j k f r) { s with mem := writeSlot s.mem t k (pageDesc f r) }
  /-- `AddressSpace::unmap`: the descriptor is cleared, `TLBI VAE1` of
  the page with the ASID, and the frame is freed. -/
  | unmap {σ : Sys} {s : State} {p : Nat} {P : Proc} {j k f t : Nat} {r : Perms} (pre : UnmapPre σ p P j k f r)
      (ht : P.l3 j = .some t) :
      KStep σ s (σ.unmap p P j k f) (tlbi .VAE1 (tlbiVal P.asid (pageNum j k)) { s with mem := writeSlot s.mem t k 0 })
  /-- `Drop for AddressSpace` (frames): only when the address space is not
  the one `TTBR0_EL1` holds. `exit_process` switches to the kernel's
  tables first; on `spawn`'s error paths an address space that was never
  loaded is dropped while the spawning process's tables are loaded. Its
  TLB entries may survive the step: they are tagged with its ASID, which
  stays allocated (so no loaded table has it) until `freeAsid` flushes
  it (`TlbOk`). -/
  | destroy {σ : Sys} {s : State} {p : Nat}
      (ht : ∀ P : Proc, σ.procs p = .some P → s.sys.TTBR0_EL1 ≠ ttbrOf P.l1 P.asid) : KStep σ s (σ.destroy p) s
  /-- `asid_free`: `TLBI ASIDE1` with the ASID, then the ASID is free. -/
  | freeAsid {σ : Sys} {s : State} {a : Nat} (ha : a < 256) (hfree : ∀ (p : Nat) (P : Proc), σ.procs p = .some P → P.asid ≠ a) :
      KStep σ s (σ.freeAsid a) (tlbi .ASIDE1 (tlbiVal a 0) s)
  /-- Any TLBI (e.g. the extra flush at the start of `Drop`). -/
  | tlbiAny {σ : Sys} {s : State} (op : TlbiOp) (val : BitVec 64) : KStep σ s σ (tlbi op val s)
  /-- `set_ttbr0` with a live address space (`mmu.rs:222-226`). -/
  | switchUser {σ : Sys} {s : State} {p : Nat} {P : Proc} (hp : σ.procs p = .some P) :
      KStep σ s σ { s with sys := { s.sys with TTBR0_EL1 := ttbrOf P.l1 P.asid } }
  /-- `set_ttbr0(kernel_ttbr0())` (`mmu.rs:211-213`). -/
  | switchKernel {σ : Sys} {s : State} : KStep σ s σ { s with sys := { s.sys with TTBR0_EL1 := kernelTtbr σ.K } }
  /-- The TLB caches a walk (at any time). -/
  | fill {σ : Sys} {s : State} (va : BitVec 64) : KStep σ s σ (tlbFill s va)
  /-- Anything else that leaves the translation registers, the TLB and
  the table frames alone. -/
  | other {σ : Sys} {s s' : State} (httbr : s'.sys.TTBR0_EL1 = s.sys.TTBR0_EL1) (htcr : s'.sys.TCR_EL1 = s.sys.TCR_EL1)
      (hsctlr : s'.sys.SCTLR_EL1 = s.sys.SCTLR_EL1) (htlb : s'.tlb = s.tlb)
      (hmem : ∀ x : BitVec 64, Protected σ (x.toNat / 4096) → s'.mem x = s.mem x) : KStep σ s σ s'

/-- Runs of the system. -/
inductive Steps : Sys → State → Sys → State → Prop where
  | refl (σ : Sys) (s : State) : Steps σ s σ s
  | step {σ σ' σ'' : Sys} {s s' s'' : State} : KStep σ s σ' s' → Steps σ' s' σ'' s'' → Steps σ s σ'' s''

/-! ## Descriptor slots that a write leaves alone -/

def SameFrame (mem mem' : BitVec 64 → BitVec 8) (t : Nat) : Prop :=
  ∀ i, i < 512 → readDesc mem' (BitVec.ofNat 64 (t * 4096 + i * 8)) = readDesc mem (BitVec.ofNat 64 (t * 4096 + i * 8))

theorem sameFrame_trans {m1 m2 m3 : BitVec 64 → BitVec 8} {t : Nat} (h1 : SameFrame m1 m2 t) (h2 : SameFrame m2 m3 t) :
    SameFrame m1 m3 t :=
  fun i hi => (h2 i hi).trans (h1 i hi)

theorem sameFrame_writeTable (mem : BitVec 64 → BitVec 8) {t t' : Nat} (D : Nat → BitVec 64) (ht' : t' < 2 ^ 36)
    (hne : t' ≠ t) : SameFrame mem (writeTable mem t D) t' := by
  intro i hi
  rw [readDesc_writeTable mem D ht' hi, if_neg hne]

theorem sameFrame_writeSlot (mem : BitVec 64 → BitVec 8) {t i t' : Nat} (v : BitVec 64) (ht : t < 2 ^ 36) (hi : i < 512)
    (ht' : t' < 2 ^ 36) (hne : t' ≠ t) : SameFrame mem (writeSlot mem t i v) t' := by
  intro i' hi'
  rw [readDesc_writeSlot mem v ht hi ht' hi', if_neg (fun (h : t' = t ∧ i' = i) => hne h.1)]

theorem sameFrame_bytes {mem mem' : BitVec 64 → BitVec 8} {t : Nat} (ht : t < 2 ^ 36)
    (h : ∀ x : BitVec 64, x.toNat / 4096 = t → mem' x = mem x) : SameFrame mem mem' t :=
  fun _ hi => readDesc_frame mem mem' ht hi h

theorem spaceMem_congr {mem mem' : BitVec 64 → BitVec 8} {K : KernelTables} {l1 l2 : Nat} {l3 : Nat → Option Nat}
    {pages : Nat → Nat → Option (Nat × Perms)} (hs : SpaceMem mem K l1 l2 l3 pages) (h1 : SameFrame mem mem' l1)
    (h2 : SameFrame mem mem' l2) (h3 : ∀ (j t : Nat), l3 j = .some t → SameFrame mem mem' t) :
    SpaceMem mem' K l1 l2 l3 pages := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1 USER_L1_INDEX (by decide)]
    exact hs.l1_user
  · intro i hi hne
    rw [h1 _ hi]
    exact hs.l1_kernel i hi hne
  · intro j hj
    rw [h2 _ hj]
    exact hs.l2 j hj
  · intro j t ht k hk
    rw [h3 j t ht _ hk]
    exact hs.l3 j t ht k hk

theorem kernelMem_congr {mem mem' : BitVec 64 → BitVec 8} {K : KernelTables} (hk : KernelMem mem K)
    (h1 : SameFrame mem mem' K.l1f) (h2 : SameFrame mem mem' K.l2f) (h3 : SameFrame mem mem' K.l3f) :
    KernelMem mem' K := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [h1 _ hi]
    exact hk.l1 i hi
  · intro j hj
    rw [h2 _ hj]
    exact hk.l2 j hj
  · intro k hk'
    rw [h3 _ hk']
    exact hk.l3 k hk'

/-- An address space whose frames a write leaves alone keeps its tables. -/
theorem spaceMem_keep {σ : Sys} {q : Nat} {Q : Proc} {mem mem' : BitVec 64 → BitVec 8} (ok : ProcOk σ q Q)
    (hs : SpaceMem mem σ.K Q.l1 Q.l2 Q.l3 Q.pages)
    (h : ∀ t, t < 2 ^ 36 → (σ.owner t).belongs q = true → SameFrame mem mem' t) :
    SpaceMem mem' σ.K Q.l1 Q.l2 Q.l3 Q.pages := by
  apply spaceMem_congr hs
  · apply h _ ok.l1_lt
    rw [ok.l1_own]
    exact belongs_self_l1 q
  · apply h _ ok.l2_lt
    rw [ok.l2_own]
    exact belongs_self_l2 q
  · intro j t ht
    apply h _ (ok.l3_lt j t ht)
    rw [ok.l3_own j t ht]
    exact belongs_self_l3 q j

theorem kernelMem_keep {σ : Sys} {mem mem' : BitVec 64 → BitVec 8} (hi : Inv σ) (hk : KernelMem mem σ.K)
    (h : ∀ t, t < 2 ^ 36 → σ.owner t = .kernel → SameFrame mem mem' t) : KernelMem mem' σ.K :=
  kernelMem_congr hk (h _ hi.kernel.l1f_lt hi.kl1_own) (h _ hi.kernel.l2f_lt hi.kl2_own)
    (h _ hi.kernel.l3f_lt hi.kl3_own)

theorem ne_of_belongs_free {σ : Sys} {t t' q : Nat} (h : (σ.owner t').belongs q = true) (hf : σ.owner t = .free) :
    t' ≠ t := by
  intro e
  rw [e, hf] at h
  cases h

theorem ne_of_kernel_free {σ : Sys} {t t' : Nat} (h : σ.owner t' = .kernel) (hf : σ.owner t = .free) : t' ≠ t :=
  owner_ne h hf (fun e => by cases e)

theorem ne_of_belongs {σ : Sys} {t t' p q : Nat} (h : (σ.owner t').belongs q = true) (hp : (σ.owner t).belongs p = true)
    (hpq : q ≠ p) : t' ≠ t := by
  intro e
  rw [e] at h
  exact hpq (belongs_unique h hp)

theorem ne_of_kernel_belongs {σ : Sys} {t t' p : Nat} (h : σ.owner t' = .kernel) (hp : (σ.owner t).belongs p = true) :
    t' ≠ t := by
  intro e
  rw [e] at h
  rw [h] at hp
  cases hp

/-! ## Control registers and TTBR0 -/

theorem ctrlOk_congr {s s' : State} (h : CtrlOk s) (htcr : s'.sys.TCR_EL1 = s.sys.TCR_EL1)
    (hsc : s'.sys.SCTLR_EL1 = s.sys.SCTLR_EL1) : CtrlOk s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htcr]; exact h.t0sz
  · rw [htcr]; exact h.epd0
  · rw [htcr]; exact h.tg0
  · rw [htcr]; exact h.as8
  · rw [htcr]; exact h.hpd0
  · rw [hsc]; exact h.mmu

/-- `TTBR0_EL1` stays valid when address space `p` is replaced by one
with the same L1 frame and ASID. -/
theorem ttbrOk_upd {σ σ' : Sys} {ttbr : BitVec 64} {p : Nat} {P P' : Proc} (h : TtbrOk σ ttbr) (hK : σ'.K = σ.K)
    (hprocs : σ'.procs = upd σ.procs p (.some P')) (hp : σ.procs p = .some P) (hl1 : P'.l1 = P.l1) (ha : P'.asid = P.asid) :
    TtbrOk σ' ttbr := by
  rcases h with hk | ⟨q, Q, hq, ht⟩
  · left
    rw [hK]
    exact hk
  · right
    by_cases e : q = p
    · refine ⟨p, P', ?_, ?_⟩
      · rw [hprocs]
        exact upd_eq _ _ _
      · rw [e, hp] at hq
        injection hq with hQ
        subst hQ
        rw [← hl1, ← ha] at ht
        exact ht
    · refine ⟨q, Q, ?_, ht⟩
      rw [hprocs, upd_ne _ _ e]
      exact hq

/-! ## The TLB invariant across operations -/

theorem uentry_mono {a : Nat} {pages pages' : Nat → Nat → Option (Nat × Perms)} {e : TlbEntry}
    (hm : ∀ (j k : Nat) (v : Nat × Perms), pages j k = .some v → pages' j k = .some v) (h : UEntry a pages e) :
    UEntry a pages' e := by
  obtain ⟨f, r, hp, hf, hpa, hap, hux⟩ := h.page
  exact ⟨h.nG, h.asid, h.level, h.in_window, h.pxn, ⟨f, r, hm _ _ _ hp, hf, hpa, hap, hux⟩⟩

theorem uentry_upd2 {a j k : Nat} {pages : Nat → Nat → Option (Nat × Perms)} {v : Option (Nat × Perms)} {e : TlbEntry}
    (h : UEntry a pages e) (hne : ¬(l2Idx e.va = j ∧ l3Idx e.va = k)) : UEntry a (upd2 pages j k v) e := by
  obtain ⟨f, r, hp, hf, hpa, hap, hux⟩ := h.page
  refine ⟨h.nG, h.asid, h.level, h.in_window, h.pxn, ⟨f, r, ?_, hf, hpa, hap, hux⟩⟩
  rw [upd2_ne _ _ hne]
  exact hp

/-- `TlbOk` carries over when the TLB is unchanged and each tag's
conditions do. -/
theorem tlbOk_of {σ σ' : Sys} {tlb : List TlbEntry} (h : TlbOk σ tlb) (hK : σ'.K = σ.K)
    (hu : ∀ (e : TlbEntry) (a : Nat), Mem e tlb → e.nG = true → UTag σ e a → UTag σ' e a) : TlbOk σ' tlb := by
  intro e he
  refine ⟨?_, ?_⟩
  · rw [hK]
    exact (h e he).global
  intro hn
  obtain ⟨a, ha⟩ := (h e he).user hn
  exact ⟨a, hu e a he hn ha⟩

theorem wr_cases (r : WalkResult) : (∃ e, r = .ok e) ∨ ∃ ty l, r = .fault ty l := by
  cases r with
  | ok e => exact Or.inl ⟨e, rfl⟩
  | fault ty l => exact Or.inr ⟨ty, l, rfl⟩

theorem mem_cons {e e' : TlbEntry} {l : List TlbEntry} (h : Mem e' (e :: l)) : e' = e ∨ Mem e' l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- A walk under `Good` yields an entry that satisfies the invariant. -/
theorem walk_entryOk {σ : Sys} {s : State} {va : BitVec 64} {e : TlbEntry} (hg : Good σ s) (hw : walk s va = .ok e) :
    EntryOk σ e := by
  rcases hg.ttbr with hk | ⟨p, P, hp, ht⟩
  · have ke := walk_kernel hg.ctl hg.inv.kernel hg.kmem hk hw
    refine ⟨fun _ => ke, ?_⟩
    intro hn
    rw [ke.nG] at hn
    cases hn
  · have ok := hg.inv.procs p P hp
    rcases walk_space hg.ctl hg.inv.kernel hg.kmem (hg.smem p P hp) ⟨ok.l2_lt, ok.l3_lt, ok.page_lt⟩ ok.l1_lt
        ok.asid_lt ht hw with ke | ue
    · refine ⟨fun _ => ke, ?_⟩
      intro hn
      rw [ke.nG] at hn
      cases hn
    · refine ⟨?_, fun _ => ⟨P.asid, ?_⟩⟩
      · intro hn
        rw [ue.nG] at hn
        cases hn
      refine ⟨ok.asid_pos, ok.asid_lt, ue.asid, ok.asid_used, ?_⟩
      intro q Q hq hQa
      have e := hg.inv.asid_inj q p Q P hq hp hQa
      rw [e, hp] at hq
      injection hq with hQ
      subst hQ
      exact ue

/-! ## Each step keeps `Good` -/

theorem create_good {σ : Sys} {s : State} {p a l1 l2 : Nat} (hg : Good σ s) (pre : CreatePre σ p a l1 l2) :
    Good (σ.create p a l1 l2) { s with mem := writeTable (writeTable s.mem l1 (l1Init σ.K l2)) l2 (fun _ => 0) } := by
  have hi := hg.inv
  -- frames other than `l1` and `l2` keep their descriptors
  have keep : ∀ t, t < 2 ^ 36 → σ.owner t ≠ .free →
      SameFrame s.mem (writeTable (writeTable s.mem l1 (l1Init σ.K l2)) l2 (fun _ => 0)) t := by
    intro t ht hnf
    have n1 : t ≠ l1 := fun e => hnf (by rw [e]; exact pre.l1_free)
    have n2 : t ≠ l2 := fun e => hnf (by rw [e]; exact pre.l2_free)
    exact sameFrame_trans (sameFrame_writeTable _ _ ht n1) (sameFrame_writeTable _ _ ht n2)
  have hown := fun x (hx : σ.owner x ≠ .free) => create_owner_old pre hx
  refine ⟨create_inv hi pre, ctrlOk_congr hg.ctl rfl rfl, ?_, ?_, ?_, ?_⟩
  · exact kernelMem_keep (σ := σ) hi hg.kmem (fun t ht hk => keep t ht (by rw [hk]; exact fun h => by cases h))
  · intro q Q hq
    by_cases e : q = p
    · have hq' : upd σ.procs p (.some (Proc.empty a l1 l2)) q = .some Q := hq
      rw [e, upd_eq] at hq'
      injection hq' with hQ
      subst hQ
      refine ⟨?_, ?_, ?_, ?_⟩
      · show readDesc (writeTable (writeTable s.mem l1 (l1Init σ.K l2)) l2 (fun _ => 0))
          (BitVec.ofNat 64 (l1 * 4096 + USER_L1_INDEX * 8)) = userL1Desc l2
        have h256 : USER_L1_INDEX < 512 := by decide
        rw [readDesc_writeTable _ _ pre.l1_lt h256, if_neg pre.l12,
          readDesc_writeTable _ _ pre.l1_lt h256, if_pos (rfl : l1 = l1)]
        exact if_pos rfl
      · intro i hi hne
        show readDesc (writeTable (writeTable s.mem l1 (l1Init σ.K l2)) l2 (fun _ => 0))
          (BitVec.ofNat 64 (l1 * 4096 + i * 8)) = σ.K.l1 i
        rw [readDesc_writeTable _ _ pre.l1_lt hi, if_neg pre.l12, readDesc_writeTable _ _ pre.l1_lt hi, if_pos (rfl : l1 = l1)]
        exact if_neg hne
      · intro j hj
        show readDesc (writeTable (writeTable s.mem l1 (l1Init σ.K l2)) l2 (fun _ => 0))
          (BitVec.ofNat 64 (l2 * 4096 + j * 8)) = l2DescOf .none
        rw [readDesc_writeTable _ _ pre.l2_lt hj, if_pos (rfl : l2 = l2), l2DescOf_none]
      · intro j t ht
        cases ht
    · have hq' : σ.procs q = .some Q := by
        have : upd σ.procs p (.some (Proc.empty a l1 l2)) q = .some Q := hq
        rw [upd_ne _ _ e] at this
        exact this
      have ok := hi.procs q Q hq'
      exact spaceMem_keep (σ := σ) ok (hg.smem q Q hq') (fun t ht hb => keep t ht (pid_not_free hb))
  · rcases hg.ttbr with hk | ⟨q, Q, hq, ht⟩
    · exact Or.inl hk
    · have e : q ≠ p := fun e => by rw [e, pre.fresh] at hq; cases hq
      refine Or.inr ⟨q, Q, ?_, ht⟩
      show upd σ.procs p (.some (Proc.empty a l1 l2)) q = .some Q
      rw [upd_ne _ _ e]
      exact hq
  · apply tlbOk_of hg.tlb (by rfl)
    intro e a' _ _ u
    have ha' : a' ≠ a := fun h => by
      have := u.used
      rw [h, pre.asid_free] at this
      cases this
    refine ⟨u.pos, u.lt, u.tag, ?_, ?_⟩
    · show upd σ.asidUsed a true a' = true
      rw [upd_ne _ _ ha']
      exact u.used
    · intro q Q hq hQa
      by_cases e : q = p
      · have hq' : upd σ.procs p (.some (Proc.empty a l1 l2)) q = .some Q := hq
        rw [e, upd_eq] at hq'
        injection hq' with hQ
        subst hQ
        exact absurd hQa.symm ha'
      · have hq' : upd σ.procs p (.some (Proc.empty a l1 l2)) q = .some Q := hq
        rw [upd_ne _ _ e] at hq'
        exact u.ok q Q hq' hQa

theorem pages_none_of_l3 {σ : Sys} {p : Nat} {P : Proc} {j k : Nat} (ok : ProcOk σ p P) (h : P.l3 j = .none) :
    P.pages j k = .none := by
  cases hs : P.pages j k with
  | none => rfl
  | some fr =>
    obtain ⟨f, r⟩ := fr
    obtain ⟨t, ht⟩ := ok.page_tbl j k f r hs
    rw [h] at ht
    cases ht

theorem allocL3_good {σ : Sys} {s : State} {p : Nat} {P : Proc} {j t : Nat} (hg : Good σ s) (pre : AllocL3Pre σ p P j t) :
    Good (σ.allocL3 p P j t) { s with mem := writeSlot (writeTable s.mem t (fun _ => 0)) P.l2 j (l3TableDesc t) } := by
  have hi := hg.inv
  have ok := hi.procs p P pre.live
  have hsm := hg.smem p P pre.live
  have keep2 : ∀ t', t' < 2 ^ 36 → t' ≠ t → t' ≠ P.l2 →
      SameFrame s.mem (writeSlot (writeTable s.mem t (fun _ => 0)) P.l2 j (l3TableDesc t)) t' :=
    fun t' ht' n1 n2 => sameFrame_trans (sameFrame_writeTable _ _ ht' n1) (sameFrame_writeSlot _ _ ok.l2_lt pre.idx ht' n2)
  have bl2 : (σ.owner P.l2).belongs p = true := by rw [ok.l2_own]; exact belongs_self_l2 p
  have l2t : P.l2 ≠ t := ne_of_belongs_free bl2 pre.free
  refine ⟨allocL3_inv hi pre, ctrlOk_congr hg.ctl rfl rfl, ?_, ?_, ttbrOk_upd hg.ttbr rfl rfl pre.live rfl rfl, ?_⟩
  · exact kernelMem_keep (σ := σ) hi hg.kmem
      (fun t' ht' hk => keep2 t' ht' (ne_of_kernel_free hk pre.free) (ne_of_kernel_belongs hk bl2))
  · intro q Q hq
    rcases procs_upd_cases rfl hq with ⟨e, hQ⟩ | ⟨e, hq'⟩
    · subst hQ
      have bl1 : (σ.owner P.l1).belongs p = true := by rw [ok.l1_own]; exact belongs_self_l1 p
      have s1 := keep2 P.l1 ok.l1_lt (ne_of_belongs_free bl1 pre.free) (owner_ne ok.l1_own ok.l2_own (fun h => by cases h))
      have h256 : USER_L1_INDEX < 512 := by decide
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := s1 USER_L1_INDEX h256
        rw [hsm.l1_user] at this
        exact this
      · intro i hi' hne
        have := s1 i hi'
        rw [hsm.l1_kernel i hi' hne] at this
        exact this
      · intro j' hj'
        have e1 := readDesc_writeSlot (writeTable s.mem t (fun _ => 0)) (l3TableDesc t) ok.l2_lt pre.idx ok.l2_lt hj'
        by_cases ej : j' = j
        · rw [if_pos (⟨rfl, ej⟩ : P.l2 = P.l2 ∧ j' = j)] at e1
          have e2 : l2DescOf (upd P.l3 j (.some t) j') = l3TableDesc t := by
            rw [ej, upd_eq, l2DescOf_some]
          exact e1.trans e2.symm
        · rw [if_neg (fun (h : P.l2 = P.l2 ∧ j' = j) => ej h.2), readDesc_writeTable _ _ ok.l2_lt hj', if_neg l2t,
            hsm.l2 j' hj'] at e1
          have e2 : l2DescOf (upd P.l3 j (.some t) j') = l2DescOf (P.l3 j') := by rw [upd_ne _ _ ej]
          exact e1.trans e2.symm
      · intro j' t' ht' k hk
        by_cases ej : j' = j
        · have h' : upd P.l3 j (.some t) j' = .some t' := ht'
          rw [ej, upd_eq] at h'
          injection h' with et
          subst et
          have e1 := readDesc_writeSlot (writeTable s.mem t (fun _ => 0)) (l3TableDesc t) ok.l2_lt pre.idx pre.lt hk
          rw [if_neg (fun (h : t = P.l2 ∧ k = j) => l2t h.1.symm), readDesc_writeTable _ _ pre.lt hk,
            if_pos (rfl : t = t)] at e1
          have e2 : pteOf (P.pages j' k) = 0 := by rw [ej, pages_none_of_l3 ok pre.none, pteOf_none]
          exact e1.trans e2.symm
        · have h' : P.l3 j' = .some t' := by
            have h0 : upd P.l3 j (.some t) j' = .some t' := ht'
            rw [upd_ne _ _ ej] at h0
            exact h0
          have bt : (σ.owner t').belongs p = true := by rw [ok.l3_own j' t' h']; exact belongs_self_l3 p j'
          have s3 := keep2 t' (ok.l3_lt j' t' h') (ne_of_belongs_free bt pre.free)
            (owner_ne (ok.l3_own j' t' h') ok.l2_own (fun h => by cases h)) k hk
          rw [hsm.l3 j' t' h' k hk] at s3
          exact s3
    · have okq := hi.procs q Q hq'
      exact spaceMem_keep (σ := σ) okq (hg.smem q Q hq')
        (fun t' ht' hb => keep2 t' ht' (ne_of_belongs_free hb pre.free) (ne_of_belongs hb bl2 e))
  · apply tlbOk_of hg.tlb (by rfl)
    intro e a _ _ u
    refine ⟨u.pos, u.lt, u.tag, u.used, ?_⟩
    intro q Q hq hQa
    rcases procs_upd_cases rfl hq with ⟨e1, hQ⟩ | ⟨_, hq'⟩
    · subst hQ
      exact u.ok p P pre.live hQa
    · exact u.ok q Q hq' hQa

/-- Storing the descriptor of `v` for page `(j, k)` into its L3 table
keeps every table in memory, with the page updated. -/
theorem memParts_setPage {σ : Sys} {mem : BitVec 64 → BitVec 8} {p : Nat} {P : Proc} {j k t : Nat}
    {v : Option (Nat × Perms)} (hi : Inv σ) (hp : σ.procs p = .some P) (hk : KernelMem mem σ.K)
    (hs : ∀ (q : Nat) (Q : Proc), σ.procs q = .some Q → SpaceMem mem σ.K Q.l1 Q.l2 Q.l3 Q.pages)
    (ht : P.l3 j = .some t) (hkk : k < 512) :
    KernelMem (writeSlot mem t k (pteOf v)) σ.K ∧
      ∀ (q : Nat) (Q : Proc), upd σ.procs p (.some (P.setPage j k v)) q = .some Q →
        SpaceMem (writeSlot mem t k (pteOf v)) σ.K Q.l1 Q.l2 Q.l3 Q.pages := by
  have ok := hi.procs p P hp
  have htl := ok.l3_lt j t ht
  have bt : (σ.owner t).belongs p = true := by rw [ok.l3_own j t ht]; exact belongs_self_l3 p j
  have keep : ∀ t', t' < 2 ^ 36 → t' ≠ t → SameFrame mem (writeSlot mem t k (pteOf v)) t' :=
    fun t' ht' hne => sameFrame_writeSlot _ _ htl hkk ht' hne
  refine ⟨kernelMem_keep hi hk (fun t' ht' hk' => keep t' ht' (ne_of_kernel_belongs hk' bt)), ?_⟩
  intro q Q hq
  rcases procs_upd_cases rfl hq with ⟨e, hQ⟩ | ⟨e, hq'⟩
  · subst hQ
    have hsm := hs p P hp
    have s1 := keep P.l1 ok.l1_lt (owner_ne ok.l1_own (ok.l3_own j t ht) (fun h => by cases h))
    have s2 := keep P.l2 ok.l2_lt (owner_ne ok.l2_own (ok.l3_own j t ht) (fun h => by cases h))
    have h256 : USER_L1_INDEX < 512 := by decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := s1 USER_L1_INDEX h256
      rw [hsm.l1_user] at this
      exact this
    · intro i hi' hne
      have := s1 i hi'
      rw [hsm.l1_kernel i hi' hne] at this
      exact this
    · intro j' hj'
      have := s2 j' hj'
      rw [hsm.l2 j' hj'] at this
      exact this
    · intro j' t' ht' k' hk'
      have h' : P.l3 j' = .some t' := ht'
      have e1 := readDesc_writeSlot mem (pteOf v) htl hkk (ok.l3_lt j' t' h') hk'
      by_cases c : t' = t ∧ k' = k
      · rw [if_pos c] at e1
        have own : Owner.l3 p j' = Owner.l3 p j := by
          rw [← ok.l3_own j' t' h', ← ok.l3_own j t ht, c.1]
        have ej : j' = j := by
          injection own with h1 h2
        have e2 : pteOf (upd2 P.pages j k v j' k') = pteOf v := by rw [ej, c.2, upd2_eq]
        exact e1.trans e2.symm
      · rw [if_neg c, hsm.l3 j' t' h' k' hk'] at e1
        have ne : ¬(j' = j ∧ k' = k) := by
          intro c'
          apply c
          refine ⟨?_, c'.2⟩
          rw [c'.1, ht] at h'
          have : t = t' := by injection h'
          exact this.symm
        have e2 : pteOf (upd2 P.pages j k v j' k') = pteOf (P.pages j' k') := by rw [upd2_ne _ _ ne]
        exact e1.trans e2.symm
  · have okq := hi.procs q Q hq'
    exact spaceMem_keep okq (hs q Q hq') (fun t' ht' hb => keep t' ht' (ne_of_belongs hb bt e))

theorem mapLeaf_good {σ : Sys} {s : State} {p : Nat} {P : Proc} {j k f t : Nat} {r : Perms} (hg : Good σ s)
    (pre : MapLeafPre σ p P j k f r) (ht : P.l3 j = .some t) :
    Good (σ.mapLeaf p P j k f r) { s with mem := writeSlot s.mem t k (pageDesc f r) } := by
  have hi := hg.inv
  have parts := memParts_setPage (v := .some (f, r)) hi pre.live hg.kmem hg.smem ht pre.kidx
  refine ⟨mapLeaf_inv hi pre, ctrlOk_congr hg.ctl rfl rfl, parts.1, parts.2, ttbrOk_upd hg.ttbr rfl rfl pre.live rfl rfl, ?_⟩
  apply tlbOk_of hg.tlb (by rfl)
  intro e a _ _ u
  refine ⟨u.pos, u.lt, u.tag, u.used, ?_⟩
  intro q Q hq hQa
  rcases procs_upd_cases rfl hq with ⟨e1, hQ⟩ | ⟨_, hq'⟩
  · subst hQ
    apply uentry_mono _ (u.ok p P pre.live hQa)
    intro j' k' w hw
    have ne : ¬(j' = j ∧ k' = k) := by
      intro c
      rw [c.1, c.2, pre.none] at hw
      cases hw
    show upd2 P.pages j k (.some (f, r)) j' k' = .some w
    rw [upd2_ne _ _ ne]
    exact hw
  · exact u.ok q Q hq' hQa

theorem unmap_good {σ : Sys} {s : State} {p : Nat} {P : Proc} {j k f t : Nat} {r : Perms} (hg : Good σ s)
    (pre : UnmapPre σ p P j k f r) (ht : P.l3 j = .some t) :
    Good (σ.unmap p P j k f) (tlbi .VAE1 (tlbiVal P.asid (pageNum j k)) { s with mem := writeSlot s.mem t k 0 }) := by
  have hi := hg.inv
  have ok := hi.procs p P pre.live
  have hidx := ok.page_idx j k f r pre.mapped
  have parts := memParts_setPage (v := .none) hi pre.live hg.kmem hg.smem ht hidx.2
  have hctl : CtrlOk { s with mem := writeSlot s.mem t k 0 } := ctrlOk_congr hg.ctl rfl rfl
  refine ⟨unmap_inv hi pre, ctrlOk_congr hg.ctl rfl rfl, parts.1, parts.2, ttbrOk_upd hg.ttbr rfl rfl pre.live rfl rfl, ?_⟩
  apply tlbOk_of (tlbOk_tlbi (s := { s with mem := writeSlot s.mem t k 0 }) _ _ hg.tlb) (by rfl)
  intro e a he hn u
  refine ⟨u.pos, u.lt, u.tag, u.used, ?_⟩
  intro q Q hq hQa
  rcases procs_upd_cases rfl hq with ⟨e1, hQ⟩ | ⟨_, hq'⟩
  · subst hQ
    have ue := u.ok p P pre.live hQa
    have htag : e.asid = BitVec.ofNat 16 P.asid := by
      have h1 : P.asid = a := hQa
      rw [h1]
      exact u.tag
    exact uentry_upd2 ue (tlbi_vae1_gone hctl ok.asid_lt hidx.1 hidx.2 he hn htag ue.level ue.in_window)
  · exact u.ok q Q hq' hQa

theorem destroy_procs {σ : Sys} {p q : Nat} {Q : Proc} (hq : (σ.destroy p).procs q = .some Q) :
    q ≠ p ∧ σ.procs q = .some Q := by
  by_cases e : q = p
  · have h : upd σ.procs p .none q = .some Q := hq
    rw [e, upd_eq] at h
    cases h
  · have h : upd σ.procs p .none q = .some Q := hq
    rw [upd_ne _ _ e] at h
    exact ⟨e, h⟩

/-- `TTBR0_EL1` still holds the kernel's tables or a live address space's
after `destroy p`, if it did not hold `p`'s. -/
theorem destroy_ttbrOk {σ : Sys} {ttbr : BitVec 64} {p : Nat} (h : TtbrOk σ ttbr)
    (ht : ∀ P : Proc, σ.procs p = .some P → ttbr ≠ ttbrOf P.l1 P.asid) : TtbrOk (σ.destroy p) ttbr := by
  rcases h with hk | ⟨q, Q, hq, hQ⟩
  · exact Or.inl hk
  · by_cases e : q = p
    · rw [e] at hq
      exact absurd hQ (ht Q hq)
    · refine Or.inr ⟨q, Q, ?_, hQ⟩
      show upd σ.procs p .none q = .some Q
      rw [upd_ne _ _ e]
      exact hq

/-- The kernel's tables are no address space's: their ASID is 0. -/
theorem kernelTtbr_ne {σ : Sys} {p : Nat} {P : Proc} (hi : Inv σ) (hp : σ.procs p = .some P) :
    kernelTtbr σ.K ≠ ttbrOf P.l1 P.asid := by
  intro h
  have ok := hi.procs p P hp
  have e := congrArg (fun v => fld v 48 16) h
  have e1 : fld (kernelTtbr σ.K) 48 16 = 0 := ttbr_asid hi.kernel.l1f_lt (by decide)
  have e2 : fld (ttbrOf P.l1 P.asid) 48 16 = P.asid := ttbr_asid ok.l1_lt (lt_256_lt_16 ok.asid_lt)
  have e3 : 0 = P.asid := e1.symm.trans (e.trans e2)
  have := ok.asid_pos
  omega

/-- The old precondition of `KStep.destroy`: the kernel's tables loaded. -/
theorem destroy_of_kernel {σ : Sys} {s : State} {p : Nat} (hi : Inv σ) (ht : s.sys.TTBR0_EL1 = kernelTtbr σ.K) :
    ∀ P : Proc, σ.procs p = .some P → s.sys.TTBR0_EL1 ≠ ttbrOf P.l1 P.asid := by
  intro P hp
  rw [ht]
  exact kernelTtbr_ne hi hp

theorem destroy_good {σ : Sys} {s : State} {p : Nat} (hg : Good σ s)
    (ht : ∀ P : Proc, σ.procs p = .some P → s.sys.TTBR0_EL1 ≠ ttbrOf P.l1 P.asid) :
    Good (σ.destroy p) s := by
  refine ⟨destroy_inv hg.inv, hg.ctl, hg.kmem, ?_, destroy_ttbrOk hg.ttbr ht, ?_⟩
  · intro q Q hq
    exact hg.smem q Q (destroy_procs hq).2
  · apply tlbOk_of hg.tlb (by rfl)
    intro e a _ _ u
    exact ⟨u.pos, u.lt, u.tag, u.used, fun q Q hq hQa => u.ok q Q (destroy_procs hq).2 hQa⟩

theorem freeAsid_good {σ : Sys} {s : State} {a : Nat} (hg : Good σ s) (ha : a < 256)
    (hfree : ∀ (p : Nat) (P : Proc), σ.procs p = .some P → P.asid ≠ a) :
    Good (σ.freeAsid a) (tlbi .ASIDE1 (tlbiVal a 0) s) := by
  refine ⟨freeAsid_inv hg.inv hfree, ctrlOk_congr hg.ctl rfl rfl, hg.kmem, hg.smem, hg.ttbr, ?_⟩
  apply tlbOk_of (tlbOk_tlbi _ _ hg.tlb) (by rfl)
  intro e a' he hn u
  have ne : a' ≠ a := by
    intro h
    apply tlbi_aside1_gone hg.ctl ha he hn
    rw [← h]
    exact u.tag
  exact ⟨u.pos, u.lt, u.tag, by show upd σ.asidUsed a false a' = true; rw [upd_ne _ _ ne]; exact u.used, u.ok⟩

theorem tlbi_good {σ : Sys} {s : State} (hg : Good σ s) (op : TlbiOp) (val : BitVec 64) : Good σ (tlbi op val s) :=
  ⟨hg.inv, ctrlOk_congr hg.ctl rfl rfl, hg.kmem, hg.smem, hg.ttbr, tlbOk_tlbi op val hg.tlb⟩

theorem switchUser_good {σ : Sys} {s : State} {p : Nat} {P : Proc} (hg : Good σ s) (hp : σ.procs p = .some P) :
    Good σ { s with sys := { s.sys with TTBR0_EL1 := ttbrOf P.l1 P.asid } } :=
  ⟨hg.inv, ctrlOk_congr hg.ctl rfl rfl, hg.kmem, hg.smem, Or.inr ⟨p, P, hp, rfl⟩, hg.tlb⟩

theorem switchKernel_good {σ : Sys} {s : State} (hg : Good σ s) :
    Good σ { s with sys := { s.sys with TTBR0_EL1 := kernelTtbr σ.K } } :=
  ⟨hg.inv, ctrlOk_congr hg.ctl rfl rfl, hg.kmem, hg.smem, Or.inl rfl, hg.tlb⟩

theorem fill_good {σ : Sys} {s : State} (hg : Good σ s) (va : BitVec 64) : Good σ (tlbFill s va) := by
  rcases wr_cases (walk s va) with ⟨e, hw⟩ | ⟨ty, l, hw⟩
  · have h : tlbFill s va = { s with tlb := e :: s.tlb } := by
      unfold tlbFill
      rw [hw]
    rw [h]
    refine ⟨hg.inv, ctrlOk_congr hg.ctl rfl rfl, hg.kmem, hg.smem, hg.ttbr, ?_⟩
    intro e' he'
    rcases mem_cons he' with h1 | h1
    · rw [h1]
      exact walk_entryOk hg hw
    · exact hg.tlb e' h1
  · have h : tlbFill s va = s := by
      unfold tlbFill
      rw [hw]
    rw [h]
    exact hg

theorem other_good {σ : Sys} {s s' : State} (hg : Good σ s) (httbr : s'.sys.TTBR0_EL1 = s.sys.TTBR0_EL1)
    (htcr : s'.sys.TCR_EL1 = s.sys.TCR_EL1) (hsctlr : s'.sys.SCTLR_EL1 = s.sys.SCTLR_EL1) (htlb : s'.tlb = s.tlb)
    (hmem : ∀ x : BitVec 64, Protected σ (x.toNat / 4096) → s'.mem x = s.mem x) : Good σ s' := by
  have hi := hg.inv
  refine ⟨hi, ctrlOk_congr hg.ctl htcr hsctlr, ?_, ?_, ?_, ?_⟩
  · exact kernelMem_congr hg.kmem (sameFrame_bytes hi.kernel.l1f_lt (fun x hx => hmem x (Or.inl hx)))
      (sameFrame_bytes hi.kernel.l2f_lt (fun x hx => hmem x (Or.inr (Or.inl hx))))
      (sameFrame_bytes hi.kernel.l3f_lt (fun x hx => hmem x (Or.inr (Or.inr (Or.inl hx)))))
  · intro p P hp
    have ok := hi.procs p P hp
    apply spaceMem_congr (hg.smem p P hp)
    · apply sameFrame_bytes ok.l1_lt
      intro x hx
      apply hmem x (Or.inr (Or.inr (Or.inr _)))
      rw [hx, ok.l1_own]
      rfl
    · apply sameFrame_bytes ok.l2_lt
      intro x hx
      apply hmem x (Or.inr (Or.inr (Or.inr _)))
      rw [hx, ok.l2_own]
      rfl
    · intro j t ht
      apply sameFrame_bytes (ok.l3_lt j t ht)
      intro x hx
      apply hmem x (Or.inr (Or.inr (Or.inr _)))
      rw [hx, ok.l3_own j t ht]
      rfl
  · have h := hg.ttbr
    rw [← httbr] at h
    exact h
  · have h := hg.tlb
    rw [← htlb] at h
    exact h

/-- Every step of the system keeps `Good`. -/
theorem kstep_good {σ σ' : Sys} {s s' : State} (hg : Good σ s) (h : KStep σ s σ' s') : Good σ' s' := by
  cases h with
  | create pre => exact create_good hg pre
  | allocL3 pre => exact allocL3_good hg pre
  | mapLeaf pre ht => exact mapLeaf_good hg pre ht
  | unmap pre ht => exact unmap_good hg pre ht
  | destroy ht => exact destroy_good hg ht
  | freeAsid ha hfree => exact freeAsid_good hg ha hfree
  | tlbiAny op val => exact tlbi_good hg op val
  | switchUser hp => exact switchUser_good hg hp
  | switchKernel => exact switchKernel_good hg
  | fill va => exact fill_good hg va
  | other httbr htcr hsctlr htlb hmem => exact other_good hg httbr htcr hsctlr htlb hmem

theorem steps_good {σ σ' : Sys} {s s' : State} (hg : Good σ s) (h : Steps σ s σ' s') : Good σ' s' := by
  induction h with
  | refl => exact hg
  | step hs _ ih => exact ih (kstep_good hg hs)

end PtOs

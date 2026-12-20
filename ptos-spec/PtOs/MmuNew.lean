/-!
# `AddressSpace::new` refines `Sys.create`

`AddressSpace::new` (`src/arch/mmu.rs:387-410`) allocates an ASID
(`asid_alloc`) and two frames (`alloc_frame`), copies `BOOT_L1` into the
first with entry 256 pointing at the second, and returns the handle.
`new_refines` proves that a call that returns `Ok(self)` is the model's
step `KStep.create` (with `CreatePre` derived from the allocators), and
that one that returns `Err` changes nothing the model sees: `NoAsid`
only when `asid_alloc` found no ASID, `OutOfMemory` only when a frame
allocation failed, after giving back what it had taken (`asid_free`
with its `TLBI ASIDE1IS`, `free_frame`).
-/

import PtOs.MmuAsid

namespace PtOs.Mmu

open Arm64
open PtOs.MmuBits

/-! ## Steps and bits -/

theorem run_flushAsidIns (a : UInt8) (s : State) :
    Rust.Arm.run (flushAsidIns a) s = tlbi .ASIDE1 (Rust.Arm.bv ((Rust.u8ToU64 a) <<< (48 : UInt64))) s := rfl

/-- A `TLBI`, then memory writes outside the frames translation depends on. -/
theorem steps_tlbi_other {σ : Sys} {s : State} (op : TlbiOp) (v : BitVec 64) {m : BitVec 64 → BitVec 8}
    (hm : ∀ x : BitVec 64, Protected σ (x.toNat / 4096) → m x = s.mem x) :
    Steps σ s σ { tlbi op v s with mem := m } :=
  Steps.step (KStep.tlbiAny op v) (Steps.step (KStep.other (s' := { tlbi op v s with mem := m }) rfl rfl rfl rfl hm)
    (Steps.refl _ _))

/-- Bit `n` of a bitmap after `setBit`. -/
theorem bit_setBit (u : Rust.Arr UInt64) (id : Nat) (b : Bool) (n : Nat) :
    Nat.testBit ((setBit u id b) (n / 64)).toNat (n % 64) = if n = id then b else Nat.testBit (u (n / 64)).toNat (n % 64) :=
  asidBit_setBit ⟨u, 0, 0⟩ id b n

/-- Setting a clear bit and clearing it again gives the bitmap's bits back. -/
theorem asidsOk_restore {a : Asids} {σ : Sys} {id : Nat} {fr : UInt64} (h : AsidsOk a σ) (hclear : asidBit a id = false)
    (u : Rust.Arr UInt64) (hu : u = setBit (setBit a.used id true) id false) (nx : UInt64) :
    AsidsOk ⟨u, fr, nx⟩ σ := by
  intro n h0 h1
  show Nat.testBit (u (n / 64)).toNat (n % 64) = _
  rw [hu, bit_setBit, bit_setBit]
  by_cases e : n = id
  · rw [if_pos e, ← h n h0 h1, e]
    exact hclear.symm
  · rw [if_neg e, if_neg e]
    exact h n h0 h1

/-! ## The copy of `BOOT_L1` (`mmu.rs:403-406`) -/

/-- Memory after the first `k` slots of frame `t` got `D 0, …, D (k-1)`. -/
def copyMem (M : BitVec 64 → BitVec 8) (t k : Nat) (D : Nat → BitVec 64) : BitVec 64 → BitVec 8 :=
  fun x => if x.toNat / 4096 = t ∧ x.toNat % 4096 / 8 < k then
    BitVec.ofNat 8 ((D (x.toNat % 4096 / 8)).toNat >>> (8 * (x.toNat % 8))) else M x

theorem copyMem_zero (M : BitVec 64 → BitVec 8) (t : Nat) (D : Nat → BitVec 64) : copyMem M t 0 D = M := by
  funext x
  unfold copyMem
  rw [if_neg (fun h => by have := h.2; omega)]

theorem copyMem_full (M : BitVec 64 → BitVec 8) (t : Nat) (D : Nat → BitVec 64) : copyMem M t 512 D = writeTable M t D := by
  funext x
  unfold copyMem writeTable
  by_cases e : x.toNat / 4096 = t
  · have h2 : x.toNat / 4096 = t ∧ x.toNat % 4096 / 8 < 512 := ⟨e, by omega⟩
    rw [if_pos h2, if_pos e]
  · rw [if_neg (show ¬(x.toNat / 4096 = t ∧ x.toNat % 4096 / 8 < 512) from fun h => e h.1), if_neg e]

theorem copyMem_step (M : BitVec 64 → BitVec 8) (t k : Nat) (D : Nat → BitVec 64) (hk : k < 512) :
    writeSlot (copyMem M t k D) t k (D k) = copyMem M t (k + 1) D := by
  funext x
  unfold writeSlot copyMem
  by_cases e : x.toNat / 8 = t * 512 + k
  · have e1 : x.toNat / 4096 = t := by omega
    have e2 : x.toNat % 4096 / 8 = k := by omega
    have h3 : x.toNat / 4096 = t ∧ x.toNat % 4096 / 8 < k + 1 := ⟨e1, by omega⟩
    rw [if_pos e, if_pos h3, e2]
  · rw [if_neg e]
    by_cases f : x.toNat / 4096 = t ∧ x.toNat % 4096 / 8 < k
    · have h3 : x.toNat / 4096 = t ∧ x.toNat % 4096 / 8 < k + 1 := ⟨f.1, by omega⟩
      rw [if_pos f, if_pos h3]
    · have g : ¬(x.toNat / 4096 = t ∧ x.toNat % 4096 / 8 < k + 1) := fun g => by
        apply f
        refine ⟨g.1, ?_⟩
        have h4 : ¬(x.toNat % 4096 / 8 = k) := fun h3 => e (by omega)
        omega
      rw [if_neg f, if_neg g]

/-- `copyMem` changes only frame `t`. -/
theorem copyMem_other (M : BitVec 64 → BitVec 8) {t k : Nat} (D : Nat → BitVec 64) {x : BitVec 64}
    (hx : x.toNat / 4096 ≠ t) : copyMem M t k D x = M x := by
  unfold copyMem
  rw [if_neg (show ¬(x.toNat / 4096 = t ∧ x.toNat % 4096 / 8 < k) from fun h => hx h.1)]

/-- Zeroing `l1` and `l2`, then filling `l1`, is filling `l1` and zeroing `l2`. -/
theorem writeTable_reorder (M : BitVec 64 → BitVec 8) {l1 l2 : Nat} (hne : l1 ≠ l2) (D : Nat → BitVec 64) :
    writeTable (writeTable (writeTable M l1 (fun _ => 0)) l2 (fun _ => 0)) l1 D =
      writeTable (writeTable M l1 D) l2 (fun _ => 0) := by
  funext x
  unfold writeTable
  by_cases e1 : x.toNat / 4096 = l1
  · have e2 : ¬(x.toNat / 4096 = l2) := fun e2 => hne (e1.symm.trans e2)
    rw [if_pos e1, if_neg e2, if_pos e1]
  · rw [if_neg e1]
    by_cases e2 : x.toNat / 4096 = l2
    · rw [if_pos e2, if_pos e2]
    · rw [if_neg e2, if_neg e2, if_neg e1, if_neg e1]

/-- `PXN_TABLE` (`1 << 59`, `mmu.rs:102`). -/
theorem pxnTable_toNat (c : Ctx) : (PXN_TABLE c).toNat = 2 ^ 59 := one_shl_toNat (by decide)

theorem pxnTableHi_val : 16 * bitsVal pxnTableHi = 2 ^ 11 := rfl

/-- `l2 | VALID_TABLE | PXN_TABLE` (`mmu.rs:404`) is the model's
`userL1Desc`. -/
theorem userEntry_val {c : Ctx} {l2 : UInt64} {t : Nat} (hl : l2.toNat = t * 4096) (ht : t < 2 ^ 36) :
    BitVec.ofNat 64 ((l2 ||| VALID_TABLE c) ||| PXN_TABLE c).toNat = userL1Desc t := by
  apply BitVec.eq_of_toNat_eq
  rw [userL1Desc_toNat ht, BitVec.toNat_ofNat_of_lt (show ((l2 ||| VALID_TABLE c) ||| PXN_TABLE c).toNat < 2 ^ 64 from
    ((l2 ||| VALID_TABLE c) ||| PXN_TABLE c).toBitVec.isLt)]
  show (l2.toNat ||| 3) ||| (PXN_TABLE c).toNat = _
  rw [pxnTable_toNat, Nat.lor_assoc, hl, Nat.mul_comm, pxnTableHi_val]
  have e : (3 : Nat) ||| 2 ^ 59 = 3 + 2 ^ 12 * (2 ^ 36 * 2 ^ 11) := by
    have e1 : (3 : Nat) = 3 + 2 ^ 12 * 0 := rfl
    have e2 : (2 : Nat) ^ 59 = 0 + 2 ^ 12 * (2 ^ 36 * 2 ^ 11) := rfl
    rw [e1, e2, lor_split (by decide) (by decide), Nat.lor_zero, Nat.zero_lor]
  rw [e, or_desc ht (by decide)]

/-- The copy loop's invariant after `k` iterations: only the memory
changed, and the first `k` slots of `l1` hold their descriptors. -/
def CopyInv (st3 : St) (M : BitVec 64 → BitVec 8) (L1 : Nat) (D : Nat → BitVec 64) (k : Nat) (s : St) : Prop :=
  s.POOL = st3.POOL ∧ s.ASIDS = st3.ASIDS ∧ s.asm = st3.asm ∧ armMem s.mem = copyMem M L1 k D

theorem userL1Index_toNat (c : Ctx) : (USER_L1_INDEX c).toNat = 256 := rfl

/-- One iteration of the copy loop (`mmu.rs:403-406`). -/
theorem new_copy_step {c : Ctx} {K : KernelTables} {M : BitVec 64 → BitVec 8} {st3 : St} {l1 l2 : UInt64} {L1 L2 : Nat}
    (hl1 : l1.toNat = L1 * 4096) (hl2 : l2.toNat = L2 * 4096) (hL1 : L1 < 2 ^ 36) (hL2 : L2 < 2 ^ 36)
    (hL1k : L1 ≠ K.l1f) (hK : KernelMem M K) (hkf : K.l1f < 2 ^ 36) (hboot : c.BOOT_L1.toNat = K.l1f * 4096)
    {i : UInt64} {s0 : St} {r : Rust.Ctl St ((Rust.Result AddressSpace VmError) × St)}
    (hi : i.toNat < 512) (hP : CopyInv st3 M L1 (l1Init K L2) i.toNat s0)
    (h : ((if (decide (i = (USER_L1_INDEX c))) = true then
        let e := ((l2 ||| (VALID_TABLE c)) ||| (PXN_TABLE c))
        Rust.bind (Rust.ptrAdd 8 l1 i) (fun t_3 =>
        Rust.bind (Rust.writeUsize s0.mem t_3 e) (fun m =>
        let st_5 := { s0 with mem := m }
        .ok (Rust.Ctl.next st_5)))
      else
        Rust.bind (Rust.ptrAdd 8 c.BOOT_L1 i) (fun t_4 =>
        Rust.bind (Rust.readUsize s0.mem t_4) (fun t_5 =>
        let e_1 := t_5
        Rust.bind (Rust.ptrAdd 8 l1 i) (fun t_6 =>
        Rust.bind (Rust.writeUsize s0.mem t_6 e_1) (fun m_1 =>
        let st_6 := { s0 with mem := m_1 }
        .ok (Rust.Ctl.next st_6))))))) = .ok r) :
    CtlOk (CopyInv st3 M L1 (l1Init K L2)) (fun _ => False) (fun _ => False) (i.toNat + 1) r := by
  obtain ⟨hpool, hasids, hasm, hmem⟩ := hP
  by_cases hu : decide (i = USER_L1_INDEX c) = true
  · rw [if_pos hu] at h
    have hi256 : i.toNat = PtOs.USER_L1_INDEX := by rw [of_decide_eq_true hu]; rfl
    obtain ⟨a, ha, h1⟩ := Rust.bind_eq_ok h
    obtain ⟨m, hm, h2⟩ := Rust.bind_eq_ok h1
    rw [← Rust.ok_inj h2]
    have ha' := ptrAdd_ok ha
    rw [hl1, Nat.mul_comm 8] at ha'
    refine ⟨hpool, hasids, hasm, ?_⟩
    show armMem m = _
    rw [writeUsize_slot hm ha' hi, hmem, userEntry_val hl2 hL2]
    have hD : userL1Desc L2 = l1Init K L2 i.toNat := by
      unfold l1Init
      rw [if_pos hi256]
    rw [hD, copyMem_step _ _ _ _ hi]
  · rw [if_neg hu] at h
    have hi256 : i.toNat ≠ PtOs.USER_L1_INDEX := fun e => hu (decide_eq_true (UInt64.eq_of_toNat_eq (by rw [e]; rfl)))
    obtain ⟨a, ha, h1⟩ := Rust.bind_eq_ok h
    obtain ⟨v, hv, h2⟩ := Rust.bind_eq_ok h1
    obtain ⟨b, hb, h3⟩ := Rust.bind_eq_ok h2
    obtain ⟨m, hm, h4⟩ := Rust.bind_eq_ok h3
    rw [← Rust.ok_inj h4]
    have ha' := ptrAdd_ok ha
    rw [hboot, Nat.mul_comm 8] at ha'
    have hb' := ptrAdd_ok hb
    rw [hl1, Nat.mul_comm 8] at hb'
    have hd := (readUsize_desc hv).1
    rw [ha', hmem, readDesc_frame M (copyMem M L1 i.toNat (l1Init K L2)) hkf hi
      (fun x hx => copyMem_other M _ (by rw [hx]; exact fun e => hL1k e.symm)), hK.l1 _ hi] at hd
    refine ⟨hpool, hasids, hasm, ?_⟩
    show armMem m = _
    rw [writeUsize_slot hm hb' hi, hmem, hd]
    have hD : K.l1 i.toNat = l1Init K L2 i.toNat := by
      unfold l1Init
      rw [if_neg hi256]
    rw [hD, copyMem_step _ _ _ _ hi]

/-- A model whose newly owned frames are all live in the pool stays
coupled to it. -/
theorem coupled_of_live {c : Frame.Ctx} {p : Frame.Pool} {σ σ' : Sys} (hcp : Frame.Coupled c p σ)
    (hl : OwnedLive c p σ')
    (hσ : ∀ x, σ.owner x = .free → σ'.owner x ≠ .free → ∃ q, (σ'.owner x).belongs q = true) :
    Frame.Coupled c p σ' := by
  refine Frame.coupled_model hcp (fun x hx hx' b hb e => ?_)
  obtain ⟨q, hq⟩ := hσ x hx hx'
  have hlv := hl x q hq
  have hbl : b % 4096 = 0 := hb.1.1
  have eb : b = x * 4096 := by omega
  rw [eb] at hb
  exact Frame.Live.not_free hlv hb

/-! ## `AddressSpace::new` -/

/-- What `new_refines` concludes about a call `AddressSpace::new()` that
returned `r`, leaving `st'`, for a fresh process id `p`. -/
def NewPost (c : Ctx) (σ : Sys) (st : St) (s : State) (p : Nat) (r : Rust.Result AddressSpace VmError) (st' : St) : Prop :=
  ∃ (σ' : Sys) (ins : List Rust.Arm.Insn), st'.asm = st.asm ++ ins ∧
    Steps σ s σ' (after ins s st') ∧ Rel c σ' st' (after ins s st') ∧
    (∀ self, r = .ok self → ins = [.dsbIshst] ∧ ∃ (a l1 l2 : Nat), CreatePre σ p a l1 l2 ∧ σ' = σ.create p a l1 l2 ∧
      Handle σ' p (Proc.empty a l1 l2) self) ∧
    (∀ e, r = .err e → σ' = σ ∧ (e = .NoAsid ∨ e = .OutOfMemory) ∧ (after ins s st').sys.TTBR0_EL1 = s.sys.TTBR0_EL1)

/-- The error paths: the model is unchanged, the ASID's `TLBI` was issued,
and the memory changed only outside the frames translation depends on. -/
theorem newPost_err {c : Ctx} {σ : Sys} {st st' : St} {s : State} {p : Nat} {x : UInt8} {e : VmError}
    (hr : Rel c σ st s) (hasm : st'.asm = st.asm ++ flushAsidIns x)
    (hmem : ∀ y : BitVec 64, Protected σ (y.toNat / 4096) → armMem st'.mem y = armMem st.mem y)
    (hpool : Frame.PoolInv c.frame st'.POOL) (hcp : Frame.Coupled c.frame st'.POOL σ)
    (hlive : OwnedLive c.frame st'.POOL σ) (hasids : AsidsOk st'.ASIDS σ) (he : e = .NoAsid ∨ e = .OutOfMemory) :
    NewPost c σ st s p (.err e) st' := by
  have hs : Steps σ s σ (after (flushAsidIns x) s st') := by
    show Steps σ s σ { tlbi .ASIDE1 (Rust.Arm.bv ((Rust.u8ToU64 x) <<< (48 : UInt64))) s with mem := armMem st'.mem }
    exact steps_tlbi_other _ _ (fun y hy => by rw [hmem y hy, hr.mem])
  exact ⟨σ, flushAsidIns x, hasm, hs, ⟨steps_good hr.good hs, rfl, hpool, hcp, hlive, hasids, hr.boot⟩,
    (fun _ ee => by cases ee), (fun e' ee => by cases ee; exact ⟨rfl, he, rfl⟩)⟩

theorem frame_lt_of_ne {x a : Nat} (h : x / 4096 ≠ a / 4096) (ha : a % 4096 = 0) : x < a ∨ a + 8 ≤ x := by omega

/-- `AddressSpace::new` (`mmu.rs:387-410`) refines the model: `Ok(self)`
is the step `KStep.create` for any fresh process id `p`, with the ASID
`asid_alloc` returned and the two frames `alloc_frame` returned (whose
`CreatePre` follows from the allocators' state), the L1 frame holding
`BOOT_L1` with entry 256 pointing at the zeroed L2 frame; `self` is then
the handle of the new address space. `Err` changes nothing the model
sees. -/
theorem new_refines {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st st' : St} {s : State}
    {r : Rust.Result AddressSpace VmError} {p : Nat}
    (hr : Rel c σ st s) (hfresh : σ.procs p = .none) (h : AddressSpace.new c st = .ok (r, st')) :
    NewPost c σ st s p r st' := by
  unfold AddressSpace.new at h
  obtain ⟨t, ht, h1⟩ := Rust.bind_eq_ok h
  obtain ⟨o, st1⟩ := t
  cases o with
  | none =>
    have e1 := asid_alloc_none ht
    rw [e1] at h1
    have h1' : (Rust.Out.ok (Rust.Result.err VmError.NoAsid, st) : Rust.Out ((Rust.Result AddressSpace VmError) × St)) =
        .ok (r, st') := h1
    have e := Rust.ok_inj h1'
    have er : Rust.Result.err VmError.NoAsid = r := congrArg Prod.fst e
    have est : st = st' := congrArg Prod.snd e
    subst er
    subst est
    obtain ⟨hs, hr'⟩ := rel_same hr
    exact ⟨σ, [], (List.append_nil _).symm, hs, hr', (fun _ ee => by cases ee),
      (fun e' ee => by cases ee; exact ⟨rfl, Or.inl rfl, rfl⟩)⟩
  | some x =>
    obtain ⟨fr, nx, hst1, hx0, hx256, hxfree⟩ := asid_alloc_some ht
    rw [hst1] at h1
    have hxσ : σ.asidUsed x.toNat = false := by rw [← hr.asids x.toNat hx0 hx256]; exact hxfree
    have hp0 : Frame.PoolInv c.frame st.POOL := hr.pool
    obtain ⟨t1, ht1, h2⟩ := Rust.bind_eq_ok h1
    obtain ⟨o1, fs1⟩ := t1
    cases o1 with
    | none =>
      have hfs1 := (Frame.alloc_frame_none ht1).1
      obtain ⟨t10, ht10, h3⟩ := Rust.bind_eq_ok h2
      obtain ⟨u10, st10⟩ := t10
      obtain ⟨fr', hst10, _⟩ := asid_free_spec ht10
      have e := Rust.ok_inj h3
      have er : Rust.Result.err VmError.OutOfMemory = r := congrArg Prod.fst e
      have est : st10 = st' := congrArg Prod.snd e
      subst er
      subst est
      rw [hst10]
      refine newPost_err hr rfl (fun y _ => by show armMem fs1.mem y = _; rw [hfs1]) (by rw [hfs1]; exact hp0)
        (by rw [hfs1]; exact hr.coupled) (by rw [hfs1]; exact hr.live) ?_ (Or.inr rfl)
      exact asidsOk_restore hr.asids hxfree _ rfl _
    | some l1a =>
      obtain ⟨hf1, hpost1⟩ := Frame.alloc_frame_some hc hp0 ht1
      obtain ⟨o1free, lt1, al1, hcp1⟩ := Frame.alloc_coupled hc hp0 hr.coupled ht1
      have hp1 := Frame.AllocPost.inv hp0 hf1 hpost1
      have hlive1 : OwnedLive c.frame fs1.POOL σ :=
        ownedLive_alloc hr.live hp0 hf1 hpost1 (aligned_eq al1) (fun _ _ => rfl)
      obtain ⟨t2, ht2, h3⟩ := Rust.bind_eq_ok h2
      obtain ⟨o2, fs2⟩ := t2
      cases o2 with
      | none =>
        have hfs2 := (Frame.alloc_frame_none ht2).1
        obtain ⟨t8, ht8, h4⟩ := Rust.bind_eq_ok h3
        obtain ⟨u8, fs8⟩ := t8
        have hp1' : Frame.PoolInv c.frame ({ POOL := fs2.POOL, mem := fs2.mem } : Frame.St).POOL := by rw [hfs2]; exact hp1
        obtain ⟨fpost, fmem, r8, htry⟩ := free_frame_spec hc hp1' ht8
        obtain ⟨t9, ht9, h5⟩ := Rust.bind_eq_ok h4
        obtain ⟨u9, st9⟩ := t9
        obtain ⟨fr', hst9, _⟩ := asid_free_spec ht9
        have e := Rust.ok_inj h5
        have er : Rust.Result.err VmError.OutOfMemory = r := congrArg Prod.fst e
        have est : st9 = st' := congrArg Prod.snd e
        subst er
        subst est
        rw [hst9]
        have hcp1' : Frame.Coupled c.frame ({ POOL := fs2.POOL, mem := fs2.mem } : Frame.St).POOL σ := by
          rw [hfs2]; exact hcp1
        have hlive1' : OwnedLive c.frame ({ POOL := fs2.POOL, mem := fs2.mem } : Frame.St).POOL σ := by
          rw [hfs2]; exact hlive1
        refine newPost_err hr rfl (fun y hy => ?_) (Frame.FreePost.inv hp1' fpost)
          (Frame.free_coupled hc hp1' hcp1' htry o1free)
          (ownedLive_free hlive1' hp1' fpost (aligned_eq al1) (fun y q hy => ⟨ne_of_belongs_free hy o1free, hy⟩))
          (asidsOk_restore hr.asids hxfree _ rfl _) (Or.inr rfl)
        show armMem fs8.mem y = armMem st.mem y
        have hne := free_not_protected hr.good.inv o1free hy
        unfold armMem
        rw [fmem y.toNat (frame_lt_of_ne hne al1)]
        show BitVec.ofNat 8 (fs2.mem y.toNat).toNat = _
        rw [hfs2]
        show BitVec.ofNat 8 (fs1.mem y.toNat).toNat = _
        rw [Frame.alloc_frame_mem ht1 y.toNat (outside_page al1 hne)]
      | some l2a =>
        obtain ⟨hf2, hpost2⟩ := Frame.alloc_frame_some hc hp1 ht2
        obtain ⟨o2free, lt2, al2, _⟩ := Frame.alloc_coupled hc hp1 hcp1 ht2
        have hp2 := Frame.AllocPost.inv hp1 hf2 hpost2
        obtain ⟨pre, hcp2⟩ := Frame.createPre_of_allocs hc hp0 hr.coupled ht1 ht2 hfresh hx0 hx256 hxσ
        have hi := hr.good.inv
        have hL1k : l1a.toNat / 4096 ≠ σ.K.l1f := fun e => ne_of_kernel_free hi.kl1_own o1free e.symm
        have hm1 : armMem fs1.mem = writeTable (armMem st.mem) (l1a.toNat / 4096) (fun _ => 0) :=
          alloc_frame_table ht1 (aligned_eq al1)
        have hm2 : armMem fs2.mem = writeTable (armMem fs1.mem) (l2a.toNat / 4096) (fun _ => 0) :=
          alloc_frame_table ht2 (aligned_eq al2)
        have hK : KernelMem (armMem fs2.mem) σ.K := by
          rw [hm2, hm1, ← hr.mem]
          exact kernelMem_keep hi hr.good.kmem (fun t ht hk => sameFrame_trans
            (sameFrame_writeTable _ _ ht (ne_of_kernel_free hk o1free))
            (sameFrame_writeTable _ _ ht (ne_of_kernel_free hk o2free)))
        obtain ⟨c7, hc7, h4⟩ := Rust.bind_eq_ok h3
        have hloop := forRange_inv
          (CopyInv ⟨{ st.ASIDS with used := setBit st.ASIDS.used x.toNat true, free := fr, next := nx },
            fs2.POOL, fs2.mem, st.asm⟩ (armMem fs2.mem) (l1a.toNat / 4096) (l1Init σ.K (l2a.toNat / 4096)))
          (fun _ => False) (fun _ => False) _ (Nat.zero_le _)
          (fun i s0 c0 hi0 hP hb => new_copy_step (aligned_eq al1) (aligned_eq al2) lt1 lt2 hL1k hK
            hi.kernel.l1f_lt hr.boot hi0 hP hb)
          ⟨rfl, rfl, rfl, (copyMem_zero _ _ _).symm⟩ hc7
        cases c7 with
        | brk _ => exact hloop.elim
        | ret _ => exact hloop.elim
        | next s7 =>
          obtain ⟨hpool7, ha7, hasm7, hmem7⟩ := hloop
          have e := Rust.ok_inj h4
          have er : Rust.Result.ok ({ l1 := l1a, asid := x, pages := (0 : UInt64) } : AddressSpace) = r :=
            congrArg Prod.fst e
          have est : { s7 with asm := s7.asm ++ [Rust.Arm.Insn.dsbIshst] } = st' := congrArg Prod.snd e
          subst er
          subst est
          have e512 : (512 : UInt64).toNat = 512 := rfl
          rw [e512, copyMem_full, hm2, hm1, writeTable_reorder _ pre.l12, ← hr.mem] at hmem7
          have hs : Steps σ s (σ.create p x.toNat (l1a.toNat / 4096) (l2a.toNat / 4096))
              (after [.dsbIshst] s { s7 with asm := s7.asm ++ [Rust.Arm.Insn.dsbIshst] }) := by
            show Steps σ s _ { s with mem := armMem s7.mem }
            rw [hmem7]
            exact Steps.step (KStep.create pre) (Steps.refl _ _)
          have hlive2 : OwnedLive c.frame fs2.POOL (σ.create p x.toNat (l1a.toNat / 4096) (l2a.toNat / 4096)) :=
            ownedLive_alloc (σ := { σ with owner := upd σ.owner (l1a.toNat / 4096) (.l1 p) })
              (ownedLive_alloc hr.live hp0 hf1 hpost1 (aligned_eq al1) (fun y hy => upd_ne _ _ hy))
              hp1 hf2 hpost2 (aligned_eq al2) (fun y hy => upd_ne _ _ hy)
          have hcp' : Frame.Coupled c.frame fs2.POOL (σ.create p x.toNat (l1a.toNat / 4096) (l2a.toNat / 4096)) :=
            coupled_of_live hcp2 hlive2 (fun y hy hy' => ⟨p, by
              have hne : ¬(σ.create p x.toNat (l1a.toNat / 4096) (l2a.toNat / 4096)).owner y = σ.owner y :=
                fun ee => hy' (ee.trans hy)
              show ((upd (upd σ.owner (l1a.toNat / 4096) (.l1 p)) (l2a.toNat / 4096) (.l2 p)) y).belongs p = true
              by_cases e2 : y = l2a.toNat / 4096
              · rw [e2, upd_eq]
                exact belongs_self_l2 p
              · rw [upd_ne _ _ e2]
                by_cases e1 : y = l1a.toNat / 4096
                · rw [e1, upd_eq]
                  exact belongs_self_l1 p
                · exact absurd (by
                    show (upd (upd σ.owner (l1a.toNat / 4096) (.l1 p)) (l2a.toNat / 4096) (.l2 p)) y = σ.owner y
                    rw [upd_ne _ _ e2, upd_ne _ _ e1]) hne⟩)
          refine ⟨_, [.dsbIshst], by show s7.asm ++ _ = _; rw [hasm7], hs, ⟨steps_good hr.good hs, rfl,
            by show Frame.PoolInv c.frame s7.POOL; rw [hpool7]; exact hp2,
            by show Frame.Coupled c.frame s7.POOL _; rw [hpool7]; exact hcp',
            by show OwnedLive c.frame s7.POOL _; rw [hpool7]; exact hlive2,
            by show AsidsOk s7.ASIDS _; rw [ha7]; exact asidsOk_setBit hr.asids (fun n => rfl), hr.boot⟩,
            fun self eself => ?_, fun e' ee => by cases ee⟩
          injection eself with eself
          subst eself
          exact ⟨rfl, x.toNat, l1a.toNat / 4096, l2a.toNat / 4096, pre, rfl,
            ⟨upd_eq _ _ _, aligned_eq al1, rfl, pageCount_empty.symm⟩⟩

end PtOs.Mmu

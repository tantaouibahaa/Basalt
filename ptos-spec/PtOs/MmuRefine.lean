/-!
# pt-os's page tables, translated from Rust, refine the abstract model

`PtOs.Generated.Mmu` is pt-os's `src/arch/mmu.rs` as `basalt-rust`
translates it. This file proves that its page-table operations do what
the model of `PtOs.AddressSpace` and `PtOs.System` says, on the ARM64
model's memory and TLB.

* `Rel c σ st s`: the translated code's state `st` and the machine state
  `s` hold the abstract state `σ`: `Good σ s` (the invariants, every
  live address space's tables in memory as `σ` says, the TLB invariant),
  the machine's memory is the Rust memory (`armMem`), the frame pool's
  invariant holds and every frame the pool considers free is free in `σ`
  (`Frame.Coupled`), every frame an address space owns is allocated in
  the pool (`OwnedLive`), the ASID bitmap is the model's `asidUsed`
  (`AsidsOk`), and `BOOT_L1` is the model's kernel L1 frame.
* `Handle σ p P self`: the `AddressSpace` value `self` is the handle of
  the live address space `p`, `P`: the same L1 frame and ASID, and
  `pages` is the number of pages mapped.
* `after ins s st`: the machine state once the translated call has run:
  the `asm!` instructions it executed (`Rust.Arm.run`) on `s`, with its
  memory.

The theorems take a call that returns (`.ok`): a panic aborts pt-os, and
these are statements about the runs that go on.

* `unmap_refines`: `AddressSpace::unmap` is `Sys.unmap` with the step
  `KStep.unmap` (clear the descriptor, `TLBI VAE1IS` of the page with the
  ASID) when it returns `true`, and changes nothing when it returns
  `false`, which it does only if the page is not mapped.
* `map_refines`: `AddressSpace::map` takes `KStep.allocL3` when `pte`
  finds the L2 slot empty and gets an L3 frame, and then, when it returns
  `Ok(pa)`, `KStep.mapLeaf` of the frame `pa / 4096` with the requested
  permissions, after `dsb ishst`. `AllocL3Pre` and `MapLeafPre` are
  derived from the concrete state and the frame allocator's theorems. On
  `Err` no page is mapped (an L3 table `pte` created stays, as in pt-os)
  and the error is one of `MapErr`: `WriteExec` only for W+X,
  `BadAddress` only outside the user window or unaligned, `AlreadyMapped`
  only if the model has the page mapped, or `OutOfMemory`.
* `pte_alloc_rel`, `pte_read`: what `AddressSpace::pte` reads and, with
  `alloc`, the model step it takes.

Each is a run of `Steps` from `s` to `after ins s st'`, so `Good` holds
afterwards (`steps_good`): the tables read through the walk agree with
the model's mappings before and after the call.

`new` and `Drop` are in `MmuNew.lean` and `MmuDrop.lean`, the ASID
functions in `MmuAsid.lean`, the absence of panics in `MmuSafe.lean`,
`sync_icache` in `MmuIcache.lean` and `Rel` at boot in `MmuBoot.lean`.
-/

import PtOs.Generated.Mmu
import PtOs.FrameRuns
import PtOs.MmuBits
import PtOs.MmuCount
import Rust.Arm

namespace PtOs.Mmu

open Arm64
open PtOs.MmuBits

/-! ## The relation -/

/-- Bit `id` of the ASID allocator's bitmap (`Asids::used`, `mmu.rs:282-288`). -/
def asidBit (a : Asids) (id : Nat) : Bool := Nat.testBit (a.used (id / 64)).toNat (id % 64)

/-- The ASID allocator's bitmap is the model's `asidUsed` on the user
ASIDs 1..255. -/
def AsidsOk (a : Asids) (σ : Sys) : Prop := ∀ id, 0 < id → id < 256 → asidBit a id = σ.asidUsed id

/-- Every frame of a live address space (its tables and its pages) is
allocated in the frame allocator: the converse of `Frame.Coupled`. -/
def OwnedLive (c : Frame.Ctx) (pool : Frame.Pool) (σ : Sys) : Prop :=
  ∀ x q, (σ.owner x).belongs q = true → Frame.Live c pool (x * 4096)

structure Rel (c : Ctx) (σ : Sys) (st : St) (s : State) : Prop where
  good : Good σ s
  mem : s.mem = armMem st.mem
  pool : Frame.PoolInv c.frame st.POOL
  coupled : Frame.Coupled c.frame st.POOL σ
  live : OwnedLive c.frame st.POOL σ
  asids : AsidsOk st.ASIDS σ
  /-- `BOOT_L1` is the kernel's L1 frame. -/
  boot : c.BOOT_L1.toNat = σ.K.l1f * 4096

structure Handle (σ : Sys) (p : Nat) (P : Proc) (self : AddressSpace) : Prop where
  live : σ.procs p = .some P
  l1 : self.l1.toNat = P.l1 * 4096
  asid : self.asid.toNat = P.asid
  /-- `pages` counts the pages mapped (`mmu.rs:378`). -/
  pages : self.pages.toNat = pageCount P.pages

def after (ins : List Rust.Arm.Insn) (s : State) (st : St) : State := { Rust.Arm.run ins s with mem := armMem st.mem }

/-- The L2 and L3 indices of a user virtual address (`mmu.rs:442-444`). -/
def vaJ (va : Nat) : Nat := (va - 274877906944) / 2097152 % 512
def vaK (va : Nat) : Nat := (va - 274877906944) / 4096 % 512

/-- The user window `USER_BASE..USER_END` (`mmu.rs:331-333`). -/
def InWin (va : Nat) : Prop := 274877906944 ≤ va ∧ va < 275951648768

/-! ## Small facts about the translated primitives -/

theorem ptrAdd_ok {size : Nat} {p n q : UInt64} (h : Rust.ptrAdd size p n = .ok q) : q.toNat = p.toNat + size * n.toNat := by
  unfold Rust.ptrAdd at h
  by_cases h1 : size * n.toNat < 2 ^ 63
  · rw [if_pos h1] at h
    by_cases h2 : p.toNat + size * n.toNat < UInt64.size
    · rw [if_pos h2] at h
      rw [← Rust.ok_inj h]
      exact Nat.mod_eq_of_lt h2
    · rw [if_neg h2] at h
      exact (Rust.ok_ne_ub h.symm).elim
  · rw [if_neg h1] at h
    exact (Rust.ok_ne_ub h.symm).elim

theorem sub_ok_eq {ov : Rust.Overflow} {a b r : UInt64} (h : Rust.sub ov a b = .ok r) : r = a - b := by
  unfold Rust.sub at h
  by_cases h1 : b.toNat ≤ a.toNat
  · rw [if_pos h1] at h
    exact (Rust.ok_inj h).symm
  · rw [if_neg h1] at h
    cases ov with
    | panic => exact (Rust.ok_ne_panic h.symm).elim
    | wrap => exact (Rust.ok_inj h).symm

theorem toNat_of_bv {v : UInt64} {d : BitVec 64} (h : BitVec.ofNat 64 v.toNat = d) : v.toNat = d.toNat := by
  rw [← h, BitVec.toNat_ofNat_of_lt (show v.toNat < 2 ^ 64 from v.toBitVec.isLt)]

theorem u64_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b := UInt64.eq_of_toNat_eq h

theorem addrMask_toNat (c : Ctx) : (ADDR_MASK c).toNat = 281474976706560 := rfl

theorem userBase_toNat (c : Ctx) : (USER_BASE c).toNat = 274877906944 := by
  show (((256 : UInt64) <<< (30 : UInt64))).toNat = _
  rw [UInt64.toNat_shiftLeft]
  decide

theorem userEnd_toNat (c : Ctx) : (USER_END c).toNat = 275951648768 := by
  show (USER_BASE c + ((1 : UInt64) <<< (30 : UInt64))).toNat = _
  rw [UInt64.toNat_add, userBase_toNat, UInt64.toNat_shiftLeft]
  decide

theorem tableLo_val : bitsVal tableLo = 3 := rfl

theorem bitsVal_lt12 {lo : List Bool} (h : lo.length = 12) : bitsVal lo < 2 ^ 12 := bitsVal_lo_lt h

/-- The value of a table descriptor `l3 | VALID_TABLE`. -/
theorem l3TableDesc_toNat {t : Nat} (ht : t < 2 ^ 36) : (l3TableDesc t).toNat = 3 + 2 ^ 12 * (t + 2 ^ 36 * 0) := by
  unfold l3TableDesc
  rw [mkDesc_toNat (l3TableDesc_ok ht), mkDescNat_shape, tableLo_val]
  rfl

theorem userL1Desc_toNat {t : Nat} (ht : t < 2 ^ 36) :
    (userL1Desc t).toNat = 3 + 2 ^ 12 * (t + 2 ^ 36 * (16 * bitsVal pxnTableHi)) := by
  unfold userL1Desc
  rw [mkDesc_toNat (tableDesc_ok ht), mkDescNat_shape, tableLo_val]

theorem pageDesc_toNat {f : Nat} (r : Perms) (hf : f < 2 ^ 36) :
    (pageDesc f r).toNat = bitsVal (pageLo r) + 2 ^ 12 * (f + 2 ^ 36 * (16 * bitsVal (pageHi r))) := by
  unfold pageDesc
  rw [mkDesc_toNat (pageDesc_ok r hf), mkDescNat_shape]

theorem pageLo_lt (r : Perms) : bitsVal (pageLo r) < 2 ^ 12 := bitsVal_lo_lt rfl

/-- The valid bit of a page descriptor (computed with `%`: `&&&` on
literals unfolds a bitwise loop as deep as the operands are large). -/
theorem pageLo_valid (r : Perms) : bitsVal (pageLo r) &&& 1 = 1 := by
  have e : (1 : Nat) = 2 ^ 1 - 1 := rfl
  rw [e, land_mod]
  show (2 * bitsVal [true, true, false, false, false, true, !r.write, true, true, true, true] + b2n true) % 2 = 1
  have e2 : b2n true = 1 := rfl
  rw [e2]
  omega

/-- `e & ADDR_MASK` of a descriptor `lo + 2^12 * (f + 2^36 * h)` is the
frame's address. -/
theorem table_val {c : Ctx} {e : UInt64} {lo f h : Nat} (he : e.toNat = lo + 2 ^ 12 * (f + 2 ^ 36 * h))
    (hlo : lo < 2 ^ 12) (hf : f < 2 ^ 36) : (e &&& ADDR_MASK c).toNat = f * 4096 := by
  show e.toNat &&& (ADDR_MASK c).toNat = _
  rw [he, addrMask_toNat, desc_addr hlo hf, Nat.mul_comm]

/-- `e & 1` of a descriptor `lo + 2^12 * X`. -/
theorem valid_val {e : UInt64} {lo X : Nat} (he : e.toNat = lo + 2 ^ 12 * X) (hlo : lo < 2 ^ 12) :
    (e &&& (1 : UInt64)).toNat = lo &&& 1 := by
  show e.toNat &&& 1 = _
  rw [he, desc_low hlo (by decide)]

/-! ## `AddressSpace::l2` and `AddressSpace::pte` -/

/-- `l2()` reads L1 entry 256 and returns the L2 table's address. -/
theorem l2_spec {c : Ctx} {self : AddressSpace} {st st' : St} {r : UInt64} {K : KernelTables} {l1 l2 : Nat}
    {l3 : Nat → Option Nat} {pages : Nat → Nat → Option (Nat × Perms)}
    (hs : SpaceMem (armMem st.mem) K l1 l2 l3 pages) (hl1 : self.l1.toNat = l1 * 4096) (hl2 : l2 < 2 ^ 36)
    (h : AddressSpace.l2 c self st = .ok (r, st')) : st' = st ∧ r.toNat = l2 * 4096 := by
  unfold AddressSpace.l2 at h
  obtain ⟨a, ha, h⟩ := Rust.bind_eq_ok h
  obtain ⟨v, hv, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  have e := Rust.ok_inj h
  have hst : st = st' := congrArg Prod.snd e
  have htr : t = r := congrArg Prod.fst e
  subst hst
  subst htr
  refine ⟨rfl, ?_⟩
  have ha' := ptrAdd_ok ha
  rw [hl1] at ha'
  have hd := (readUsize_desc hv).1
  have e2 : PtOs.USER_L1_INDEX * 8 = 8 * (USER_L1_INDEX c).toNat := rfl
  rw [ha', ← e2, hs.l1_user] at hd
  have hvn := toNat_of_bv hd
  rw [userL1Desc_toNat hl2] at hvn
  unfold table at ht
  rw [← Rust.ok_inj ht]
  exact table_val hvn (by decide) hl2

/-- The window check of `pte` (`mmu.rs:439-441`). -/
theorem win_check (c : Ctx) (va : UInt64) :
    (!(decide (USER_BASE c ≤ va) && decide (va < USER_END c))) =
      !(decide (274877906944 ≤ va.toNat) && decide (va.toNat < 275951648768)) := by
  have e1 : decide (USER_BASE c ≤ va) = decide (274877906944 ≤ va.toNat) := by
    by_cases h1 : 274877906944 ≤ va.toNat
    · rw [decide_eq_true h1, decide_eq_true (show (USER_BASE c).toNat ≤ va.toNat by rw [userBase_toNat]; exact h1)]
    · rw [decide_eq_false h1, decide_eq_false (show ¬((USER_BASE c).toNat ≤ va.toNat) by rw [userBase_toNat]; exact h1)]
  have e2 : decide (va < USER_END c) = decide (va.toNat < 275951648768) := by
    by_cases h2 : va.toNat < 275951648768
    · rw [decide_eq_true h2, decide_eq_true (show va.toNat < (USER_END c).toNat by rw [userEnd_toNat]; exact h2)]
    · rw [decide_eq_false h2, decide_eq_false (show ¬(va.toNat < (USER_END c).toNat) by rw [userEnd_toNat]; exact h2)]
  rw [e1, e2]

theorem win_true {va : Nat} (h : InWin va) :
    (!(decide (274877906944 ≤ va) && decide (va < 275951648768))) = false := by
  rw [decide_eq_true h.1, decide_eq_true h.2]
  rfl

theorem win_false {va : Nat} (h : ¬InWin va) :
    (!(decide (274877906944 ≤ va) && decide (va < 275951648768))) = true := by
  by_cases h1 : 274877906944 ≤ va
  · rw [decide_eq_true h1, decide_eq_false (fun h2 => h ⟨h1, h2⟩)]
    rfl
  · rw [decide_eq_false h1]
    rfl

/-- The L2 index `((va - USER_BASE) >> 21) & 511` (`mmu.rs:443`). -/
theorem l2i_val {off : UInt64} {va : Nat} (h : off.toNat = va - 274877906944) :
    ((off >>> (21 : UInt64)) &&& (511 : UInt64)).toNat = vaJ va := by
  show (off.toNat >>> 21) &&& (2 ^ 9 - 1) = _
  rw [land_mod, Nat.shiftRight_eq, h]
  rfl

/-- The L3 index `((va - USER_BASE) >> 12) & 511` (`mmu.rs:444`). -/
theorem l3i_val {off : UInt64} {va : Nat} (h : off.toNat = va - 274877906944) :
    ((off >>> (12 : UInt64)) &&& (511 : UInt64)).toNat = vaK va := by
  show (off.toNat >>> 12) &&& (2 ^ 9 - 1) = _
  rw [land_mod, Nat.shiftRight_eq, h]
  rfl

theorem vaJ_lt (va : Nat) : vaJ va < 512 := Nat.mod_lt _ (by decide)
theorem vaK_lt (va : Nat) : vaK va < 512 := Nat.mod_lt _ (by decide)

/-- `pte(va, false)` (`mmu.rs:434-456`): outside the user window
`BadAddress`; else `None` if L2 entry `vaJ va` is empty, or the address of
slot `vaK va` of its L3 table. It changes nothing. -/
theorem pte_read {c : Ctx} {self : AddressSpace} {st st' : St} {va : UInt64} {r : Rust.Result (Option UInt64) VmError}
    {K : KernelTables} {l1 l2 : Nat} {l3 : Nat → Option Nat} {pages : Nat → Nat → Option (Nat × Perms)}
    (hs : SpaceMem (armMem st.mem) K l1 l2 l3 pages) (hl1 : self.l1.toNat = l1 * 4096) (hl2 : l2 < 2 ^ 36)
    (hl3 : ∀ j t, l3 j = .some t → t < 2 ^ 36) (h : AddressSpace.pte c self va false st = .ok (r, st')) :
    st' = st ∧ ((¬InWin va.toNat ∧ r = .err .BadAddress) ∨
      (InWin va.toNat ∧ l3 (vaJ va.toNat) = .none ∧ r = .ok .none) ∨
      (InWin va.toNat ∧ ∃ t a, l3 (vaJ va.toNat) = .some t ∧ r = .ok (.some a) ∧ a.toNat = t * 4096 + vaK va.toNat * 8)) := by
  unfold AddressSpace.pte at h
  rw [win_check] at h
  by_cases hw : InWin va.toNat
  · rw [win_true hw, if_neg (fun e => by cases e)] at h
    obtain ⟨off, hoff, h⟩ := Rust.bind_eq_ok h
    have hoffv : off.toNat = va.toNat - 274877906944 := by
      rw [sub_ok_eq hoff, PtOs.Frame.u64_sub (by rw [userBase_toNat]; exact hw.1), userBase_toNat]
    obtain ⟨x2, hx, h⟩ := Rust.bind_eq_ok h
    obtain ⟨r2, st2⟩ := x2
    obtain ⟨hst2, hr2⟩ := l2_spec hs hl1 hl2 hx
    rw [hst2] at h
    obtain ⟨l2e, hl2e, h⟩ := Rust.bind_eq_ok h
    have hl2e' := ptrAdd_ok hl2e
    rw [hr2, l2i_val hoffv] at hl2e'
    obtain ⟨v, hv, h⟩ := Rust.bind_eq_ok h
    have hd := (readUsize_desc hv).1
    have ea : l2 * 4096 + 8 * vaJ va.toNat = l2 * 4096 + vaJ va.toNat * 8 := by rw [Nat.mul_comm 8]
    rw [hl2e', ea, hs.l2 _ (vaJ_lt _)] at hd
    have hvn := toNat_of_bv hd
    refine ⟨?_, ?_⟩
    · cases hj : l3 (vaJ va.toNat) with
      | none =>
        rw [hj] at hvn
        have hv0 : v = 0 := u64_eq hvn
        subst hv0
        exact (congrArg Prod.snd (Rust.ok_inj h)).symm
      | some t =>
        rw [hj, l2DescOf_some, l3TableDesc_toNat (hl3 _ _ hj)] at hvn
        have hne : ¬((v &&& (1 : UInt64)) = 0) := fun e => by
          have e2 := congrArg UInt64.toNat e
          rw [valid_val hvn (by decide)] at e2
          cases e2
        rw [decide_eq_false hne, if_neg (fun e => by cases e)] at h
        obtain ⟨tb, htb, h⟩ := Rust.bind_eq_ok h
        obtain ⟨a, _, h⟩ := Rust.bind_eq_ok h
        exact (congrArg Prod.snd (Rust.ok_inj h)).symm
    · cases hj : l3 (vaJ va.toNat) with
      | none =>
        rw [hj] at hvn
        have hv0 : v = 0 := u64_eq hvn
        subst hv0
        exact Or.inr (Or.inl ⟨hw, rfl, (congrArg Prod.fst (Rust.ok_inj h)).symm⟩)
      | some t =>
        have ht36 := hl3 _ _ hj
        rw [hj, l2DescOf_some, l3TableDesc_toNat ht36] at hvn
        have hne : ¬((v &&& (1 : UInt64)) = 0) := fun e => by
          have e2 := congrArg UInt64.toNat e
          rw [valid_val hvn (by decide)] at e2
          cases e2
        rw [decide_eq_false hne, if_neg (fun e => by cases e)] at h
        obtain ⟨tb, htb, h⟩ := Rust.bind_eq_ok h
        obtain ⟨a, ha, h⟩ := Rust.bind_eq_ok h
        have htb' : tb.toNat = t * 4096 := by
          unfold table at htb
          rw [← Rust.ok_inj htb]
          exact table_val hvn (by decide) ht36
        have ha' := ptrAdd_ok ha
        rw [htb', l3i_val hoffv, Nat.mul_comm 8] at ha'
        exact Or.inr (Or.inr ⟨hw, t, a, rfl, (congrArg Prod.fst (Rust.ok_inj h)).symm, ha'⟩)
  · rw [win_false hw, if_pos rfl] at h
    have e := Rust.ok_inj h
    exact ⟨(congrArg Prod.snd e).symm, Or.inl ⟨hw, (congrArg Prod.fst e).symm⟩⟩

/-! ## Facts for `unmap` -/

/-- `va & !(PAGE_SIZE - 1)` (`mmu.rs:496`). -/
theorem pageAlign_val {c : Ctx} {t va : UInt64} (ht : Rust.sub c.ov (PAGE_SIZE c) (1 : UInt64) = .ok t) :
    (va &&& ~~~t).toNat = 4096 * (va.toNat / 4096) := by
  have e : t = PAGE_SIZE c - 1 := sub_ok_eq ht
  have et : t.toNat = 4095 := by
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h2 : (PAGE_SIZE c).toNat = 4096 := rfl
    rw [e, PtOs.Frame.u64_sub (by rw [h1, h2]; decide), h1, h2]
  show va.toNat &&& (UInt64.size - 1 - t.toNat) = _
  rw [et]
  have hm : UInt64.size - 1 - 4095 = 0 + 2 ^ 12 * (2 ^ 52 - 1) := by decide
  have hv : va.toNat = va.toNat % 2 ^ 12 + 2 ^ 12 * (va.toNat / 2 ^ 12) := (Nat.mod_add_div _ _).symm
  have hlt : va.toNat / 2 ^ 12 < 2 ^ 52 := by
    have : va.toNat < 2 ^ 64 := va.toBitVec.isLt
    have e64 : (2 : Nat) ^ 64 = 2 ^ 12 * 2 ^ 52 := Nat.pow_add 2 12 52
    rw [e64] at this
    exact Nat.div_lt_of_lt_mul this
  rw [hm, hv, land_split (Nat.mod_lt _ (Nat.two_pow_pos 12)) (Nat.two_pow_pos 12), Nat.land_zero, Nat.zero_add,
    land_low_mask hlt, ← hv]

theorem inWin_align {x : Nat} : InWin (4096 * (x / 4096)) ↔ InWin x := by
  unfold InWin
  constructor
  · intro h; constructor <;> omega
  · intro h; constructor <;> omega

theorem vaJ_align (x : Nat) : vaJ (4096 * (x / 4096)) = vaJ x := by
  unfold vaJ
  omega

theorem vaK_align (x : Nat) : vaK (4096 * (x / 4096)) = vaK x := by
  unfold vaK
  omega

theorem u8ToU64_toNat (x : UInt8) : (Rust.u8ToU64 x).toNat = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.toNat_lt (by decide))

/-- The operand of `tlbi vae1is` in `tlb_flush_page` (`mmu.rs:244`) is the
model's `tlbiVal` of the page. -/
theorem flushArg_val {asid : UInt8} {va : UInt64} (hw : InWin va.toNat) (ha : va.toNat % 4096 = 0) :
    Rust.Arm.bv (((Rust.u8ToU64 asid) <<< (48 : UInt64)) ||| ((va >>> (12 : UInt64)) &&& (17592186044415 : UInt64))) =
      tlbiVal asid.toNat (pageNum (vaJ va.toNat) (vaK va.toNat)) := by
  unfold Rust.Arm.bv tlbiVal
  apply congrArg (BitVec.ofNat 64)
  have h1 : ((Rust.u8ToU64 asid) <<< (48 : UInt64)).toNat = 0 + 2 ^ 48 * asid.toNat := by
    rw [UInt64.toNat_shiftLeft, u8ToU64_toNat]
    show asid.toNat * 2 ^ 48 % 2 ^ 64 = _
    have := asid.toNat_lt
    have hs : UInt8.size = 256 := rfl
    rw [hs] at this
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h2 : ((va >>> (12 : UInt64)) &&& (17592186044415 : UInt64)).toNat = pageNum (vaJ va.toNat) (vaK va.toNat) + 2 ^ 48 * 0 := by
    show (va.toNat >>> 12) &&& (2 ^ 44 - 1) = _
    rw [land_mod, Nat.shiftRight_eq]
    unfold InWin at hw
    unfold pageNum vaJ vaK
    have p9 : (2 : Nat) ^ 9 = 512 := rfl
    have p12 : (2 : Nat) ^ 12 = 4096 := rfl
    have p44 : (2 : Nat) ^ 44 = 17592186044416 := rfl
    have p48 : (2 : Nat) ^ 48 = 281474976710656 := rfl
    have hu : PtOs.USER_L1_INDEX = 256 := rfl
    rw [p9, p12, p44, p48, hu]
    omega
  show (((Rust.u8ToU64 asid) <<< (48 : UInt64)).toNat ||| ((va >>> (12 : UInt64)) &&& (17592186044415 : UInt64)).toNat) = _
  have hlt : pageNum (vaJ va.toNat) (vaK va.toNat) < 2 ^ 48 :=
    Nat.lt_of_lt_of_le (pageNum_lt (vaJ_lt _) (vaK_lt _)) (Nat.pow_le_pow_right (by decide))
  rw [h1, h2, lor_split (Nat.two_pow_pos 48) hlt, Nat.zero_lor, Nat.lor_zero]

/-- `free_frame` returns only for a frame that was live; it frees it and
writes only its first word (the free-list link). -/
theorem free_frame_spec {c : Frame.Ctx} (hc : Frame.CtxOk c) {st st' : Frame.St} {pa : UInt64} {u : Unit}
    (hp : Frame.PoolInv c st.POOL) (h : Frame.free_frame c pa st = .ok (u, st')) :
    Frame.FreePost c st.POOL st'.POOL pa.toNat ∧ (∀ x, x < pa.toNat ∨ pa.toNat + 8 ≤ x → st'.mem x = st.mem x) ∧
      ∃ r, Frame.try_free_frame c pa st = .ok (r, st') := by
  cases u
  have hpost := (Frame.free_frame_ok hc hp h).2
  unfold Frame.free_frame at h
  obtain ⟨x, h1, h2⟩ := Rust.bind_eq_ok h
  obtain ⟨r, st1⟩ := x
  have hst : st1 = st' := by
    cases r with
    | ok u => exact congrArg Prod.snd (Rust.ok_inj h2)
    | err e => cases e <;> exact (Rust.ok_ne_panic h2.symm).elim
  rw [hst] at h1
  exact ⟨hpost, fun x hx => Frame.try_free_frame_mem h1 x (Or.inr hx), r, h1⟩

/-- A frame `Sys.unmap` frees is not one translation depends on. -/
theorem unmap_not_protected {σ : Sys} {p : Nat} {P : Proc} {j k f y : Nat} (hi : Inv σ) (hf : σ.owner f = .user p)
    (hy : Protected (σ.unmap p P j k f) y) : y ≠ f := by
  intro e
  rw [e] at hy
  have hk : ∀ g, σ.owner g = .kernel → f ≠ g := fun g hg ef => by rw [ef, hg] at hf; cases hf
  rcases hy with h1 | h1 | h1 | h1
  · exact hk _ hi.kl1_own h1
  · exact hk _ hi.kl2_own h1
  · exact hk _ hi.kl3_own h1
  · have e2 : (σ.unmap p P j k f).owner f = .free := upd_eq _ _ _
    rw [e2] at h1
    cases h1

theorem same_frame {a b : Nat} (ha : a % 4096 = 0) (hb : b % 4096 = 0) (h : b / 4096 = a / 4096) : b = a := by omega

theorem aligned_eq {a : Nat} (h : a % 4096 = 0) : a = a / 4096 * 4096 := by omega

theorem mul_page_aligned (x : Nat) : 4096 * (x / 4096) % 4096 = 0 := by omega

theorem outside_frame {x f : Nat} (h : x / 4096 ≠ f) : x < f * 4096 ∨ f * 4096 + 8 ≤ x := by omega

/-- Nothing changes: the state relation still holds of the machine state
`after [] s st`. -/
theorem rel_same {c : Ctx} {σ : Sys} {st : St} {s : State} (hr : Rel c σ st s) :
    Steps σ s σ (after [] s st) ∧ Rel c σ st (after [] s st) := by
  have hs : Steps σ s σ (after [] s st) :=
    Steps.step (KStep.other (s' := after [] s st) rfl rfl rfl rfl (fun x _ => by rw [hr.mem]; rfl)) (Steps.refl _ _)
  exact ⟨hs, ⟨steps_good hr.good hs, rfl, hr.pool, hr.coupled, hr.live, hr.asids, hr.boot⟩⟩

/-- Runs compose. -/
theorem steps_trans {σ1 σ2 σ3 : Sys} {s1 s2 s3 : State} (h1 : Steps σ1 s1 σ2 s2) (h2 : Steps σ2 s2 σ3 s3) :
    Steps σ1 s1 σ3 s3 := by
  induction h1 with
  | refl => exact h2
  | step k _ ih => exact Steps.step k (ih h2)

/-- Nothing the model sees changes. -/
theorem rel_keep {c : Ctx} {σ : Sys} {st st1 : St} {s : State} (hr : Rel c σ st s) (hpool : st1.POOL = st.POOL)
    (hmem : st1.mem = st.mem) (hasids : st1.ASIDS = st.ASIDS) :
    Steps σ s σ (after [] s st1) ∧ Rel c σ st1 (after [] s st1) := by
  have hs : Steps σ s σ (after [] s st1) :=
    Steps.step (KStep.other (s' := after [] s st1) rfl rfl rfl rfl (fun x _ => by rw [hr.mem, ← hmem]; rfl)) (Steps.refl _ _)
  exact ⟨hs, ⟨steps_good hr.good hs, rfl, by rw [hpool]; exact hr.pool, by rw [hpool]; exact hr.coupled,
    by rw [hpool]; exact hr.live, by rw [hasids]; exact hr.asids, hr.boot⟩⟩

/-- A frame `alloc_frame` hands out is `Live`, and so stays every frame
that was: `OwnedLive` holds of a model step that gives that frame an
owner and changes no other. -/
theorem ownedLive_alloc {c : Frame.Ctx} {p p' : Frame.Pool} {σ σ' : Sys} {a : UInt64} {t : Nat} (hl : OwnedLive c p σ)
    (hp : Frame.PoolInv c p) (hf : Frame.Free c p a.toNat) (hpost : Frame.AllocPost c p p' a.toNat)
    (ha : a.toNat = t * 4096) (hσ : ∀ x, x ≠ t → σ'.owner x = σ.owner x) : OwnedLive c p' σ' := by
  intro x q hx
  by_cases e : x = t
  · rw [e, ← ha]
    exact Frame.AllocPost.live hp hf hpost
  · rw [hσ x e] at hx
    exact Frame.AllocPost.live_other hp hpost (hl x q hx)

/-- Freeing frame `f` keeps `OwnedLive` for a model in which `f` belongs
to no address space and no other frame gained an owner. -/
theorem ownedLive_free {c : Frame.Ctx} {p p' : Frame.Pool} {σ σ' : Sys} {a : UInt64} {f : Nat} (hl : OwnedLive c p σ)
    (hp : Frame.PoolInv c p) (hpost : Frame.FreePost c p p' a.toNat) (ha : a.toNat = f * 4096)
    (hσ : ∀ x q, (σ'.owner x).belongs q = true → x ≠ f ∧ (σ.owner x).belongs q = true) : OwnedLive c p' σ' := by
  intro x q hx
  obtain ⟨hne, hx'⟩ := hσ x q hx
  refine Frame.FreePost.live_other hp hpost (hl x q hx') ?_
  rw [ha]
  intro e
  exact hne (by omega)

theorem add_ok_eq {ov : Rust.Overflow} {a b r : UInt64} (h : Rust.add ov a b = .ok r) : r = a + b := by
  unfold Rust.add at h
  by_cases h1 : a.toNat + b.toNat < UInt64.size
  · rw [if_pos h1] at h
    exact (Rust.ok_inj h).symm
  · rw [if_neg h1] at h
    cases ov with
    | panic => exact (Rust.ok_ne_panic h.symm).elim
    | wrap => exact (Rust.ok_inj h).symm

/-- The counter after `pages += 1` on a page that was not mapped. -/
theorem pages_inc {ov : Rust.Overflow} {n r : UInt64} {pages : Nat → Nat → Option (Nat × Perms)} {j k : Nat}
    {v : Nat × Perms} (hn : n.toNat = pageCount pages) (h : Rust.add ov n 1 = .ok r) (hj : j < 512) (hk : k < 512)
    (hnone : pages j k = .none) : r.toNat = pageCount (upd2 pages j k (.some v)) := by
  rw [add_ok_eq h]
  have hc := pageCount_upd2 pages hj hk (.some v)
  rw [hnone] at hc
  have hle := pageCount_le pages
  have e1 : (1 : UInt64).toNat = 1 := rfl
  rw [Frame.u64_add (by rw [e1]; omega), e1, hn]
  have e2 : present (.none : Option (Nat × Perms)) = 0 := rfl
  have e3 : present (.some v) = 1 := rfl
  rw [e2, e3] at hc
  omega

/-- The counter after `pages -= 1` on a page that was mapped. -/
theorem pages_dec {ov : Rust.Overflow} {n r : UInt64} {pages : Nat → Nat → Option (Nat × Perms)} {j k : Nat}
    {v : Nat × Perms} (hn : n.toNat = pageCount pages) (h : Rust.sub ov n 1 = .ok r) (hj : j < 512) (hk : k < 512)
    (hsome : pages j k = .some v) : r.toNat = pageCount (upd2 pages j k .none) := by
  rw [sub_ok_eq h]
  have hc := pageCount_upd2 pages hj hk .none
  rw [hsome] at hc
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e2 : present (.none : Option (Nat × Perms)) = 0 := rfl
  have e3 : present (.some v) = 1 := rfl
  rw [e2, e3] at hc
  rw [Frame.u64_sub (by rw [e1, hn]; omega), e1, hn]
  omega

/-! ## Frames from the allocator -/

theorem writeBytes_val {m m' : Rust.Mem} {a n : UInt64} {b : UInt8} (h : Rust.writeBytes m a b n = .ok m') :
    ∀ x, a.toNat ≤ x → x < a.toNat + n.toNat → m' x = b := by
  unfold Rust.writeBytes at h
  by_cases h0 : a.toNat = 0
  · rw [if_pos h0] at h
    exact (Rust.ok_ne_ub h.symm).elim
  rw [if_neg h0] at h
  by_cases h1 : a.toNat + n.toNat ≤ UInt64.size
  · rw [if_pos h1] at h
    intro x hx1 hx2
    rw [← Rust.ok_inj h]
    exact if_pos ⟨hx1, hx2⟩
  · rw [if_neg h1] at h
    exact (Rust.ok_ne_ub h.symm).elim

/-- `alloc_frame` zeroes the frame it returns (`src/mem/frame.rs:138`). -/
theorem alloc_frame_zero {c : Frame.Ctx} {st st' : Frame.St} {a : UInt64} (h : Frame.alloc_frame c st = .ok (Option.some a, st')) :
    ∀ x, a.toNat ≤ x → x < a.toNat + 4096 → st'.mem x = 0 := by
  unfold Frame.alloc_frame at h
  by_cases h0 : st.POOL.free_list ≠ 0
  · rw [if_pos (decide_eq_true h0)] at h
    obtain ⟨t, _, h1⟩ := Rust.bind_eq_ok h
    obtain ⟨t3, _, h2⟩ := Rust.bind_eq_ok h1
    cases t3 with
    | false =>
      rw [if_neg (show ¬(false = true) from fun e => by cases e)] at h2
      exact (Rust.ok_ne_panic h2.symm).elim
    | true =>
      rw [if_pos rfl] at h2
      obtain ⟨_, _, h3⟩ := Rust.bind_eq_ok h2
      obtain ⟨_, _, h4⟩ := Rust.bind_eq_ok h3
      obtain ⟨_, _, h5⟩ := Rust.bind_eq_ok h4
      obtain ⟨m, hm, h6⟩ := Rust.bind_eq_ok h5
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h6)
      have ha : st.POOL.free_list = a := congrArg (fun (x : Option UInt64 × Frame.St) => Option.getD x.1 0) (Rust.ok_inj h6)
      subst hst
      subst ha
      intro x hx1 hx2
      exact writeBytes_val hm x hx1 (by rw [Frame.frame_size]; exact hx2)
  · rw [if_neg (fun e => h0 (of_decide_eq_true e))] at h
    by_cases hb : st.POOL.bump < st.POOL.«end»
    · rw [if_pos (decide_eq_true hb)] at h
      obtain ⟨_, _, h1⟩ := Rust.bind_eq_ok h
      obtain ⟨_, _, h2⟩ := Rust.bind_eq_ok h1
      obtain ⟨_, _, h3⟩ := Rust.bind_eq_ok h2
      obtain ⟨m, hm, h4⟩ := Rust.bind_eq_ok h3
      have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h4)
      have ha : st.POOL.bump = a := congrArg (fun (x : Option UInt64 × Frame.St) => Option.getD x.1 0) (Rust.ok_inj h4)
      subst hst
      subst ha
      intro x hx1 hx2
      exact writeBytes_val hm x hx1 (by rw [Frame.frame_size]; exact hx2)
    · rw [if_neg (fun e => hb (of_decide_eq_true e))] at h
      have e : false = true := congrArg (fun (x : Option UInt64 × Frame.St) => Option.isSome x.1) (Rust.ok_inj h)
      cases e

theorem in_frame {x t : Nat} (h : x / 4096 = t) : t * 4096 ≤ x ∧ x < t * 4096 + 4096 := by omega

theorem not_in_frame {x t : Nat} (h : ¬(x / 4096 = t)) : x < t * 4096 ∨ t * 4096 + 4096 ≤ x := by omega

/-- After `alloc_frame` returns frame `t`, the model sees `t` zeroed and
nothing else changed. -/
theorem alloc_frame_table {c : Frame.Ctx} {st st' : Frame.St} {a : UInt64} {t : Nat}
    (h : Frame.alloc_frame c st = .ok (Option.some a, st')) (ha : a.toNat = t * 4096) :
    armMem st'.mem = writeTable (armMem st.mem) t (fun _ => 0) := by
  funext x
  unfold armMem writeTable
  by_cases hx : x.toNat / 4096 = t
  · rw [if_pos hx]
    have hr := in_frame hx
    rw [← ha] at hr
    rw [alloc_frame_zero h x.toNat hr.1 hr.2]
    show BitVec.ofNat 8 0 = BitVec.ofNat 8 (0 >>> (8 * (x.toNat % 8)))
    rw [Nat.shiftRight_eq, Nat.zero_div]
  · rw [if_neg hx]
    have hr := not_in_frame hx
    rw [← ha] at hr
    rw [Frame.alloc_frame_mem h x.toNat hr]

/-- After `alloc_frame` hands out `a`, the frame `a / 4096` is free in the
model and nothing the allocator still considers free is in it. -/
theorem coupled_take {c : Frame.Ctx} (hc : Frame.CtxOk c) {st st' : Frame.St} {a : UInt64} {σ σ' : Sys}
    (hp : Frame.PoolInv c st.POOL) (h : Frame.alloc_frame c st = .ok (Option.some a, st'))
    (hcp : Frame.Coupled c st'.POOL σ)
    (hσ : ∀ x, σ'.owner x ≠ σ.owner x → x = a.toNat / 4096) : Frame.Coupled c st'.POOL σ' := by
  obtain ⟨hf, hpost⟩ := Frame.alloc_frame_some hc hp h
  have hl := Frame.AllocPost.live hp hf hpost
  refine Frame.coupled_model hcp (fun x hx hx' b hb e => ?_)
  have hxa : x = a.toNat / 4096 := hσ x (fun e2 => hx' (by rw [e2]; exact hx))
  have hal : a.toNat % 4096 = 0 := hf.1.1
  have hbl : b % 4096 = 0 := hb.1.1
  have eb : b = a.toNat := by
    rw [hxa] at e
    exact same_frame hal hbl e
  rw [eb] at hb
  exact Frame.Live.not_free hl hb

/-! ## The page descriptor `map` writes -/

/-- The attribute bits `map` or-s into a page descriptor
(`mmu.rs:474-482`), for permissions that are not both W and X. -/
theorem pageFlags_val (w x : Bool) (hwx : (w && x) = false) :
    3 ||| (4 ||| (768 ||| (1024 ||| (2048 ||| (9007199254740992 ||| ((if w = true then 64 else 192) |||
      (if x = true then 0 else 18014398509481984))))))) =
      bitsVal (pageLo ⟨w, x⟩) + 2 ^ 12 * (2 ^ 36 * (16 * bitsVal (pageHi ⟨w, x⟩))) := by
  cases w <;> cases x
  · show 3 ||| (4 ||| (768 ||| (1024 ||| (2048 ||| (9007199254740992 ||| (192 ||| 18014398509481984)))))) = _
    rw [lit_bits 3 (by decide), lit_bits 4 (by decide), lit_bits 768 (by decide), lit_bits 1024 (by decide),
      lit_bits 2048 (by decide), lit_bits 9007199254740992 (by decide), lit_bits 192 (by decide),
      lit_bits 18014398509481984 (by decide), lor_bitsVal, lor_bitsVal, lor_bitsVal, lor_bitsVal, lor_bitsVal, lor_bitsVal,
      lor_bitsVal]
    decide
  · show 3 ||| (4 ||| (768 ||| (1024 ||| (2048 ||| (9007199254740992 ||| (192 ||| 0)))))) = _
    rw [Nat.lor_zero, lit_bits 3 (by decide), lit_bits 4 (by decide), lit_bits 768 (by decide), lit_bits 1024 (by decide),
      lit_bits 2048 (by decide), lit_bits 9007199254740992 (by decide), lit_bits 192 (by decide),
      lor_bitsVal, lor_bitsVal, lor_bitsVal, lor_bitsVal, lor_bitsVal, lor_bitsVal]
    decide
  · show 3 ||| (4 ||| (768 ||| (1024 ||| (2048 ||| (9007199254740992 ||| (64 ||| 18014398509481984)))))) = _
    rw [lit_bits 3 (by decide), lit_bits 4 (by decide), lit_bits 768 (by decide), lit_bits 1024 (by decide),
      lit_bits 2048 (by decide), lit_bits 9007199254740992 (by decide), lit_bits 64 (by decide),
      lit_bits 18014398509481984 (by decide), lor_bitsVal, lor_bitsVal, lor_bitsVal, lor_bitsVal, lor_bitsVal, lor_bitsVal,
      lor_bitsVal]
    decide
  · cases hwx

/-- The descriptor `map` computes for frame `f` (`mmu.rs:474-482`) is the
model's `pageDesc f`. -/
theorem pageEntry_val {c : Ctx} {pa : UInt64} {f : Nat} (perms : PagePerms) (hpa : pa.toNat = f * 4096) (hf : f < 2 ^ 36)
    (hwx : (perms.write && perms.exec) = false) :
    ((((((((pa ||| (VALID_PAGE c)) ||| (ATTR_NORMAL c)) ||| (SH_INNER c)) ||| (AF c)) ||| (NG c)) ||| (PXN c)) |||
      (if perms.write = true then (AP_EL0_RW c) else (AP_EL0_RO c))) |||
      (if perms.exec = true then (0 : UInt64) else (UXN c))).toNat = (pageDesc f ⟨perms.write, perms.exec⟩).toNat := by
  have hap : (if perms.write = true then (AP_EL0_RW c) else (AP_EL0_RO c)).toNat = if perms.write = true then 64 else 192 := by
    cases perms.write <;> rfl
  have hux : (if perms.exec = true then (0 : UInt64) else (UXN c)).toNat = if perms.exec = true then 0 else 18014398509481984 := by
    cases perms.exec
    · show ((1 : UInt64) <<< (54 : UInt64)).toNat = _
      rw [UInt64.toNat_shiftLeft]
      decide
    · rfl
  have hpxn : (PXN c).toNat = 9007199254740992 := by
    show ((1 : UInt64) <<< (53 : UInt64)).toNat = _
    rw [UInt64.toNat_shiftLeft]
    decide
  have h1 : (VALID_PAGE c).toNat = 3 := rfl
  have h2 : (ATTR_NORMAL c).toNat = 4 := by
    show ((1 : UInt64) <<< (2 : UInt64)).toNat = _
    rw [UInt64.toNat_shiftLeft]
    decide
  have h3 : (SH_INNER c).toNat = 768 := by
    show ((3 : UInt64) <<< (8 : UInt64)).toNat = _
    rw [UInt64.toNat_shiftLeft]
    decide
  have h4 : (AF c).toNat = 1024 := by
    show ((1 : UInt64) <<< (10 : UInt64)).toNat = _
    rw [UInt64.toNat_shiftLeft]
    decide
  have h5 : (NG c).toNat = 2048 := by
    show ((1 : UInt64) <<< (11 : UInt64)).toNat = _
    rw [UInt64.toNat_shiftLeft]
    decide
  show ((((((((pa.toNat ||| (VALID_PAGE c).toNat) ||| (ATTR_NORMAL c).toNat) ||| (SH_INNER c).toNat) ||| (AF c).toNat) |||
    (NG c).toNat) ||| (PXN c).toNat) ||| (if perms.write = true then (AP_EL0_RW c) else (AP_EL0_RO c)).toNat) |||
    (if perms.exec = true then (0 : UInt64) else (UXN c)).toNat) = _
  rw [hap, hux, hpxn, h1, h2, h3, h4, h5, Nat.lor_assoc, Nat.lor_assoc, Nat.lor_assoc, Nat.lor_assoc, Nat.lor_assoc,
    Nat.lor_assoc, Nat.lor_assoc, pageFlags_val _ _ hwx, hpa, Nat.mul_comm, or_desc hf (pageLo_lt _), pageDesc_toNat _ hf]

/-! ## `AddressSpace::pte` with `alloc` -/

/-- `l3 | VALID_TABLE` for an aligned `l3` is the model's table
descriptor. -/
theorem tableEntry_val {c : Ctx} {l3 : UInt64} {t : Nat} (hl : l3.toNat = t * 4096) (ht : t < 2 ^ 36) :
    (l3 ||| VALID_TABLE c).toNat = 3 + 2 ^ 12 * (t + 2 ^ 36 * 0) := by
  show l3.toNat ||| 3 = _
  have e : (3 : Nat) = 3 + 2 ^ 12 * (2 ^ 36 * 0) := rfl
  rw [hl, Nat.mul_comm, e, or_desc ht (by decide)]

/-- `pte(va, true)` (`mmu.rs:434-456`): as `pte_read`, except that an
empty L2 entry gets a fresh L3 table from `alloc_frame` (the model's step
`allocL3`), or `OutOfMemory` if there is none. -/
theorem pte_alloc_rel {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st st1 : St} {s : State} {self : AddressSpace}
    {va : UInt64} {r : Rust.Result (Option UInt64) VmError} {p : Nat} {P : Proc}
    (hr : Rel c σ st s) (hh : Handle σ p P self) (h : AddressSpace.pte c self va true st = .ok (r, st1)) :
    st1.asm = st.asm ∧ st1.ASIDS = st.ASIDS ∧ ∃ (σ1 : Sys) (P1 : Proc), Steps σ s σ1 (after [] s st1) ∧
      Rel c σ1 st1 (after [] s st1) ∧ Handle σ1 p P1 self ∧ P1.pages = P.pages ∧
      ((σ1 = σ ∧ P1 = P) ∨ ∃ t, AllocL3Pre σ p P (vaJ va.toNat) t ∧ σ1 = σ.allocL3 p P (vaJ va.toNat) t ∧
        P1 = P.setL3 (vaJ va.toNat) t) ∧
      (∀ a, r = .ok (.some a) → InWin va.toNat ∧ ∃ t, P1.l3 (vaJ va.toNat) = .some t ∧
        a.toNat = t * 4096 + vaK va.toNat * 8) ∧
      (∀ e, r = .err e → (e = .BadAddress ∧ ¬InWin va.toNat) ∨ e = .OutOfMemory) ∧
      (r = .ok .none → False) := by
  have ok := hr.good.inv.procs p P hh.live
  have hsm := hr.good.smem p P hh.live
  rw [hr.mem] at hsm
  unfold AddressSpace.pte at h
  rw [win_check] at h
  by_cases hw : InWin va.toNat
  · rw [win_true hw, if_neg (fun e => by cases e)] at h
    obtain ⟨off, hoff, h1⟩ := Rust.bind_eq_ok h
    have hoffv : off.toNat = va.toNat - 274877906944 := by
      rw [sub_ok_eq hoff, PtOs.Frame.u64_sub (by rw [userBase_toNat]; exact hw.1), userBase_toNat]
    obtain ⟨x2, hx, h2⟩ := Rust.bind_eq_ok h1
    obtain ⟨r2, st2⟩ := x2
    obtain ⟨hst2, hr2⟩ := l2_spec hsm hh.l1 ok.l2_lt hx
    rw [hst2] at h2
    obtain ⟨l2e, hl2e, h3⟩ := Rust.bind_eq_ok h2
    have hl2e' := ptrAdd_ok hl2e
    rw [hr2, l2i_val hoffv] at hl2e'
    obtain ⟨v, hv, h4⟩ := Rust.bind_eq_ok h3
    have hd := (readUsize_desc hv).1
    have ea : P.l2 * 4096 + 8 * vaJ va.toNat = P.l2 * 4096 + vaJ va.toNat * 8 := by rw [Nat.mul_comm 8]
    rw [hl2e', ea, hsm.l2 _ (vaJ_lt _)] at hd
    have hvn := toNat_of_bv hd
    cases hj : P.l3 (vaJ va.toNat) with
    | some t =>
      have ht36 := ok.l3_lt _ _ hj
      rw [hj, l2DescOf_some, l3TableDesc_toNat ht36] at hvn
      have hne : ¬((v &&& (1 : UInt64)) = 0) := fun e => by
        have e2 := congrArg UInt64.toNat e
        rw [valid_val hvn (by decide)] at e2
        cases e2
      rw [decide_eq_false hne, if_neg (fun e => by cases e)] at h4
      obtain ⟨tb, htb, h5⟩ := Rust.bind_eq_ok h4
      obtain ⟨a, ha, h6⟩ := Rust.bind_eq_ok h5
      have htb' : tb.toNat = t * 4096 := by
        unfold table at htb
        rw [← Rust.ok_inj htb]
        exact table_val hvn (by decide) ht36
      have ha' := ptrAdd_ok ha
      rw [htb', l3i_val hoffv, Nat.mul_comm 8] at ha'
      have e6 := Rust.ok_inj h6
      have er : Rust.Result.ok (Option.some a) = r := congrArg Prod.fst e6
      have est : st = st1 := congrArg Prod.snd e6
      subst er
      subst est
      obtain ⟨hs, hr'⟩ := rel_keep hr rfl rfl rfl
      refine ⟨rfl, rfl, σ, P, hs, hr', hh, rfl, Or.inl ⟨rfl, rfl⟩, (fun a' ea' => ⟨hw, t, hj, ?_⟩), (fun e ee => by cases ee),
        (fun ee => by cases ee)⟩
      have ea2 : a = a' := by cases ea'; rfl
      rw [← ea2]
      exact ha'
    | none =>
      rw [hj] at hvn
      have hv0 : v = 0 := u64_eq hvn
      subst hv0
      have hc1 : decide (((0 : UInt64) &&& (1 : UInt64)) = 0) = true := rfl
      rw [if_pos hc1, if_neg (fun e => by cases e)] at h4
      obtain ⟨t4, ht4, h5⟩ := Rust.bind_eq_ok h4
      obtain ⟨o, fs⟩ := t4
      cases o with
      | none =>
        have hfs := (Frame.alloc_frame_none ht4).1
        have e5 := Rust.ok_inj h5
        have er : Rust.Result.err VmError.OutOfMemory = r := congrArg Prod.fst e5
        have est : ({ st with POOL := fs.POOL, mem := fs.mem } : St) = st1 := congrArg Prod.snd e5
        subst er
        subst est
        obtain ⟨hs, hr'⟩ := rel_keep (st1 := { st with POOL := fs.POOL, mem := fs.mem }) hr (by rw [hfs]) (by rw [hfs]) rfl
        exact ⟨rfl, rfl, σ, P, hs, hr', hh, rfl, Or.inl ⟨rfl, rfl⟩, (fun a ea => by cases ea), (fun e ee => Or.inr (by cases ee; rfl)),
          (fun ee => by cases ee)⟩
      | some l3a =>
        have hp0 : Frame.PoolInv c.frame ({ POOL := st.POOL, mem := st.mem } : Frame.St).POOL := hr.pool
        have hcp0 : Frame.Coupled c.frame ({ POOL := st.POOL, mem := st.mem } : Frame.St).POOL σ := hr.coupled
        obtain ⟨hfree, ht36, hal, hcp1⟩ := Frame.alloc_coupled hc hp0 hcp0 ht4
        have pre := (Frame.allocL3Pre_of_alloc hc hp0 hcp0 ht4 hh.live hj (vaJ_lt _)).1
        obtain ⟨hf1, hpost1⟩ := Frame.alloc_frame_some hc hp0 ht4
        have hp1 := Frame.AllocPost.inv hp0 hf1 hpost1
        have hl3a : l3a.toNat = l3a.toNat / 4096 * 4096 := aligned_eq hal
        obtain ⟨m, hm, h6⟩ := Rust.bind_eq_ok h5
        obtain ⟨tb, htb, h7⟩ := Rust.bind_eq_ok h6
        obtain ⟨a, ha, h8⟩ := Rust.bind_eq_ok h7
        have he1 := tableEntry_val (c := c) hl3a ht36
        have htb' : tb.toNat = l3a.toNat / 4096 * 4096 := by
          unfold table at htb
          rw [← Rust.ok_inj htb]
          exact table_val he1 (by decide) ht36
        have ha' := ptrAdd_ok ha
        rw [htb', l3i_val hoffv, Nat.mul_comm 8] at ha'
        have hbv : BitVec.ofNat 64 (l3a ||| VALID_TABLE c).toNat = l3TableDesc (l3a.toNat / 4096) := by
          apply BitVec.eq_of_toNat_eq
          rw [l3TableDesc_toNat ht36, BitVec.toNat_ofNat_of_lt (show (l3a ||| VALID_TABLE c).toNat < 2 ^ 64 from
            (l3a ||| VALID_TABLE c).toBitVec.isLt), he1]
        have hmem : armMem m = writeSlot (writeTable s.mem (l3a.toNat / 4096) (fun _ => 0)) P.l2 (vaJ va.toNat)
            (l3TableDesc (l3a.toNat / 4096)) := by
          rw [writeUsize_slot hm (hl2e'.trans ea) (vaJ_lt _), alloc_frame_table ht4 hl3a, hbv, hr.mem]
        have e8 := Rust.ok_inj h8
        have er : Rust.Result.ok (Option.some a) = r := congrArg Prod.fst e8
        have est : ({ st with POOL := fs.POOL, mem := m } : St) = st1 := congrArg Prod.snd e8
        subst er
        subst est
        have hs : Steps σ s (σ.allocL3 p P (vaJ va.toNat) (l3a.toNat / 4096))
            (after [] s ({ st with POOL := fs.POOL, mem := m } : St)) := by
          have e : after [] s ({ st with POOL := fs.POOL, mem := m } : St) =
              { s with mem := (writeSlot (writeTable s.mem (l3a.toNat / 4096) (fun _ => 0)) P.l2 (vaJ va.toNat)
                (l3TableDesc (l3a.toNat / 4096))) } := by
            show ({ s with mem := armMem m } : State) = _
            rw [hmem]
          rw [e]
          exact Steps.step (KStep.allocL3 pre) (Steps.refl _ _)
        have hlive2 : OwnedLive c.frame fs.POOL (σ.allocL3 p P (vaJ va.toNat) (l3a.toNat / 4096)) :=
          ownedLive_alloc hr.live hp0 hf1 hpost1 hl3a (fun x hx => upd_ne _ _ hx)
        have hcp2 : Frame.Coupled c.frame fs.POOL (σ.allocL3 p P (vaJ va.toNat) (l3a.toNat / 4096)) :=
          coupled_take hc hp0 ht4 hcp1 (fun x hx => by
            by_cases e : x = l3a.toNat / 4096
            · exact e
            · exact absurd (upd_ne _ _ e) hx)
        refine ⟨rfl, rfl, σ.allocL3 p P (vaJ va.toNat) (l3a.toNat / 4096), P.setL3 (vaJ va.toNat) (l3a.toNat / 4096), hs,
          ⟨steps_good hr.good hs, rfl, hp1, hcp2, hlive2, hr.asids, hr.boot⟩, ⟨upd_eq _ _ _, hh.l1, hh.asid, hh.pages⟩, rfl,
          Or.inr ⟨_, pre, rfl, rfl⟩, fun a' ea' => ⟨hw, l3a.toNat / 4096, upd_eq _ _ _, ?_⟩, (fun e ee => by cases ee),
          (fun ee => by cases ee)⟩
        have ea2 : a = a' := by cases ea'; rfl
        rw [← ea2]
        exact ha'
  · rw [win_false hw, if_pos rfl] at h
    have e := Rust.ok_inj h
    have er : Rust.Result.err VmError.BadAddress = r := congrArg Prod.fst e
    have est : st = st1 := congrArg Prod.snd e
    subst er
    subst est
    obtain ⟨hs, hr'⟩ := rel_keep hr rfl rfl rfl
    exact ⟨rfl, rfl, σ, P, hs, hr', hh, rfl, Or.inl ⟨rfl, rfl⟩, (fun a ea => by cases ea),
      (fun e ee => Or.inl ⟨by cases ee; rfl, hw⟩), (fun ee => by cases ee)⟩

/-! ## `AddressSpace::unmap` -/

/-- What `unmap_refines` concludes about a call `self.unmap(va)` that
returned `b`, leaving `self'` and `st'`. -/
def UnmapPost (c : Ctx) (σ : Sys) (st : St) (s : State) (va : UInt64) (p : Nat) (P : Proc) (b : Bool)
    (self' : AddressSpace) (st' : St) : Prop :=
  ∃ (σ' : Sys) (P' : Proc) (ins : List Rust.Arm.Insn), st'.asm = st.asm ++ ins ∧ st'.ASIDS = st.ASIDS ∧
    Steps σ s σ' (after ins s st') ∧ Rel c σ' st' (after ins s st') ∧ Handle σ' p P' self' ∧
    (b = false → σ' = σ ∧ ins = [] ∧ (InWin va.toNat → P.pages (vaJ va.toNat) (vaK va.toNat) = .none)) ∧
    (b = true → InWin va.toNat ∧ ∃ (f : Nat) (r : Perms) (x : UInt64),
      UnmapPre σ p P (vaJ va.toNat) (vaK va.toNat) f r ∧ σ' = σ.unmap p P (vaJ va.toNat) (vaK va.toNat) f ∧
      ins = [.dsbIshst, .tlbiVae1is x, .dsbIsh, .isb] ∧
      Rust.Arm.bv x = tlbiVal P.asid (pageNum (vaJ va.toNat) (vaK va.toNat)))

theorem unmapPost_none {c : Ctx} {σ : Sys} {st : St} {s : State} {self : AddressSpace} {va : UInt64} {p : Nat} {P : Proc}
    (hr : Rel c σ st s) (hh : Handle σ p P self) (hpg : InWin va.toNat → P.pages (vaJ va.toNat) (vaK va.toNat) = .none) :
    UnmapPost c σ st s va p P false self st := by
  obtain ⟨hs, hr'⟩ := rel_same hr
  refine ⟨σ, P, [], (List.append_nil _).symm, rfl, hs, hr', hh, fun _ => ⟨rfl, rfl, hpg⟩, fun e => ?_⟩
  cases e

/-- `AddressSpace::unmap` (`mmu.rs:495-510`) refines `Sys.unmap` and
`KStep.unmap`: if it returns `true`, the page `(vaJ va, vaK va)` was
mapped to some frame `f`, the model takes the step `unmap` (descriptor
cleared, `TLBI VAE1` of exactly the model's `tlbiVal` of the page and
ASID), and the frame goes back to the allocator; if it returns `false`,
nothing changes and the page was not mapped. -/
theorem unmap_refines {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st st' : St} {s : State}
    {self self' : AddressSpace} {va : UInt64} {b : Bool} {p : Nat} {P : Proc}
    (hr : Rel c σ st s) (hh : Handle σ p P self) (h : AddressSpace.unmap c self va st = .ok (b, self', st')) :
    UnmapPost c σ st s va p P b self' st' := by
  have ok := hr.good.inv.procs p P hh.live
  have hsm := hr.good.smem p P hh.live
  rw [hr.mem] at hsm
  unfold AddressSpace.unmap at h
  obtain ⟨t0, ht0, h1⟩ := Rust.bind_eq_ok h
  have hva1 := pageAlign_val (va := va) ht0
  have hj : vaJ (va &&& ~~~t0).toNat = vaJ va.toNat := by rw [hva1, vaJ_align]
  have hk : vaK (va &&& ~~~t0).toNat = vaK va.toNat := by rw [hva1, vaK_align]
  have hwin : InWin (va &&& ~~~t0).toNat ↔ InWin va.toNat := by rw [hva1]; exact inWin_align
  obtain ⟨x1, hx1, h2⟩ := Rust.bind_eq_ok h1
  obtain ⟨r1, st1⟩ := x1
  obtain ⟨hst1, hcase⟩ := pte_read hsm hh.l1 ok.l2_lt ok.l3_lt hx1
  rw [hj, hk] at hcase
  rw [hst1] at h2
  rcases hcase with ⟨hw, hr1⟩ | ⟨hw, hl3, hr1⟩ | ⟨hw, t, a, hl3, hr1, ha⟩
  · rw [hr1] at h2
    have e := Rust.ok_inj h2
    have eb : false = b := congrArg (fun x : Bool × AddressSpace × St => x.1) e
    have es : self = self' := congrArg (fun x : Bool × AddressSpace × St => x.2.1) e
    have est : st = st' := congrArg (fun x : Bool × AddressSpace × St => x.2.2) e
    subst eb
    subst es
    subst est
    exact unmapPost_none hr hh (fun hw' => absurd (hwin.mpr hw') hw)
  · rw [hr1] at h2
    have e := Rust.ok_inj h2
    have eb : false = b := congrArg (fun x : Bool × AddressSpace × St => x.1) e
    have es : self = self' := congrArg (fun x : Bool × AddressSpace × St => x.2.1) e
    have est : st = st' := congrArg (fun x : Bool × AddressSpace × St => x.2.2) e
    subst eb
    subst es
    subst est
    exact unmapPost_none hr hh (fun _ => pages_none_of_l3 ok hl3)
  · rw [hr1] at h2
    obtain ⟨v, hv, h3⟩ := Rust.bind_eq_ok h2
    have hd := (readUsize_desc hv).1
    rw [ha, hsm.l3 _ t hl3 _ (vaK_lt _)] at hd
    have hvn := toNat_of_bv hd
    cases hpg : P.pages (vaJ va.toNat) (vaK va.toNat) with
    | none =>
      rw [hpg] at hvn
      have hv0 : v = 0 := u64_eq hvn
      subst hv0
      have e := Rust.ok_inj h3
      have eb : false = b := congrArg (fun x : Bool × AddressSpace × St => x.1) e
      have es : self = self' := congrArg (fun x : Bool × AddressSpace × St => x.2.1) e
      have est : st = st' := congrArg (fun x : Bool × AddressSpace × St => x.2.2) e
      subst eb
      subst es
      subst est
      exact unmapPost_none hr hh (fun _ => hpg)
    | some fr =>
      obtain ⟨f, r⟩ := fr
      have hf36 := ok.page_lt _ _ f r hpg
      rw [hpg, pteOf_some, pageDesc_toNat r hf36] at hvn
      have hne : ¬((v &&& (1 : UInt64)) = 0) := fun e => by
        have e2 := congrArg UInt64.toNat e
        rw [valid_val hvn (pageLo_lt r), pageLo_valid] at e2
        cases e2
      rw [decide_eq_false hne, if_neg (fun e => by cases e)] at h3
      obtain ⟨m, hm, h4⟩ := Rust.bind_eq_ok h3
      obtain ⟨t3, ht3, h5⟩ := Rust.bind_eq_ok h4
      have e3 := Rust.ok_inj ht3
      have em : t3.2.mem = m := (congrArg (fun x : Unit × St => x.2.mem) e3).symm
      have epool : t3.2.POOL = st.POOL := (congrArg (fun x : Unit × St => x.2.POOL) e3).symm
      have easids : t3.2.ASIDS = st.ASIDS := (congrArg (fun x : Unit × St => x.2.ASIDS) e3).symm
      have easm : t3.2.asm = st.asm ++ [.dsbIshst, .tlbiVae1is (((Rust.u8ToU64 self.asid) <<< (48 : UInt64)) |||
          (((va &&& ~~~t0) >>> (12 : UInt64)) &&& (17592186044415 : UInt64))), .dsbIsh, .isb] :=
        (congrArg (fun x : Unit × St => x.2.asm) e3).symm
      obtain ⟨t4, ht4, h6⟩ := Rust.bind_eq_ok h5
      obtain ⟨u4, fs4⟩ := t4
      have hp3 : Frame.PoolInv c.frame ({ POOL := t3.2.POOL, mem := t3.2.mem } : Frame.St).POOL := by
        show Frame.PoolInv c.frame t3.2.POOL
        rw [epool]
        exact hr.pool
      obtain ⟨fpost, fmem, r4, htry⟩ := free_frame_spec hc hp3 ht4
      obtain ⟨t5, ht5, h7⟩ := Rust.bind_eq_ok h6
      have e7 := Rust.ok_inj h7
      have eb : true = b := congrArg (fun x : Bool × AddressSpace × St => x.1) e7
      have es : ({ self with pages := t5 } : AddressSpace) = self' := congrArg (fun x : Bool × AddressSpace × St => x.2.1) e7
      have est : ({ t3.2 with POOL := fs4.POOL, mem := fs4.mem } : St) = st' :=
        congrArg (fun x : Bool × AddressSpace × St => x.2.2) e7
      subst eb
      subst es
      subst est
      -- The model's step.
      have hpa : (v &&& ADDR_MASK c).toNat = f * 4096 := table_val hvn (pageLo_lt r) hf36
      have hown : σ.owner f = .user p := ok.page_own _ _ f r hpg
      have pre : UnmapPre σ p P (vaJ va.toNat) (vaK va.toNat) f r := ⟨hh.live, hpg⟩
      have hwm : armMem m = writeSlot s.mem t (vaK va.toNat) 0 := by
        rw [hr.mem]
        exact writeUsize_slot hm ha (vaK_lt _)
      have hw1 : InWin (va &&& ~~~t0).toNat := hw
      have hal : (va &&& ~~~t0).toNat % 4096 = 0 := by rw [hva1]; exact mul_page_aligned _
      have harg := flushArg_val (asid := self.asid) hw1 hal
      rw [hj, hk, hh.asid] at harg
      obtain ⟨X, hX⟩ : ∃ X : UInt64, X = (((Rust.u8ToU64 self.asid) <<< (48 : UInt64)) |||
          (((va &&& ~~~t0) >>> (12 : UInt64)) &&& (17592186044415 : UInt64))) := ⟨_, rfl⟩
      rw [← hX] at easm harg
      have hsteps : Steps σ s (σ.unmap p P (vaJ va.toNat) (vaK va.toNat) f)
          (after [.dsbIshst, .tlbiVae1is X, .dsbIsh, .isb] s ({ t3.2 with POOL := fs4.POOL, mem := fs4.mem } : St)) := by
        refine Steps.step (KStep.unmap pre hl3) (Steps.step (KStep.other (s' := after [.dsbIshst, .tlbiVae1is X, .dsbIsh, .isb] s
          ({ t3.2 with POOL := fs4.POOL, mem := fs4.mem } : St)) rfl rfl rfl ?_ ?_) (Steps.refl _ _))
        · show (tlbi .VAE1 (Rust.Arm.bv X) s).tlb = _
          rw [harg]
          rfl
        · intro x hx
          have hne' := unmap_not_protected hr.good.inv hown hx
          show armMem fs4.mem x = writeSlot s.mem t (vaK va.toNat) 0 x
          rw [← hwm]
          unfold armMem
          rw [fmem x.toNat (by rw [hpa]; exact outside_frame hne'), em]
      refine ⟨σ.unmap p P (vaJ va.toNat) (vaK va.toNat) f, P.setPage (vaJ va.toNat) (vaK va.toNat) .none, _, easm, easids,
        hsteps, ⟨steps_good hr.good hsteps, rfl, Frame.FreePost.inv hp3 fpost, ?_, ?_, ?_, hr.boot⟩,
        ⟨upd_eq _ _ _, hh.l1, hh.asid, pages_dec hh.pages ht5 (vaJ_lt _) (vaK_lt _) hpg⟩,
        (fun e => by cases e), fun _ => ⟨hwin.mp hw, f, r, _, pre, rfl, rfl, harg⟩⟩
      -- The allocator and the model still agree.
      have hcp : Frame.Coupled c.frame ({ POOL := t3.2.POOL, mem := t3.2.mem } : Frame.St).POOL
          (σ.unmap p P (vaJ va.toNat) (vaK va.toNat) f) := by
        show Frame.Coupled c.frame t3.2.POOL _
        rw [epool]
        refine Frame.coupled_model hr.coupled (fun y hy hy' => ?_)
        by_cases e : y = f
        · rw [e] at hy'
          exact absurd (upd_eq _ _ _) hy'
        · have e2 : (σ.unmap p P (vaJ va.toNat) (vaK va.toNat) f).owner y = σ.owner y := upd_ne _ _ e
          rw [e2] at hy'
          exact absurd hy hy'
      exact Frame.free_coupled hc hp3 hcp htry (by rw [hpa, Nat.mul_div_left _ (by decide)]; exact upd_eq _ _ _)
      · have hl3 : OwnedLive c.frame ({ POOL := t3.2.POOL, mem := t3.2.mem } : Frame.St).POOL σ := by
          show OwnedLive c.frame t3.2.POOL σ
          rw [epool]
          exact hr.live
        refine ownedLive_free hl3 hp3 fpost hpa (fun x q hx => ?_)
        by_cases e : x = f
        · rw [e] at hx
          have e2 : (σ.unmap p P (vaJ va.toNat) (vaK va.toNat) f).owner f = .free := upd_eq _ _ _
          rw [e2] at hx
          cases hx
        · have e2 : (σ.unmap p P (vaJ va.toNat) (vaK va.toNat) f).owner x = σ.owner x := upd_ne _ _ e
          rw [e2] at hx
          exact ⟨e, hx⟩
      · show AsidsOk t3.2.ASIDS σ
        rw [easids]
        exact hr.asids

/-! ## `AddressSpace::map` -/

/-- Why `map` may fail (`mmu.rs:461-493`). -/
def MapErr (va : UInt64) (perms : PagePerms) (P : Proc) (e : VmError) : Prop :=
  (e = .WriteExec ∧ (perms.write && perms.exec) = true) ∨
  (e = .BadAddress ∧ (¬InWin va.toNat ∨ va.toNat % 4096 ≠ 0)) ∨
  (e = .AlreadyMapped ∧ InWin va.toNat ∧ (∃ fr, P.pages (vaJ va.toNat) (vaK va.toNat) = .some fr)) ∨
  e = .OutOfMemory

/-- What `map` does to the model: first possibly `allocL3` (the L3 table
`pte` creates stays even if `map` then fails), then, on success, `mapLeaf`
of the returned frame. -/
def MapPost (c : Ctx) (σ : Sys) (st : St) (s : State) (va : UInt64) (perms : PagePerms) (p : Nat) (P : Proc)
    (r : Rust.Result UInt64 VmError) (self' : AddressSpace) (st' : St) : Prop :=
  ∃ (σ1 : Sys) (P1 : Proc) (σ' : Sys) (P' : Proc) (ins : List Rust.Arm.Insn), st'.asm = st.asm ++ ins ∧
    st'.ASIDS = st.ASIDS ∧ Steps σ s σ' (after ins s st') ∧ Rel c σ' st' (after ins s st') ∧ Handle σ' p P' self' ∧
    P1.pages = P.pages ∧
    ((σ1 = σ ∧ P1 = P) ∨ ∃ t, AllocL3Pre σ p P (vaJ va.toNat) t ∧ σ1 = σ.allocL3 p P (vaJ va.toNat) t ∧
      P1 = P.setL3 (vaJ va.toNat) t) ∧
    (∀ pa, r = .ok pa → ins = [.dsbIshst] ∧ InWin va.toNat ∧ va.toNat % 4096 = 0 ∧ ∃ f, pa.toNat = f * 4096 ∧
      MapLeafPre σ1 p P1 (vaJ va.toNat) (vaK va.toNat) f ⟨perms.write, perms.exec⟩ ∧
      σ' = σ1.mapLeaf p P1 (vaJ va.toNat) (vaK va.toNat) f ⟨perms.write, perms.exec⟩) ∧
    (∀ e, r = .err e → ins = [] ∧ σ' = σ1 ∧ P' = P1 ∧ MapErr va perms P e)

theorem mapPost_err {c : Ctx} {σ : Sys} {st : St} {s : State} {va : UInt64} {perms : PagePerms} {p : Nat} {P : Proc}
    {σ1 : Sys} {P1 : Proc} {st1 : St} {self : AddressSpace} {e : VmError} (hasm : st1.asm = st.asm)
    (hasids : st1.ASIDS = st.ASIDS) (hs : Steps σ s σ1 (after [] s st1)) (hr : Rel c σ1 st1 (after [] s st1))
    (hh : Handle σ1 p P1 self) (hpg : P1.pages = P.pages)
    (hcase : (σ1 = σ ∧ P1 = P) ∨ ∃ t, AllocL3Pre σ p P (vaJ va.toNat) t ∧ σ1 = σ.allocL3 p P (vaJ va.toNat) t ∧
      P1 = P.setL3 (vaJ va.toNat) t)
    (he : MapErr va perms P e) : MapPost c σ st s va perms p P (.err e) self st1 := by
  refine ⟨σ1, P1, σ1, P1, [], by rw [hasm, List.append_nil], hasids, hs, hr, hh, hpg, hcase, (fun pa ee => by cases ee),
    (fun e' ee => ?_)⟩
  cases ee
  exact ⟨rfl, rfl, rfl, he⟩

theorem isMultiple_page (c : Ctx) (va : UInt64) :
    Rust.isMultipleOf va (PAGE_SIZE c) = decide (va.toNat % 4096 = 0) := by
  unfold Rust.isMultipleOf
  have h2 : (PAGE_SIZE c).toNat = 4096 := rfl
  rw [h2, if_neg (show ¬((4096 : Nat) = 0) from by decide)]

theorem free_not_protected {σ : Sys} {f y : Nat} (hi : Inv σ) (hf : σ.owner f = .free) (hy : Protected σ y) : y ≠ f := by
  intro e
  rw [e] at hy
  have hk : ∀ g, σ.owner g = .kernel → f ≠ g := fun g hg ef => by rw [ef, hg] at hf; cases hf
  rcases hy with h1 | h1 | h1 | h1
  · exact hk _ hi.kl1_own h1
  · exact hk _ hi.kl2_own h1
  · exact hk _ hi.kl3_own h1
  · rw [hf] at h1
    cases h1

theorem outside_page {x a : Nat} (ha : a % 4096 = 0) (h : x / 4096 ≠ a / 4096) : x < a ∨ a + 4096 ≤ x := by omega

/-- Writing `map`'s descriptor into an L3 slot is the model's `writeSlot`
of `pageDesc`. -/
theorem write_page {c : Ctx} {mem m : Rust.Mem} {a pa : UInt64} {t k f : Nat} (perms : PagePerms)
    (hm : Rust.writeUsize mem a ((((((((pa ||| (VALID_PAGE c)) ||| (ATTR_NORMAL c)) ||| (SH_INNER c)) ||| (AF c)) |||
      (NG c)) ||| (PXN c)) ||| (if perms.write = true then (AP_EL0_RW c) else (AP_EL0_RO c))) |||
      (if perms.exec = true then (0 : UInt64) else (UXN c))) = .ok m)
    (ha : a.toNat = t * 4096 + k * 8) (hk : k < 512) (hpa : pa.toNat = f * 4096) (hf : f < 2 ^ 36)
    (hwx : (perms.write && perms.exec) = false) :
    armMem m = writeSlot (armMem mem) t k (pageDesc f ⟨perms.write, perms.exec⟩) := by
  rw [writeUsize_slot hm ha hk]
  have e : BitVec.ofNat 64 ((((((((pa ||| (VALID_PAGE c)) ||| (ATTR_NORMAL c)) ||| (SH_INNER c)) ||| (AF c)) |||
      (NG c)) ||| (PXN c)) ||| (if perms.write = true then (AP_EL0_RW c) else (AP_EL0_RO c))) |||
      (if perms.exec = true then (0 : UInt64) else (UXN c))).toNat = pageDesc f ⟨perms.write, perms.exec⟩ := by
    apply BitVec.eq_of_toNat_eq
    rw [pageEntry_val perms hpa hf hwx, BitVec.toNat_ofNat_of_lt (pageDesc f ⟨perms.write, perms.exec⟩).isLt]
  rw [e]


/-- `map` past its argument checks. -/
theorem map_aligned {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st st' : St} {s : State}
    {self self' : AddressSpace} {va : UInt64} {perms : PagePerms} {r : Rust.Result UInt64 VmError} {p : Nat} {P : Proc}
    (hr : Rel c σ st s) (hh : Handle σ p P self) (hwx : (perms.write && perms.exec) = false) (hal : va.toNat % 4096 = 0)
    (h : AddressSpace.map c self va perms st = .ok (r, self', st')) :
    MapPost c σ st s va perms p P r self' st' := by
  unfold AddressSpace.map at h
  rw [if_neg (fun e => by rw [hwx] at e; cases e), isMultiple_page, decide_eq_true hal, if_neg (fun e => by cases e)] at h
  obtain ⟨t1, ht1, h1⟩ := Rust.bind_eq_ok h
  obtain ⟨r1, st1⟩ := t1
  obtain ⟨hasm1, hasids1, σ1, P1, hs1, hr1, hh1, hpg1, hcase1, hok1, herr1, hnone1⟩ := pte_alloc_rel hc hr hh ht1
  cases r1 with
  | err e2 =>
    have e := Rust.ok_inj h1
    have er : Rust.Result.err e2 = r := congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.1) e
    have es : self = self' := congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.2.1) e
    have est : st1 = st' := congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.2.2) e
    subst er
    subst es
    subst est
    refine mapPost_err hasm1 hasids1 hs1 hr1 hh1 hpg1 hcase1 ?_
    rcases herr1 e2 rfl with ⟨eb, hw⟩ | eo
    · exact Or.inr (Or.inl ⟨eb, Or.inl hw⟩)
    · exact Or.inr (Or.inr (Or.inr eo))
  | ok x =>
    cases x with
    | none => exact (hnone1 rfl).elim
    | some a =>
      obtain ⟨hw, t, hl3, ha⟩ := hok1 a rfl
      have ok1 := hr1.good.inv.procs p P1 hh1.live
      have hsm := hr1.good.smem p P1 hh1.live
      obtain ⟨v, hv, h2⟩ := Rust.bind_eq_ok h1
      have hd := (readUsize_desc hv).1
      have hsm' : SpaceMem (armMem st1.mem) σ1.K P1.l1 P1.l2 P1.l3 P1.pages := hsm
      rw [ha, hsm'.l3 _ t hl3 _ (vaK_lt _)] at hd
      have hvn := toNat_of_bv hd
      cases hpg : P1.pages (vaJ va.toNat) (vaK va.toNat) with
      | some fr =>
        obtain ⟨f, rr⟩ := fr
        have hf36 := ok1.page_lt _ _ f rr hpg
        rw [hpg, pteOf_some, pageDesc_toNat rr hf36] at hvn
        have hne : (v &&& (1 : UInt64)) ≠ 0 := fun e => by
          have e2 := congrArg UInt64.toNat e
          rw [valid_val hvn (pageLo_lt rr), pageLo_valid] at e2
          cases e2
        rw [decide_eq_true hne, if_pos rfl] at h2
        have e := Rust.ok_inj h2
        have er : Rust.Result.err VmError.AlreadyMapped = r :=
          congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.1) e
        have es : self = self' := congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.2.1) e
        have est : st1 = st' := congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.2.2) e
        subst er
        subst es
        subst est
        exact mapPost_err hasm1 hasids1 hs1 hr1 hh1 hpg1 hcase1
          (Or.inr (Or.inr (Or.inl ⟨rfl, hw, ⟨(f, rr), by rw [← hpg1]; exact hpg⟩⟩)))
      | none =>
        rw [hpg] at hvn
        have hv0 : v = 0 := u64_eq hvn
        subst hv0
        have hc1 : decide (((0 : UInt64) &&& (1 : UInt64)) ≠ (0 : UInt64)) = false := rfl
        rw [hc1, if_neg (fun e => by cases e)] at h2
        obtain ⟨t4, ht4, h5⟩ := Rust.bind_eq_ok h2
        obtain ⟨o, fs⟩ := t4
        cases o with
        | none =>
          have hfs := (Frame.alloc_frame_none ht4).1
          have e5 := Rust.ok_inj h5
          have er : Rust.Result.err VmError.OutOfMemory = r :=
            congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.1) e5
          have es : self = self' := congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.2.1) e5
          have est : ({ st1 with POOL := fs.POOL, mem := fs.mem } : St) = st' :=
            congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.2.2) e5
          subst er
          subst es
          subst est
          obtain ⟨hs2, hr2⟩ := rel_keep (st1 := { st1 with POOL := fs.POOL, mem := fs.mem }) hr1 (by rw [hfs]) (by rw [hfs]) rfl
          exact mapPost_err hasm1 hasids1 (steps_trans hs1 hs2) hr2 hh1 hpg1 hcase1 (Or.inr (Or.inr (Or.inr rfl)))
        | some pa =>
          have hp1 : Frame.PoolInv c.frame ({ POOL := st1.POOL, mem := st1.mem } : Frame.St).POOL := hr1.pool
          have hcp1 : Frame.Coupled c.frame ({ POOL := st1.POOL, mem := st1.mem } : Frame.St).POOL σ1 := hr1.coupled
          obtain ⟨pre, hcp2⟩ := Frame.mapLeafPre_of_alloc (r := ⟨perms.write, perms.exec⟩) hc hp1 hcp1 ht4 hh1.live ⟨t, hl3⟩
            hpg (vaJ_lt _) (vaK_lt _) hwx
          obtain ⟨hfree, hf36, hpal, _⟩ := Frame.alloc_coupled hc hp1 hcp1 ht4
          obtain ⟨hf1, hpost1⟩ := Frame.alloc_frame_some hc hp1 ht4
          have hp2 := Frame.AllocPost.inv hp1 hf1 hpost1
          have hpa : pa.toNat = pa.toNat / 4096 * 4096 := aligned_eq hpal
          obtain ⟨m, hm, h6⟩ := Rust.bind_eq_ok h5
          obtain ⟨t3, ht3, h7⟩ := Rust.bind_eq_ok h6
          have hdesc := write_page perms hm ha (vaK_lt _) hpa hf36 hwx
          have e7 := Rust.ok_inj h7
          have er : Rust.Result.ok pa = r := congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.1) e7
          have es : ({ self with pages := t3 } : AddressSpace) = self' :=
            congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.2.1) e7
          have est : ({ st1 with POOL := fs.POOL, mem := m, asm := st1.asm ++ [Rust.Arm.Insn.dsbIshst] } : St) = st' :=
            congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.2.2) e7
          subst er
          subst es
          subst est
          -- Zeroing the fresh frame touches no table.
          have kA : KStep σ1 (after [] s st1) σ1 (after [] s ({ st1 with POOL := fs.POOL, mem := fs.mem } : St)) :=
            KStep.other rfl rfl rfl rfl (fun x hx => by
              have hne := free_not_protected hr1.good.inv hfree hx
              show armMem fs.mem x = armMem st1.mem x
              unfold armMem
              rw [Frame.alloc_frame_mem ht4 x.toNat (outside_page hpal hne)])
          have kB := KStep.mapLeaf (s := after [] s ({ st1 with POOL := fs.POOL, mem := fs.mem } : St)) pre hl3
          have eF : after [Rust.Arm.Insn.dsbIshst] s
                ({ st1 with POOL := fs.POOL, mem := m, asm := st1.asm ++ [Rust.Arm.Insn.dsbIshst] } : St) =
              { (after [] s ({ st1 with POOL := fs.POOL, mem := fs.mem } : St)) with
                mem := (writeSlot (after [] s ({ st1 with POOL := fs.POOL, mem := fs.mem } : St)).mem t (vaK va.toNat)
                  (pageDesc (pa.toNat / 4096) ⟨perms.write, perms.exec⟩)) } := by
            show ({ s with mem := armMem m } : State) = _
            rw [hdesc]
            rfl
          have hs : Steps σ s (σ1.mapLeaf p P1 (vaJ va.toNat) (vaK va.toNat) (pa.toNat / 4096) ⟨perms.write, perms.exec⟩)
              (after [Rust.Arm.Insn.dsbIshst] s
                ({ st1 with POOL := fs.POOL, mem := m, asm := st1.asm ++ [Rust.Arm.Insn.dsbIshst] } : St)) := by
            rw [eF]
            exact steps_trans hs1 (Steps.step kA (Steps.step kB (Steps.refl _ _)))
          have hcp3 : Frame.Coupled c.frame fs.POOL
              (σ1.mapLeaf p P1 (vaJ va.toNat) (vaK va.toNat) (pa.toNat / 4096) ⟨perms.write, perms.exec⟩) :=
            coupled_take hc hp1 ht4 hcp2 (fun x hx => by
              by_cases e : x = pa.toNat / 4096
              · exact e
              · exact absurd (upd_ne _ _ e) hx)
          refine ⟨σ1, P1, _, P1.setPage (vaJ va.toNat) (vaK va.toNat) (.some (pa.toNat / 4096, ⟨perms.write, perms.exec⟩)),
            [Rust.Arm.Insn.dsbIshst], by show st1.asm ++ _ = _; rw [hasm1], hasids1, hs,
            ⟨steps_good hr.good hs, rfl, hp2, hcp3, ownedLive_alloc hr1.live hp1 hf1 hpost1 hpa (fun x hx => upd_ne _ _ hx),
              hr1.asids, hr1.boot⟩,
            ⟨upd_eq _ _ _, hh1.l1, hh1.asid, pages_inc hh1.pages ht3 (vaJ_lt _) (vaK_lt _) hpg⟩, hpg1, hcase1,
            (fun pa' ee => ⟨rfl, hw, hal, pa.toNat / 4096, ?_⟩), (fun e ee => by cases ee)⟩
          have ea : pa = pa' := by cases ee; rfl
          rw [← ea]
          exact ⟨hpa, pre, rfl⟩

/-- `AddressSpace::map` (`mmu.rs:461-493`) refines the model: on success
the model takes `allocL3` if `pte` created the L3 table and then `mapLeaf`
of the frame `map` returns, with `MapLeafPre` (and `AllocL3Pre`) following
from the concrete state; the instructions issued are `dsb ishst`. On
failure no page is mapped and the reason is one of `MapErr`. -/
theorem map_refines {c : Ctx} (hc : Frame.CtxOk c.frame) {σ : Sys} {st st' : St} {s : State}
    {self self' : AddressSpace} {va : UInt64} {perms : PagePerms} {r : Rust.Result UInt64 VmError} {p : Nat} {P : Proc}
    (hr : Rel c σ st s) (hh : Handle σ p P self) (h : AddressSpace.map c self va perms st = .ok (r, self', st')) :
    MapPost c σ st s va perms p P r self' st' := by
  have h0 := h
  unfold AddressSpace.map at h
  by_cases hwx : (perms.write && perms.exec) = true
  · rw [if_pos hwx] at h
    have e := Rust.ok_inj h
    have er : Rust.Result.err VmError.WriteExec = r := congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.1) e
    have es : self = self' := congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.2.1) e
    have est : st = st' := congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.2.2) e
    subst er
    subst es
    subst est
    obtain ⟨hs, hr'⟩ := rel_same hr
    exact mapPost_err rfl rfl hs hr' hh rfl (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, hwx⟩)
  rw [if_neg hwx] at h
  have hwx' : (perms.write && perms.exec) = false := by
    cases hb : (perms.write && perms.exec) with
    | false => rfl
    | true => exact absurd hb hwx
  rw [isMultiple_page] at h
  by_cases hal : va.toNat % 4096 = 0
  · rw [decide_eq_true hal, if_neg (fun e => by cases e)] at h
    exact map_aligned hc hr hh hwx' hal h0
  · rw [decide_eq_false hal, if_pos (show (!false) = true from rfl)] at h
    have e := Rust.ok_inj h
    have er : Rust.Result.err VmError.BadAddress = r := congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.1) e
    have es : self = self' := congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.2.1) e
    have est : st = st' := congrArg (fun x : Rust.Result UInt64 VmError × AddressSpace × St => x.2.2) e
    subst er
    subst es
    subst est
    obtain ⟨hs, hr'⟩ := rel_same hr
    exact mapPost_err rfl rfl hs hr' hh rfl (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, Or.inr hal⟩))

end PtOs.Mmu

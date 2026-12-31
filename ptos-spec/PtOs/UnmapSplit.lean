/-!
# What a call of `AddressSpace::unmap` that returns has computed

`unmap_split` splits a returning call of the translated `unmap` into the
cases the compiled code branches on: the address is outside the user
window, its L2 entry is empty, its page is not mapped, or the page is
mapped and its descriptor is cleared, the TLB flushed and the frame freed.
`PtOs/UnmapBin.lean` compares each with the run of the machine code.
-/

import PtOs.MmuRefine

namespace PtOs.Mmu

open Arm64 PtOs.MmuBits

/-- The page at `va` is unmapped: descriptor cleared (`m`), flush logged,
frame `f` freed (`fs`), count decremented. -/
structure Unmapped (c : Ctx) (P : Proc) (self : AddressSpace) (va : UInt64) (st : St) (self' : AddressSpace) (st' : St)
    (t f : Nat) (r : Perms) (m : Rust.Mem) (fs : Frame.St) (x : UInt64) : Prop where
  win : InWin va.toNat
  l3 : P.l3 (vaJ va.toNat) = .some t
  page : P.pages (vaJ va.toNat) (vaK va.toNat) = .some (f, r)
  clear : ∃ a : UInt64, a.toNat = t * 4096 + vaK va.toNat * 8 ∧ Rust.writeUsize st.mem a (0 : UInt64) = .ok m
  free : ∃ pa : UInt64, pa.toNat = f * 4096 ∧
    Frame.try_free_frame c.frame pa ({ POOL := st.POOL, mem := m } : Frame.St) = .ok (.ok (), fs)
  self_eq : self' = { self with pages := self.pages - 1 }
  mem_eq : st'.mem = fs.mem
  pool_eq : st'.POOL = fs.POOL
  asm_eq : st'.asm = st.asm ++ [.dsbIshst, .tlbiVae1is x, .dsbIsh, .isb]
  arg : Rust.Arm.bv x = tlbiVal self.asid.toNat (pageNum (vaJ va.toNat) (vaK va.toNat))

theorem free_ok {c : Frame.Ctx} {pa : UInt64} {st st' : Frame.St} {u : Unit} (h : Frame.free_frame c pa st = .ok (u, st')) :
    Frame.try_free_frame c pa st = .ok (.ok (), st') := by
  unfold Frame.free_frame at h
  obtain ⟨x, h1, h2⟩ := Rust.bind_eq_ok h
  obtain ⟨r, st1⟩ := x
  cases r with
  | ok v =>
    have hst : st1 = st' := congrArg Prod.snd (Rust.ok_inj h2)
    rw [hst] at h1
    cases v
    exact h1
  | err e => cases e <;> exact (Rust.ok_ne_panic h2.symm).elim

theorem unmap_split {c : Ctx} {σ : Sys} {st st' : St} {s : State} {self self' : AddressSpace} {va : UInt64} {b : Bool} {p : Nat}
    {P : Proc} (hr : Rel c σ st s) (hh : Handle σ p P self) (h : AddressSpace.unmap c self va st = .ok (b, self', st')) :
    (b = false ∧ self' = self ∧ st' = st ∧ (¬InWin va.toNat ∨ (InWin va.toNat ∧ P.l3 (vaJ va.toNat) = .none) ∨
      (InWin va.toNat ∧ (∃ t, P.l3 (vaJ va.toNat) = .some t) ∧ P.pages (vaJ va.toNat) (vaK va.toNat) = .none))) ∨
    (b = true ∧ ∃ t f r m fs x, Unmapped c P self va st self' st' t f r m fs x) := by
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
    exact Or.inl ⟨(congrArg (fun x : Bool × AddressSpace × St => x.1) e).symm,
      (congrArg (fun x : Bool × AddressSpace × St => x.2.1) e).symm,
      (congrArg (fun x : Bool × AddressSpace × St => x.2.2) e).symm, Or.inl (fun hw' => hw (hwin.mpr hw'))⟩
  · rw [hr1] at h2
    have e := Rust.ok_inj h2
    exact Or.inl ⟨(congrArg (fun x : Bool × AddressSpace × St => x.1) e).symm,
      (congrArg (fun x : Bool × AddressSpace × St => x.2.1) e).symm,
      (congrArg (fun x : Bool × AddressSpace × St => x.2.2) e).symm, Or.inr (Or.inl ⟨hwin.mp hw, hl3⟩)⟩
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
      exact Or.inl ⟨(congrArg (fun x : Bool × AddressSpace × St => x.1) e).symm,
        (congrArg (fun x : Bool × AddressSpace × St => x.2.1) e).symm,
        (congrArg (fun x : Bool × AddressSpace × St => x.2.2) e).symm, Or.inr (Or.inr ⟨hwin.mp hw, ⟨t, hl3⟩, rfl⟩)⟩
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
      have easm : t3.2.asm = st.asm ++ [.dsbIshst, .tlbiVae1is (((Rust.u8ToU64 self.asid) <<< (48 : UInt64)) |||
          (((va &&& ~~~t0) >>> (12 : UInt64)) &&& (17592186044415 : UInt64))), .dsbIsh, .isb] :=
        (congrArg (fun x : Unit × St => x.2.asm) e3).symm
      obtain ⟨t4, ht4, h6⟩ := Rust.bind_eq_ok h5
      obtain ⟨u4, fs4⟩ := t4
      have htry := free_ok ht4
      rw [em, epool] at htry
      obtain ⟨t5, ht5, h7⟩ := Rust.bind_eq_ok h6
      have e7 := Rust.ok_inj h7
      have es : ({ self with pages := t5 } : AddressSpace) = self' := congrArg (fun x : Bool × AddressSpace × St => x.2.1) e7
      have est : ({ t3.2 with POOL := fs4.POOL, mem := fs4.mem } : St) = st' :=
        congrArg (fun x : Bool × AddressSpace × St => x.2.2) e7
      rw [sub_ok_eq ht5] at es
      have hal : (va &&& ~~~t0).toNat % 4096 = 0 := by rw [hva1]; exact mul_page_aligned _
      have harg := flushArg_val (asid := self.asid) hw hal
      rw [hj, hk] at harg
      refine Or.inr ⟨(congrArg (fun x : Bool × AddressSpace × St => x.1) e7).symm, t, f, r, m, fs4, _, hwin.mp hw, hl3, hpg,
        ⟨a, ha, hm⟩, ⟨_, table_val hvn (pageLo_lt r) hf36, htry⟩, es.symm, ?_, ?_, ?_, harg⟩
      · rw [← est]
      · rw [← est]
      · rw [← est]
        exact easm

end PtOs.Mmu

/-!
# The ELF loader, translated from Rust

`PtOs.Mm.load` is pt-os's `elf::load` (`os/src/elf.rs:38-98`) as
`basalt-rust` translates it (unit `ptos-mm`, with `os/src/elf.rs` as a
file of the unit). It reads the image's header and program headers
(through `u16_at`, `u32_at`, `u64_at`, parameters of the translation:
their `rd::<N>` has a const generic, outside the subset), and for each
`PT_LOAD` segment maps fresh pages (`Mm::map_region`), copies the
segment's bytes into them (`Mm::write_unchecked`) and, for code, cleans
the caches over each page (`Mm::translate`, `sync_icache`), then starts
the heap (`Mm::init_heap`).

* `load_reach`, `load_local`: every run of `load` that returns, `Ok` or
  `Err`, is a `Local` run on the memory map's address space: page tables
  change only through `map`/`unmap` steps of that address space,
  `TTBR0_EL1` not at all, no other address space and no frame of another
  changes owner, and `Mmu.Rel` holds after it; whatever the image holds.
* `spawn_load`: in `spawn` (`os/src/process.rs:326-335`), `Mm::new`
  followed by `load` (and then anything `Local`, such as `setup_stack`'s
  `map_region` and copies) maps into the new process only frames that
  were free before `Mm::new`: the image lands in the new process's frames
  only (`fresh_user_frame`; each copy writes only frames the process owns
  then, `write_unchecked_spec`).
-/

import PtOs.MmRust
import PtOs.MmuIcache

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-! ## The calls `load` makes -/

theorem res_cases {α ε β : Type} {o : Rust.Result α ε} {a : α → Rust.Out β} {b : ε → Rust.Out β} {r : β} {P : Prop}
    (h : @Rust.Result.rec α ε (fun _ => Rust.Out β) a b o = .ok r) (herr : ∀ e, b e = .ok r → P)
    (hok : ∀ x, a x = .ok r → P) : P := by
  rcases res_ok h with ⟨x, _, h⟩ | ⟨e, _, h⟩
  · exact hok x h
  · exact herr e h

theorem ite_cases {β : Type} {c : Prop} [Decidable c] {a b : Rust.Out β} {r : β} {P : Prop}
    (h : (if c then a else b) = .ok r) (hno : ¬c → b = .ok r → P) (hyes : c → a = .ok r → P) : P := by
  rcases ite_ok h with ⟨hc, h⟩ | ⟨hc, h⟩
  · exact hyes hc h
  · exact hno hc h

theorem forN_reach {α ρ : Type} (I : α → Prop) (J : ρ → Prop) {body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)} :
    ∀ (n : Nat) (i : UInt64) (s : α) (r : Rust.Ctl α ρ), I s → Rust.forN n i s body = .ok r →
      (∀ i s r, I s → body i s = .ok r → CtlOk I J r) → CtlOk I J r := by
  intro n
  induction n with
  | zero =>
    intro i s r hs h _
    cases h
    exact hs
  | succ n ih =>
    intro i s r hs h hb
    obtain ⟨c1, h1, h2⟩ := Rust.bind_eq_ok h
    have hc := hb i s c1 hs h1
    cases c1 with
    | next s' => exact ih (i + 1) s' r hc h2 hb
    | brk s' =>
      cases h2
      exact hc
    | ret x =>
      cases h2
      exact hc

/-- `Mm::init_heap` changes only the memory map's heap fields and the
kernel heap (the `Vec` of VMAs). -/
theorem init_heap_spec {c : Mm.Ctx} {m m' : Mm.Mm} {start : UInt64} {st st' : Mm.St} {u : Unit}
    (h : Mm.Mm.init_heap c m start st = .ok (u, m', st')) : mmuSt st' = mmuSt st ∧ m'.space = m.space := by
  unfold Mm.Mm.init_heap at h
  obtain ⟨hp, _, h⟩ := Rust.bind_eq_ok h
  cases h
  exact ⟨rfl, rfl⟩

/-- Every run of `sync_icache` that returns only appends instructions that
do nothing in the model (`dc cvau`, `ic ialluis` and barriers), whatever
its arguments (`Mmu.sync_icache_ok` proves that it returns, for every
`start` and `len`). -/
theorem sync_icache_any {c : Mmu.Ctx} {start len : UInt64} {st : Mmu.St} {r : Unit × Mmu.St}
    (h : Mmu.sync_icache c start len st = .ok r) :
    ∃ ins, r.2 = { st with asm := st.asm ++ ins } ∧ Mmu.NoEffect ins ∧ NoTtbr ins := by
  unfold Mmu.sync_icache at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t1, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
  have c7 : CtlOk (fun x : UInt64 × Mmu.St => ∃ l, x.2 = { st with asm := st.asm ++ l } ∧ Mmu.NoEffect l ∧ NoTtbr l)
      (fun _ : Unit × Mmu.St => False) t7 := by
    refine loopDec_ok h7 ⟨[], by show st = { st with asm := st.asm ++ [] }; rw [List.append_nil], Mmu.noEffect_nil,
      True.intro⟩ ?_
    intro x q hx hq
    obtain ⟨l, hx2, hl, hn⟩ := hx
    have h3 : ∃ l, ({ x.2 with asm := x.2.asm ++ [Rust.Arm.Insn.dcCvau x.1] } : Mmu.St) = { st with asm := st.asm ++ l } ∧
        Mmu.NoEffect l ∧ NoTtbr l := by
      refine ⟨l ++ [Rust.Arm.Insn.dcCvau x.1], ?_, Mmu.noEffect_append hl (fun _ => rfl), noTtbr_append _ _ hn True.intro⟩
      rw [hx2]
      show { st with asm := (st.asm ++ l) ++ [Rust.Arm.Insn.dcCvau x.1] } = _
      rw [List.append_assoc]
    rcases ite_ok hq with ⟨_, hq⟩ | ⟨_, hq⟩
    · revert hq
      cases Rust.checkedAdd x.1 t with
      | some n =>
        intro hq
        cases hq
        exact h3
      | none =>
        intro hq
        cases hq
        exact h3
    · cases hq
      exact ⟨l, hx2, hl, hn⟩
  refine loopThen_ok (P := fun r' : Unit × Mmu.St => ∃ ins, r'.2 = { st with asm := st.asm ++ ins } ∧ Mmu.NoEffect ins ∧
    NoTtbr ins) h c7 ?_ ?_
  · intro z w hz hw
    obtain ⟨l, hz2, hl, hn⟩ := hz
    cases hw
    refine ⟨l ++ [Rust.Arm.Insn.dsbIsh, Rust.Arm.Insn.icIalluis, Rust.Arm.Insn.dsbIsh, Rust.Arm.Insn.isb], ?_,
      Mmu.noEffect_append hl (fun _ => rfl), noTtbr_append _ _ hn True.intro⟩
    show { z.2 with asm := z.2.asm ++ _ } = _
    rw [hz2]
    show { st with asm := (st.asm ++ l) ++ _ } = _
    rw [List.append_assoc]
  · intro z w hz _
    exact hz.elim

/-- Instructions that do nothing in the model extend a run. -/
theorem reach_icache {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {p : Nat} {a : Mmu.AddressSpace}
    {ins : List Rust.Arm.Insn} (h : Reach c σ0 s0 st0 p a st) (e : mmuSt st' = { mmuSt st with asm := st.asm ++ ins })
    (hne : Mmu.NoEffect ins) (hnt : NoTtbr ins) : Reach c σ0 s0 st0 p a st' := by
  obtain ⟨σ, P, l, hasm, hl, hs, hr, hh, ho, hfl⟩ := h
  have ea : Mmu.after (l ++ ins) s0 (mmuSt st') = Mmu.after l s0 (mmuSt st) := by
    show { Rust.Arm.run (l ++ ins) s0 with mem := armMem (mmuSt st').mem } =
      { Rust.Arm.run l s0 with mem := armMem (mmuSt st).mem }
    rw [Rust.Arm.run_append, hne, e]
  have hfl' : FL c st0 → FL c st' := fun f0 => by
    have f := hfl f0
    have e1 : st'.POOL = st.POOL := congrArg Mmu.St.POOL e
    have e2 : st'.mem = st.mem := congrArg Mmu.St.mem e
    have e3 : st'.ASIDS = st.ASIDS := congrArg Mmu.St.ASIDS e
    exact ⟨by rw [e1, e2]; exact f.1, by rw [e3]; exact f.2⟩
  refine ⟨σ, P, l ++ ins, ?_, noTtbr_append l ins hl hnt, ?_, ?_, hh, ho, hfl'⟩
  · show (mmuSt st').asm = _
    rw [e]
    show st.asm ++ ins = _
    rw [hasm, List.append_assoc]
  · rw [ea]
    exact hs
  · rw [ea, e]
    exact ⟨hr.good, hr.mem, hr.pool, hr.coupled, hr.live, hr.asids, hr.boot⟩

/-- `Mm::translate` changes nothing. -/
theorem reach_translate {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {p : Nat} {m : Mm.Mm}
    {va : UInt64} {o : Option UInt64} (h : Reach c σ0 s0 st0 p m.space st)
    (ht : Mm.Mm.translate c m va st = .ok (o, st')) : Reach c σ0 s0 st0 p m.space st' := by
  have h' := h
  obtain ⟨_, _, _, _, _, _, hr, hh, _⟩ := h'
  rw [(translate_spec hr hh ht).1]
  exact h

theorem reach_write {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {p : Nat} {m : Mm.Mm}
    {va : UInt64} {data : Rust.Slice} {r : Rust.Result Unit Mm.Errno} (h : Reach c σ0 s0 st0 p m.space st)
    (hw : Mm.Mm.write_unchecked c m va data st = .ok (r, st')) : Reach c σ0 s0 st0 p m.space st' :=
  reach_local h (local_write_unchecked hw)

/-- A read of the image (`u16_at`, `u32_at`, `u64_at`) changes no
page-table state: the hypothesis on these parameters. -/
def Pure {α : Type} (f : Rust.Slice → UInt64 → Mm.St → Rust.Out (α × Mm.St)) : Prop :=
  ∀ s o x q, f s o x = .ok q → mmuSt q.2 = mmuSt x

/-! ## `load` -/

/-- The loop over the program headers and what follows it (`load`'s join
point, after the checks of the ELF header). -/
theorem load_j_reach {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame)
    {u16_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt16 Mm.Errno × Mm.St)}
    {u64_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {u32_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St)}
    (h16 : Pure u16_at) (h64 : Pure u64_at) (h32 : Pure u32_at) {σ : Sys} {s : State} {st0 st st' : Mm.St} {p : Nat}
    {mm mm' : Mm.Mm} {elf : Rust.Slice} {b : Bool} {r : Rust.Result UInt64 Mm.Errno}
    (h0 : Reach c σ s st0 p mm.space st) (h : Mm.load.j c u16_at u64_at u32_at mm elf b st = .ok (r, mm', st')) :
    Reach c σ s st0 p mm'.space st' := by
  unfold Mm.load.j at h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact h0
  obtain ⟨t10, h10, h⟩ := Rust.bind_eq_ok h
  have k10 := reach_congr h0 (h64 _ _ _ _ h10)
  refine res_cases h (fun _ h => by cases h; exact k10) (fun entry h => ?_)
  obtain ⟨t11, h11, h⟩ := Rust.bind_eq_ok h
  have k11 := reach_congr k10 (h64 _ _ _ _ h11)
  refine res_cases h (fun _ h => by cases h; exact k11) (fun phoff h => ?_)
  obtain ⟨t12, h12, h⟩ := Rust.bind_eq_ok h
  have k12 := reach_congr k11 (h16 _ _ _ _ h12)
  refine res_cases h (fun _ h => by cases h; exact k12) (fun x4 h => ?_)
  obtain ⟨t13, h13, h⟩ := Rust.bind_eq_ok h
  have k13 := reach_congr k12 (h16 _ _ _ _ h13)
  refine res_cases h (fun _ h => by cases h; exact k13) (fun x5 h => ?_)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact k13
  obtain ⟨t39, h39, h⟩ := Rust.bind_eq_ok h
  have c39 : CtlOk (fun x : Mm.Mm × UInt64 × Bool × Mm.St => Reach c σ s st0 p x.1.space x.2.2.2)
      (fun x : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p x.2.1.space x.2.2) t39 := by
    unfold Rust.forRange at h39
    refine forN_reach _ _ _ _ _ _ k13 h39 ?_
    intro i x q hx hb
    obtain ⟨t14, _, hb⟩ := Rust.bind_eq_ok hb
    refine res_cases hb (fun _ hb => by cases hb; exact hx) (fun ph hb => ?_)
    obtain ⟨t15, h15, hb⟩ := Rust.bind_eq_ok hb
    have k15 := reach_congr hx (h32 _ _ _ _ h15)
    refine res_cases hb (fun _ hb => by cases hb; exact k15) (fun x7 hb => ?_)
    rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
    · cases hb
      exact k15
    obtain ⟨t16, _, hb⟩ := Rust.bind_eq_ok hb
    obtain ⟨t17, h17, hb⟩ := Rust.bind_eq_ok hb
    have k17 := reach_congr k15 (h32 _ _ _ _ h17)
    refine res_cases hb (fun _ hb => by cases hb; exact k17) (fun flags hb => ?_)
    obtain ⟨t18, _, hb⟩ := Rust.bind_eq_ok hb
    obtain ⟨t19, h19, hb⟩ := Rust.bind_eq_ok hb
    have k19 := reach_congr k17 (h64 _ _ _ _ h19)
    refine res_cases hb (fun _ hb => by cases hb; exact k19) (fun offset hb => ?_)
    obtain ⟨t20, _, hb⟩ := Rust.bind_eq_ok hb
    obtain ⟨t21, h21, hb⟩ := Rust.bind_eq_ok hb
    have k21 := reach_congr k19 (h64 _ _ _ _ h21)
    refine res_cases hb (fun _ hb => by cases hb; exact k21) (fun vaddr hb => ?_)
    obtain ⟨t22, _, hb⟩ := Rust.bind_eq_ok hb
    obtain ⟨t23, h23, hb⟩ := Rust.bind_eq_ok hb
    have k23 := reach_congr k21 (h64 _ _ _ _ h23)
    refine res_cases hb (fun _ hb => by cases hb; exact k23) (fun filesz hb => ?_)
    obtain ⟨t24, _, hb⟩ := Rust.bind_eq_ok hb
    obtain ⟨t25, h25, hb⟩ := Rust.bind_eq_ok hb
    have k25 := reach_congr k23 (h64 _ _ _ _ h25)
    refine res_cases hb (fun _ hb => by cases hb; exact k25) (fun memsz hb => ?_)
    rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
    · cases hb
      exact k25
    rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
    · cases hb
      exact k25
    refine res_cases hb (fun _ hb => by cases hb; exact k25) (fun end_ hb => ?_)
    obtain ⟨t26, _, hb⟩ := Rust.bind_eq_ok hb
    obtain ⟨t27, _, hb⟩ := Rust.bind_eq_ok hb
    refine res_cases hb (fun _ hb => by cases hb; exact k25) (fun x14 hb => ?_)
    obtain ⟨t28, _, hb⟩ := Rust.bind_eq_ok hb
    rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
    · cases hb
      exact k25
    refine res_cases hb (fun _ hb => by cases hb; exact k25) (fun x15 hb => ?_)
    refine res_cases hb (fun _ hb => by cases hb; exact k25) (fun file hb => ?_)
    obtain ⟨t30, _, hb⟩ := Rust.bind_eq_ok hb
    rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
    · cases hb
      exact k25
    obtain ⟨t31, h31, hb⟩ := Rust.bind_eq_ok hb
    have k31 := map_region_reach' hc k25 h31
    refine res_cases hb (fun _ hb => by cases hb; exact k31) (fun x17 hb => ?_)
    obtain ⟨t32, h32', hb⟩ := Rust.bind_eq_ok hb
    have k32 := reach_write k31 h32'
    refine res_cases hb (fun _ hb => by cases hb; exact k32) (fun x18 hb => ?_)
    refine ite_cases hb (fun _ hb => by cases hb; exact k32) (fun _ hb => ?_)
    obtain ⟨t37, h37, hb⟩ := Rust.bind_eq_ok hb
    have c37 : CtlOk (fun y : UInt64 × Mm.St => Reach c σ s st0 p t31.2.1.space y.2)
        (fun y : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p y.2.1.space y.2.2) t37 := by
      refine loopDec_ok h37 k32 ?_
      intro y w hy hw
      rcases ite_ok hw with ⟨_, hw⟩ | ⟨_, hw⟩
      · obtain ⟨t34, h34, hw⟩ := Rust.bind_eq_ok hw
        have k34 := reach_translate hy h34
        refine res_cases hw (fun _ hw => by cases hw; exact k34) (fun pa hw => ?_)
        obtain ⟨t35, h35, hw⟩ := Rust.bind_eq_ok hw
        obtain ⟨ins, e35, hne, hnt⟩ := sync_icache_any h35
        obtain ⟨t36, _, hw⟩ := Rust.bind_eq_ok hw
        cases hw
        refine reach_icache k34 ?_ hne hnt
        show ({ ASIDS := t35.2.ASIDS, POOL := t35.2.POOL, mem := t35.2.mem, asm := t35.2.asm } : Mmu.St) = _
        rw [e35]
        rfl
      · cases hw
        exact hy
    refine loopThen_ok (P := fun w : Rust.Ctl (Mm.Mm × UInt64 × Bool × Mm.St) (Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St) =>
      CtlOk (fun x : Mm.Mm × UInt64 × Bool × Mm.St => Reach c σ s st0 p x.1.space x.2.2.2)
        (fun x : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p x.2.1.space x.2.2) w) hb c37 ?_ ?_
    · intro z w hz hw
      cases hw
      exact hz
    · intro z w hz hw
      cases hw
      exact hz
  refine loopThen_ok (P := fun x : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => Reach c σ s st0 p x.2.1.space x.2.2) h c39 ?_ ?_
  · intro z w hz hw
    rcases ite_ok hw with ⟨_, hw⟩ | ⟨_, hw⟩
    · cases hw
      exact hz
    obtain ⟨t38, h38, hw⟩ := Rust.bind_eq_ok hw
    obtain ⟨e1, e2⟩ := init_heap_spec h38
    cases hw
    show Reach c σ s st0 p t38.2.1.space t38.2.2
    rw [e2]
    exact reach_congr hz e1
  · intro z w hz hw
    cases hw
    exact hz

/-- **`elf::load` touches only the memory map's own address space**: every
run that returns (`Ok` with the entry point, or `Err` at any of its
checks, after any number of segments mapped and copied) from a reached
state is a reached state, whatever the image holds and whatever the reads
of it return. -/
theorem load_reach {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame)
    {u16_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt16 Mm.Errno × Mm.St)}
    {u64_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {u32_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St)}
    (h16 : Pure u16_at) (h64 : Pure u64_at) (h32 : Pure u32_at) {σ : Sys} {s : State} {st0 st st' : Mm.St} {p : Nat}
    {mm mm' : Mm.Mm} {elf : Rust.Slice} {r : Rust.Result UInt64 Mm.Errno}
    (h0 : Reach c σ s st0 p mm.space st) (h : Mm.load c u16_at u64_at u32_at mm elf st = .ok (r, mm', st')) :
    Reach c σ s st0 p mm'.space st' := by
  unfold Mm.load at h
  obtain ⟨t2, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t5, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t8, _, h⟩ := Rust.bind_eq_ok h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact h0
  obtain ⟨t9, h9, h⟩ := Rust.bind_eq_ok h
  have k9 := reach_congr h0 (h16 _ _ _ _ h9)
  refine res_cases h (fun _ h => by cases h; exact k9) (fun x h => ?_)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact load_j_reach hc h16 h64 h32 k9 h
  obtain ⟨t40, h40, h⟩ := Rust.bind_eq_ok h
  have k40 := reach_congr k9 (h16 _ _ _ _ h40)
  rcases res_ok h with ⟨x20, _, h⟩ | ⟨e, _, h⟩
  · exact load_j_reach hc h16 h64 h32 k40 h
  · cases h
    exact k40

theorem load_local {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame)
    {u16_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt16 Mm.Errno × Mm.St)}
    {u64_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {u32_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St)}
    (h16 : Pure u16_at) (h64 : Pure u64_at) (h32 : Pure u32_at) {st st' : Mm.St} {p : Nat}
    {mm mm' : Mm.Mm} {elf : Rust.Slice} {r : Rust.Result UInt64 Mm.Errno}
    (h : Mm.load c u16_at u64_at u32_at mm elf st = .ok (r, mm', st')) : Local c p st mm.space st' mm'.space :=
  fun _ _ _ hr hh => load_reach hc h16 h64 h32 (reach_refl hr hh) h

/-- **The image lands only in the new process's frames** (`spawn`,
`process.rs:326-335`): after `Mm::new` for the fresh process id `p`
(`new_spec`), `elf::load` into the new memory map and then any `Local`
run (`setup_stack`'s `map_region` and copies, ...), the run is accepted
`Steps` keeping `Mmu.Rel` with `TTBR0_EL1` unchanged, no other address
space changed, and every frame `p` then has as a page was free before
`Mm::new` or already `p`'s (never the kernel's, a page table of another
address space or another process's page).
Every byte the copies write is in such a frame (`write_unchecked_spec`). -/
theorem spawn_load {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame)
    {u16_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt16 Mm.Errno × Mm.St)}
    {u64_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {u32_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St)}
    (h16 : Pure u16_at) (h64 : Pure u64_at) (h32 : Pure u32_at) {σ0 : Sys} {s0 : State}
    {st0 st1 st2 st3 : Mm.St} {p : Nat} {m m2 : Mm.Mm} {a3 : Mmu.AddressSpace} {elf : Rust.Slice}
    {r : Rust.Result UInt64 Mm.Errno} (hr : Mmu.Rel c.mmu σ0 (mmuSt st0) s0) (hfresh : σ0.procs p = .none)
    (hnew : Mm.Mm.new c st0 = .ok (.ok m, st1)) (hload : Mm.load c u16_at u64_at u32_at m elf st1 = .ok (r, m2, st2))
    (hrest : Local c p st2 m2.space st3 a3) :
    ∃ (σ : Sys) (P : Proc) (ins : List Rust.Arm.Insn), st3.asm = st0.asm ++ ins ∧ NoTtbr ins ∧
      Steps σ0 s0 σ (Mmu.after ins s0 (mmuSt st3)) ∧ Mmu.Rel c.mmu σ (mmuSt st3) (Mmu.after ins s0 (mmuSt st3)) ∧
      Mmu.Handle σ p P a3 ∧ (Mmu.after ins s0 (mmuSt st3)).sys.TTBR0_EL1 = s0.sys.TTBR0_EL1 ∧
      (∀ q, q ≠ p → σ.procs q = σ0.procs q) ∧
      ∀ (j k f : Nat) (q : Perms), P.pages j k = .some (f, q) → σ0.owner f = .free ∨ (σ0.owner f).belongs p = true := by
  obtain ⟨σ1, ins1, hasm1, _, hs1, hr1, hok, _⟩ := new_spec hc hr hfresh hnew
  obtain ⟨hins1, _, a0, l1, l2, pre, eσ1, hh1⟩ := hok m rfl
  subst eσ1
  have hrun := local_trans (load_local hc h16 h64 h32 (p := p) hload) hrest
  obtain ⟨σ, P, l, hasm, hn, hs, hr', hh, ho, _⟩ := hrun _ _ _ hr1 hh1
  rw [after_after] at hs hr'
  have hn' : NoTtbr (ins1 ++ l) := noTtbr_append ins1 l (by rw [hins1]; exact True.intro) hn
  refine ⟨σ, P, ins1 ++ l, ?_, hn', Mmu.steps_trans hs1 hs, hr', hh, noTtbr_ttbr0 _ s0 hn', fun q hq => ?_,
    fun j k f q hp => ?_⟩
  · rw [hasm, hasm1, List.append_assoc]
  · rw [ho.procs q hq]
    exact upd_ne _ _ hq
  · exact fresh_user_frame pre ho ((hr'.good.inv.procs p P hh.live).page_own j k f q hp)

/-! ## Kernel buffers from the kernel's frames

`copy_from_user_spec` takes `KernelBuf σ buf`: the buffer is in no page
table and no user frame. The buffers `syscall.rs` copies into are `vec!`
blocks of the kernel heap and arrays on a kernel stack (allocated from the
heap), both inside the kernel image `[__kernel_start, __kernel_end)`,
which the kernel owns from boot on (`PtOs.σBoot`). A frame the kernel
owns stays the kernel's in every run (`steps_kernel_owner`: no operation
gives a kernel frame to an address space), so a buffer in such frames,
other than the three boot tables', is a kernel buffer in every reachable
state (`reach_kernelBuf`). -/

theorem kstep_K {σ σ' : Sys} {s s' : State} (h : KStep σ s σ' s') : σ'.K = σ.K := by
  cases h <;> rfl

/-- No step takes a frame from the kernel. -/
theorem kstep_kernel_owner {σ σ' : Sys} {s s' : State} (hg : Good σ s) (h : KStep σ s σ' s') {f : Nat}
    (hf : σ.owner f = .kernel) : σ'.owner f = .kernel := by
  have nfree : σ.owner f ≠ .free := by rw [hf]; exact fun e => by cases e
  cases h with
  | create pre => exact (create_owner_old pre nfree).trans hf
  | allocL3 pre =>
    have hne : f ≠ _ := fun e => nfree (by rw [e]; exact pre.free)
    exact (upd_ne _ _ hne).trans hf
  | mapLeaf pre _ =>
    have hne : f ≠ _ := fun e => nfree (by rw [e]; exact pre.free)
    exact (upd_ne _ _ hne).trans hf
  | unmap pre _ =>
    have hu := (hg.inv.procs _ _ pre.live).page_own _ _ _ _ pre.mapped
    have hne : f ≠ _ := fun e => by
      rw [e, hu] at hf
      cases hf
    exact (upd_ne _ _ hne).trans hf
  | destroy _ =>
    show (if (σ.owner f).belongs _ = true then Owner.free else σ.owner f) = .kernel
    rw [hf]
    rfl
  | freeAsid _ _ => exact hf
  | tlbiAny _ _ => exact hf
  | switchUser _ => exact hf
  | switchKernel => exact hf
  | fill _ => exact hf
  | other _ _ _ _ _ => exact hf

/-- A frame the kernel owns at the start of a run is the kernel's at its
end, and the kernel's tables are the same. -/
theorem steps_kernel_owner {σ σ' : Sys} {s s' : State} (hg : Good σ s) (h : Steps σ s σ' s') :
    σ'.K = σ.K ∧ ∀ f, σ.owner f = .kernel → σ'.owner f = .kernel := by
  induction h with
  | refl => exact ⟨rfl, fun _ hf => hf⟩
  | step k _ ih =>
    obtain ⟨hK, hf⟩ := ih (kstep_good hg k)
    exact ⟨hK.trans (kstep_K k), fun f h0 => hf f (kstep_kernel_owner hg k h0)⟩

/-- **A buffer in kernel frames is a kernel buffer**: a byte range whose
frames the kernel owns, none of them one of the kernel's three tables. -/
theorem kernelBuf_of_kernel {σ : Sys} {b : Rust.Slice}
    (h : ∀ x, b.ptr.toNat ≤ x → x < b.ptr.toNat + b.len.toNat → σ.owner (x / 4096) = .kernel ∧
      x / 4096 ≠ σ.K.l1f ∧ x / 4096 ≠ σ.K.l2f ∧ x / 4096 ≠ σ.K.l3f) : KernelBuf σ b := by
  intro x h1 h2
  obtain ⟨hk, n1, n2, n3⟩ := h x h1 h2
  refine ⟨fun hp => ?_, fun q e => ?_, fun e => ?_⟩
  · rcases hp with e | e | e | e
    · exact n1 e
    · exact n2 e
    · exact n3 e
    · rw [hk] at e
      cases e
  · rw [hk] at e
    cases e
  · rw [hk] at e
    cases e

/-- **Kernel buffers from the kernel image**: in every state reached from
a `Good` state `σ₀` (for pt-os, `σBoot` after boot, which owns the kernel
image with its heap and stacks), a buffer in frames `σ₀` gave the kernel,
none of them one of the kernel's three tables, is a `KernelBuf`. -/
theorem reach_kernelBuf {σ0 σ : Sys} {s0 s : State} (hg : Good σ0 s0) (h : Steps σ0 s0 σ s) {b : Rust.Slice}
    (hb : ∀ x, b.ptr.toNat ≤ x → x < b.ptr.toNat + b.len.toNat → σ0.owner (x / 4096) = .kernel ∧
      x / 4096 ≠ σ0.K.l1f ∧ x / 4096 ≠ σ0.K.l2f ∧ x / 4096 ≠ σ0.K.l3f) : KernelBuf σ b := by
  obtain ⟨hK, hf⟩ := steps_kernel_owner hg h
  apply kernelBuf_of_kernel
  intro x h1 h2
  obtain ⟨hk, n1, n2, n3⟩ := hb x h1 h2
  rw [hK]
  exact ⟨hf _ hk, n1, n2, n3⟩

end PtOs.MmRust

/-!
# pt-os's fatal-exception handler, from its Rust source

`PtOs.Generated.Fatal` is `fatal_exception` (`arch/vectors.rs:468-542`)
and what it calls on the QEMU `virt` board (`stop_other_cpus`,
`exception_class`, `cpu_id`, `fatal_stop`, `panic_blink`), translated by
`basalt-rust` (unit
`ptos-fatal`). Its output goes through `writeln!` into the console's
`PanicWriter`: `core::fmt` is a parameter of the translation (the
formatter `core_fmt`, any function from the arguments to the strings it
hands to `write_str`), and so are `PanicWriter::write_str` (`UART.puts`,
the PL011's MMIO) and `arch::halt` (`msr daifset, #0xf`, then `wfe` for
ever).

* `ConsoleOk ws`: what the proofs assume of `PanicWriter::write_str`: it
  returns, writes no memory of the translation and executes no TTBR0 write
  (`Quiet`). The PL011's registers are devices, not memory
  (`ASSUMPTIONS.md`, hardware assumption 8).
* `stop_other_cpus_eq`: the handler's first call, `stop_other_cpus()`,
  sets `PANICKED` and sends the reschedule IPI to the other online cores
  (`Rust.sendReschedIpi`, device writes), and changes nothing else.
* `fatal_exception_stops`: for every formatter, every such console and
  every `halt`, `fatal_exception(frame, kind)` is `halt` run on a state
  `Quiet` from the one it started in: it stops the other cores, formats
  and prints its report and ends in `halt`, without a panic or undefined
  behaviour before it, given
  that `TPIDR_EL1` is 8-aligned (0 before the per-core data, then this
  core's `PerCpu`) and that the frame's 800 bytes do not wrap. It writes
  no memory, no page-table frame, no user frame, no TTBR0, and its own code
  changes no object (it only reads `PerCpu` and the frame); the one field
  of the state it writes is `PANICKED` (a kernel `static`, not memory,
  which `Quiet` leaves free as it does the objects' fields).
* `fatal_exception_panicked`: with a console that leaves `PANICKED` alone
  too, `PANICKED` is set in the state `halt` runs on.
* `fatal_exception_no_return`: with `arch::halt` (`Rust.halt`: the core
  stops), `fatal_exception` never returns: its outcome is `.panic`, the
  end of the run. And whatever `halt` is, `fatal_exception` returns only
  if `halt` does.
* `fatal_vector_stops`: composed with the fatal vector stubs on their
  bytes (`PtOs.El1.fatal_path`): from the first instruction of a fatal
  vector entry, 43 steps reach the call of `fatal_exception(frame, e)`
  with `Good` and `Mmu.RelF` kept (the trap frame written, on a kernel
  stack: no protected and no free frame), and the call itself runs from
  there to `halt` with nothing the isolation theorem sees changed
  (`Steps` with the same abstract state, `Mmu.RelF` kept): a fault inside
  the kernel stops it rather than returning to user code, through the
  Rust code too.
-/

import PtOs.Generated.Fatal
import PtOs.El1
import PtOs.El1Rust
import PtOs.MmuTotal

namespace PtOs.FatalRust

open Arm64
open PtOs.MmuBits
open PtOs.El1Rust

abbrev S := Fatal.St

/-! ## Outcomes -/

/-- `x` returns (no panic, no undefined behaviour) a value with `P`. -/
def OkP {α : Type} (x : Rust.Out α) (P : α → Prop) : Prop := ∃ a, x = .ok a ∧ P a

theorem okP_ok {α : Type} {a : α} {P : α → Prop} (h : P a) : OkP (.ok a) P := ⟨a, rfl, h⟩

theorem okP_bind {α β : Type} {x : Rust.Out α} {f : α → Rust.Out β} {Q : α → Prop} {P : β → Prop}
    (hx : OkP x Q) (hf : ∀ a, Q a → OkP (f a) P) : OkP (Rust.bind x f) P := by
  obtain ⟨a, ha, hq⟩ := hx
  rw [ha, Rust.bind_ok]
  exact hf a hq

theorem okP_ite {β : Type} {b : Bool} {x y : Rust.Out β} {P : β → Prop} (hx : b = true → OkP x P)
    (hy : b = false → OkP y P) : OkP (if b = true then x else y) P := by
  cases b with
  | false =>
    rw [if_neg (fun e => by cases e)]
    exact hy rfl
  | true =>
    rw [if_pos rfl]
    exact hx rfl

theorem okP_add {ov : Rust.Overflow} {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    OkP (Rust.add ov a b) (fun v => v.toNat = a.toNat + b.toNat) :=
  ⟨a + b, Rust.add_ok ov h, Frame.u64_add h⟩

theorem okP_index {α : Type} {n : Nat} {a : Rust.Arr α} {i : UInt64} (h : i.toNat < n) :
    OkP (Rust.index n a i) (fun v => v = a i.toNat) :=
  ⟨a i.toNat, Rust.index_ok a h, rfl⟩

/-- `o` is `halt` run on a state with `P`: the code before its call of
`halt` returns, and its outcome is `halt`'s. -/
def Tail (halt : S → Rust.Out (Unit × S)) (P : S → Prop) (o : Rust.Out (Unit × S)) : Prop :=
  ∃ st1, P st1 ∧ o = halt st1

theorem tail_bind {α : Type} {halt : S → Rust.Out (Unit × S)} {P : S → Prop} {x : Rust.Out α}
    {f : α → Rust.Out (Unit × S)} {Q : α → Prop} (hx : OkP x Q) (hf : ∀ a, Q a → Tail halt P (f a)) :
    Tail halt P (Rust.bind x f) := by
  obtain ⟨a, ha, hq⟩ := hx
  rw [ha, Rust.bind_ok]
  exact hf a hq

theorem tail_ite {b : Bool} {halt : S → Rust.Out (Unit × S)} {P : S → Prop} {x y : Rust.Out (Unit × S)}
    (hx : b = true → Tail halt P x) (hy : b = false → Tail halt P y) : Tail halt P (if b = true then x else y) := by
  cases b with
  | false =>
    rw [if_neg (fun e => by cases e)]
    exact hy rfl
  | true =>
    rw [if_pos rfl]
    exact hx rfl

theorem bind_ret {α β : Type} (x : Rust.Out (α × β)) : Rust.bind x (fun t => .ok (t.1, t.2)) = x := by
  cases x with
  | ok a => rfl
  | panic => rfl
  | ub => rfl

/-! ## Loops -/

/-- What holds of a loop body's outcome: `I` of the state it goes on
with, `J` of the result it returns. -/
def CtlOk {α ρ : Type} (I : α → Prop) (J : ρ → Prop) : Rust.Ctl α ρ → Prop
  | .next s => I s
  | .brk s => I s
  | .ret r => J r

/-- `n` iterations by 2 from `i`: each body call sees an index below
`top`. -/
theorem forStep2_total {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)}
    {top : Nat} (htop : top + 2 < 2 ^ 64) (hb : ∀ (i : UInt64) (s : α), i.toNat < top → I s → OkP (body i s) (CtlOk I J)) :
    ∀ (n : Nat) (i : UInt64) (s : α), i.toNat + 2 * n < top + 2 → I s → OkP (Rust.forStepN n i 2 s body) (CtlOk I J) := by
  intro n
  induction n with
  | zero =>
    intro i s _ hs
    exact okP_ok hs
  | succ n ih =>
    intro i s hn hs
    unfold Rust.forStepN
    refine okP_bind (hb i s (by omega) hs) ?_
    intro c hc
    have e2 : (2 : UInt64).toNat = 2 := rfl
    have hi2 : (i + 2).toNat = i.toNat + 2 := Frame.u64_add (by rw [e2]; omega)
    cases c with
    | next s' => exact ih (i + 2) s' (by rw [hi2]; omega) hc
    | brk s' => exact okP_ok hc
    | ret r => exact okP_ok hc

theorem loopThen_tail {α ρ : Type} {halt : S → Rust.Out (Unit × S)} {P : S → Prop} {I : α → Prop} {J : ρ → Prop}
    {c : Rust.Ctl α ρ} {k : α → Rust.Out (Unit × S)} {ret : ρ → Rust.Out (Unit × S)} (hc : CtlOk I J c)
    (hk : ∀ s, I s → Tail halt P (k s)) (hr : ∀ x, J x → Tail halt P (ret x)) : Tail halt P (Rust.loopThen c k ret) := by
  cases c with
  | next s => exact hk s hc
  | brk s => exact hk s hc
  | ret x => exact hr x hc

/-! ## What the handler may do -/

/-- An instruction other than a TTBR0 write. -/
def NoTtbr : Rust.Arm.Insn → Prop
  | .msrTtbr0 _ => False
  | _ => True

def AllNoTtbr : List Rust.Arm.Insn → Prop
  | [] => True
  | i :: is => NoTtbr i ∧ AllNoTtbr is

theorem allNoTtbr_append : ∀ (a b : List Rust.Arm.Insn), AllNoTtbr a → AllNoTtbr b → AllNoTtbr (a ++ b)
  | [], _, _, hb => hb
  | _ :: is, b, ha, hb => ⟨ha.1, allNoTtbr_append is b ha.2 hb⟩

theorem allNoTtbr_allOk (σ : Sys) : ∀ (ins : List Rust.Arm.Insn), AllNoTtbr ins → AllOk σ ins
  | [], _ => True.intro
  | i :: is, h => ⟨by cases i <;> first | exact True.intro | exact h.1.elim, allNoTtbr_allOk σ is h.2⟩

/-- From `st0` to `st`: the memory of the translation is the same, and the
instructions executed write no TTBR0. The objects' fields (kernel objects,
not memory of the model: `rust/README.md`, trusted base item 11) may
change. -/
structure Quiet (st0 st : S) : Prop where
  mem : st.mem = st0.mem
  log : ∃ ins, st.asm = st0.asm ++ ins ∧ AllNoTtbr ins

theorem quiet_refl (st : S) : Quiet st st :=
  ⟨rfl, ⟨[], (List.append_nil _).symm, True.intro⟩⟩

theorem quiet_trans {st1 st2 st3 : S} (h1 : Quiet st1 st2) (h2 : Quiet st2 st3) : Quiet st1 st3 := by
  obtain ⟨a, ha, aa⟩ := h1.log
  obtain ⟨b, hb, ab⟩ := h2.log
  refine ⟨h2.mem.trans h1.mem, ⟨a ++ b, ?_, allNoTtbr_append a b aa ab⟩⟩
  rw [hb, ha, List.append_assoc]

/-- **What is assumed of the console** (`PanicWriter::write_str`, not
translated: `UART.puts(s)`, the PL011's polled transmit, then `Ok(())`):
every call returns, writes no memory of the translation and executes no
TTBR0 write. Its MMIO accesses are to device registers, which are not
memory (hardware assumption 8). -/
def ConsoleOk (ws : List UInt8 → S → Rust.Out (Rust.Result Unit Unit × S)) : Prop :=
  ∀ s st, OkP (ws s st) (fun r => Quiet st r.2)

/-- A relation between the state at a call's start and later ones that
the handler's steps keep: reflexive, transitive and kept by every call of
the console. `Quiet` is one (`keeps_quiet`); `QuietP` adds that `PANICKED`
stays set (`keeps_quietP`). -/
structure Keeps (ws : List UInt8 → S → Rust.Out (Rust.Result Unit Unit × S)) (Rl : S → S → Prop) : Prop where
  refl : ∀ s, Rl s s
  trans : ∀ {a b d : S}, Rl a b → Rl b d → Rl a d
  console : ∀ s st, OkP (ws s st) (fun r => Rl st r.2)

theorem keeps_quiet {ws : List UInt8 → S → Rust.Out (Rust.Result Unit Unit × S)} (hws : ConsoleOk ws) : Keeps ws Quiet :=
  ⟨quiet_refl, quiet_trans, hws⟩

theorem writeAll_keeps {ws : List UInt8 → S → Rust.Out (Rust.Result Unit Unit × S)} {Rl : S → S → Prop}
    (hk : Keeps ws Rl) : ∀ (ps : List (List UInt8)) (st : S), OkP (Rust.writeAll ws ps st) (fun r => Rl st r.2)
  | [], st => okP_ok (hk.refl st)
  | p :: ps, st => by
    unfold Rust.writeAll
    refine okP_bind (hk.console p st) ?_
    intro r hr
    cases r.1 with
    | ok u =>
      obtain ⟨r', h', hq⟩ := writeAll_keeps hk ps r.2
      exact ⟨r', h', hk.trans hr hq⟩
    | err e => exact okP_ok hr

theorem writeFmt_keeps {fmt : Rust.Fmt → List (List UInt8)} {ws : List UInt8 → S → Rust.Out (Rust.Result Unit Unit × S)}
    {Rl : S → S → Prop} (hk : Keeps ws Rl) (a : Rust.Fmt) (st : S) : OkP (Rust.writeFmt fmt ws a st) (fun r => Rl st r.2) :=
  writeAll_keeps hk (fmt a) st

theorem writeAll_quiet {ws : List UInt8 → S → Rust.Out (Rust.Result Unit Unit × S)} (hws : ConsoleOk ws) :
    ∀ (ps : List (List UInt8)) (st : S), OkP (Rust.writeAll ws ps st) (fun r => Quiet st r.2)
  | [], st => okP_ok (quiet_refl st)
  | p :: ps, st => by
    unfold Rust.writeAll
    refine okP_bind (hws p st) ?_
    intro r hr
    cases r.1 with
    | ok u =>
      obtain ⟨r', h', hq⟩ := writeAll_quiet hws ps r.2
      exact ⟨r', h', quiet_trans hr hq⟩
    | err e => exact okP_ok hr

/-- **`writeln!` into the console is quiet**, for every formatter. -/
theorem writeFmt_quiet {fmt : Rust.Fmt → List (List UInt8)} {ws : List UInt8 → S → Rust.Out (Rust.Result Unit Unit × S)}
    (hws : ConsoleOk ws) (a : Rust.Fmt) (st : S) : OkP (Rust.writeFmt fmt ws a st) (fun r => Quiet st r.2) :=
  writeAll_quiet hws (fmt a) st

/-! ## The handler -/

section
variable {c : Fatal.Ctx} {fmt : Rust.Fmt → List (List UInt8)} {ws : List UInt8 → S → Rust.Out (Rust.Result Unit Unit × S)}
  {halt : S → Rust.Out (Unit × S)} {Rl : S → S → Prop}

theorem panic_blink_eq (st : S) : Fatal.panic_blink c halt st = halt st := bind_ret _

theorem fatal_stop_eq (code : UInt32) (st : S) : Fatal.fatal_stop c halt code st = halt st := by
  unfold Fatal.fatal_stop
  rw [panic_blink_eq]
  exact bind_ret _

theorem exception_class_ok (esr : UInt64) : OkP (Fatal.exception_class c esr) (fun _ => True) := by
  unfold Fatal.exception_class
  repeat (first | exact okP_ok True.intro | refine okP_ite (fun _ => ?_) (fun _ => ?_))

theorem forRangeStep_16 {α ρ : Type} (s : α) (body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)) :
    Rust.forRangeStep 0 31 2 s body = Rust.forStepN 16 0 2 s body := rfl

/-- The register dump (`vectors.rs:533-540`) and `fatal_stop(3)`. -/
theorem j_1_tail (hk : Keeps ws Rl) {frame : UInt64} (hf : frame.toNat + 800 < 2 ^ 64) {st0 st : S}
    (hq : Rl st0 st) : Tail halt (Rl st0) (Fatal.fatal_exception.j_1 c fmt ws halt frame st) := by
  unfold Fatal.fatal_exception.j_1
  rw [forRangeStep_16]
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e31 : (31 : UInt64).toNat = 31 := rfl
  refine tail_bind (forStep2_total (I := fun s => Rl st0 s) (J := fun _ => False) (top := 31) (by decide) ?_ 16 0 st
    (by decide) hq) ?_
  · intro i s hi hs
    refine okP_bind (okP_add (by rw [e1]; omega)) ?_
    intro t5 ht5
    rw [e1] at ht5
    refine okP_ite (fun h => ?_) (fun _ => ?_)
    · have h5 : t5.toNat < 31 := of_decide_eq_true h
      refine okP_bind (okP_index hi) ?_
      intro _ _
      refine okP_bind (okP_add (by rw [e1]; omega)) ?_
      intro _ _
      refine okP_bind (okP_add (by rw [e1]; omega)) ?_
      intro t8 ht8
      rw [e1] at ht8
      refine okP_bind (okP_index (by omega)) ?_
      intro _ _
      refine okP_bind (writeFmt_keeps hk _ _) ?_
      intro r hr
      exact okP_ok (hk.trans hs hr)
    · refine okP_bind (okP_index hi) ?_
      intro _ _
      refine okP_bind (writeFmt_keeps hk _ _) ?_
      intro r hr
      exact okP_ok (hk.trans hs hr)
  · intro c0 hc0
    refine loopThen_tail hc0 ?_ (fun x hx => hx.elim)
    intro s hs
    have e800 : (Fatal.TRAP_FRAME_SIZE c).toNat = 800 := rfl
    refine tail_bind (okP_add (by rw [e800]; omega)) ?_
    intro _ _
    refine tail_bind (writeFmt_keeps hk _ _) ?_
    intro r hr
    exact ⟨r.2, hk.trans hs hr, (bind_ret _).trans (fatal_stop_eq 3 r.2)⟩

/-- The current thread, core and `TTBR0` (`vectors.rs:516-532`), when
`TPIDR_EL1` is set. -/
theorem j_tail (hk : Keeps ws Rl) {frame : UInt64} (hf : frame.toNat + 800 < 2 ^ 64)
    (hT : c.TPIDR_EL1.toNat % 8 = 0) {st0 st : S} (hq : Rl st0 st) :
    Tail halt (Rl st0) (Fatal.fatal_exception.j c fmt ws halt frame st) := by
  unfold Fatal.fatal_exception.j
  refine tail_ite (fun h => ?_) (fun _ => j_1_tail hk hf hq)
  have hne : c.TPIDR_EL1 ≠ 0 := of_decide_eq_true h
  have h0 : c.TPIDR_EL1.toNat ≠ 0 := fun e => hne (UInt64.eq_of_toNat_eq e)
  refine tail_bind (x := Rust.objRef c.TPIDR_EL1) (Q := fun _ => True) ⟨c.TPIDR_EL1, ?_, True.intro⟩ ?_
  · unfold Rust.objRef
    rw [if_neg h0, if_pos hT]
  · intro _ _
    refine tail_bind (writeFmt_keeps hk _ _) ?_
    intro r hr
    exact j_1_tail hk hf (hk.trans hq hr)

/-- The SError note (`vectors.rs:507-511`). -/
theorem j_2_tail (hk : Keeps ws Rl) {frame : UInt64} (hf : frame.toNat + 800 < 2 ^ 64)
    (hT : c.TPIDR_EL1.toNat % 8 = 0) {st0 st : S} (hq : Rl st0 st) :
    Tail halt (Rl st0) (Fatal.fatal_exception.j_2 c fmt ws halt frame st) := by
  unfold Fatal.fatal_exception.j_2
  refine tail_bind (writeFmt_keeps hk _ _) ?_
  intro r hr
  exact j_tail hk hf hT (hk.trans hq hr)

/-- The SError syndrome's `AET`, `EA` and `DFSC` (`vectors.rs:497-505`). -/
theorem j_3_tail (hk : Keeps ws Rl) {frame : UInt64} (hf : frame.toNat + 800 < 2 ^ 64)
    (hT : c.TPIDR_EL1.toNat % 8 = 0) {esr : UInt64} {aet : List UInt8} {st0 st : S} (hq : Rl st0 st) :
    Tail halt (Rl st0) (Fatal.fatal_exception.j_3 c fmt ws halt frame esr aet st) := by
  unfold Fatal.fatal_exception.j_3
  refine tail_bind (writeFmt_keeps hk _ _) ?_
  intro r hr
  exact j_2_tail hk hf hT (hk.trans hq hr)

theorem kind_lt (kind : UInt64) : (kind &&& (15 : UInt64)).toNat < 16 := by
  rw [UInt64.toNat_and]
  show kind.toNat &&& (2 ^ 4 - 1) < 16
  rw [land_mod]
  exact Nat.mod_lt _ (by decide)

/-- A `for` loop whose body goes on with the state unchanged. -/
theorem forList_same {α ρ : Type} {body : α → S → Rust.Out (Rust.Ctl S ρ)} (hb : ∀ a s, body a s = .ok (.next s)) :
    ∀ (l : List α) (s : S), Rust.forList l s body = .ok (.next s)
  | [], _ => rfl
  | a :: l, s => by
    show Rust.bind (body a s) (fun c => match c with
      | .next s' => Rust.forList l s' body
      | .brk s' => .ok (.brk s')
      | .ret r => .ok (.ret r)) = _
    rw [hb a s, Rust.bind_ok]
    exact forList_same hb l s

/-- **`stop_other_cpus()`** (`kernel.rs:266-274`), the handler's first
call: it sets `PANICKED` and sends the reschedule IPI to every other
online core in `PERCPU` (`Rust.sendReschedIpi`: GIC writes, devices, not
memory of the model); nothing else of the state changes. -/
theorem stop_other_cpus_eq (st : S) : Fatal.stop_other_cpus c st = .ok ((), { st with PANICKED := true }) := by
  unfold Fatal.stop_other_cpus
  show Rust.bind (Rust.forList (Rust.Arr.toList c.PERCPU c.MAX_CPUS.toNat) { st with PANICKED := true } _) _ = _
  have hb : ∀ (a : UInt64) (s : S),
      (if ((decide (s.PerCpu_id a ≠ c.MPIDR_EL1 &&& (255 : UInt64))) && s.PerCpu_online a) = true then
        Rust.bind (Rust.sendReschedIpi (s.PerCpu_id a)) (fun _ => Rust.Out.ok (Rust.Ctl.next s))
      else Rust.Out.ok (Rust.Ctl.next s) : Rust.Out (Rust.Ctl S (Unit × S))) = .ok (.next s) := by
    intro a s
    by_cases h : ((decide (s.PerCpu_id a ≠ c.MPIDR_EL1 &&& (255 : UInt64))) && s.PerCpu_online a) = true
    · rw [if_pos h]
      rfl
    · rw [if_neg h]
  rw [forList_same hb, Rust.bind_ok]
  rfl

/-- The handler, for any relation the console keeps that holds from
`st0` to the state `stop_other_cpus` leaves. -/
theorem fatal_exception_tail (hk : Keeps ws Rl) (hT : c.TPIDR_EL1.toNat % 8 = 0) {frame : UInt64}
    (hf : frame.toNat + 800 < 2 ^ 64) (kind : UInt64) (st : S) {st0 : S} (h0 : Rl st0 { st with PANICKED := true }) :
    Tail halt (Rl st0) (Fatal.fatal_exception c fmt ws halt frame kind st) := by
  unfold Fatal.fatal_exception
  refine tail_bind (x := Fatal.stop_other_cpus c st) (Q := fun t => t.2 = { st with PANICKED := true })
    ⟨_, stop_other_cpus_eq st, rfl⟩ ?_
  intro t ht
  have q0 : Rl st0 t.2 := by rw [ht]; exact h0
  refine tail_bind (x := Fatal.cpu_id c) (Q := fun _ => True) ⟨c.MPIDR_EL1 &&& (255 : UInt64), rfl, True.intro⟩ ?_
  intro _ _
  refine tail_bind (okP_index (kind_lt kind)) ?_
  intro _ _
  refine tail_bind (writeFmt_keeps hk _ _) ?_
  intro r1 h1
  refine tail_bind (exception_class_ok _) ?_
  intro _ _
  refine tail_bind (writeFmt_keeps hk _ _) ?_
  intro r2 h2
  have q2 := hk.trans (hk.trans q0 h1) h2
  refine tail_ite (fun _ => ?_) (fun _ => j_tail hk hf hT q2)
  refine tail_ite (fun _ => ?_) (fun _ => ?_)
  · refine tail_bind (writeFmt_keeps hk _ _) ?_
    intro r3 h3
    exact j_2_tail hk hf hT (hk.trans q2 h3)
  · repeat (first | exact j_3_tail hk hf hT q2 | refine tail_ite (fun _ => ?_) (fun _ => ?_))

theorem quiet_panicked (st : S) : Quiet st { st with PANICKED := true } :=
  ⟨rfl, ⟨[], (List.append_nil _).symm, True.intro⟩⟩

/-- **The fatal-exception handler stops the other cores, prints its report
and stops.** For every formatter `fmt` (`core::fmt`), every console whose
`write_str` is quiet (`ConsoleOk`) and every `halt`,
`fatal_exception(frame, kind)` is `halt` run on a state `st1` that is
`Quiet` from `st`: the code before its call of `halt` (`stop_other_cpus()`,
the report, then `fatal_stop(3)` and `panic_blink()`) returns, with no
panic and no undefined behaviour, whatever the exception's syndrome and
kind, and it changes no memory of the translation and executes no TTBR0
write. What it changes is `PANICKED` (set by `stop_other_cpus`, a kernel
`static` and a field of the state, not memory: `Quiet` admits it as it
admits the objects' fields) and the console's and the GIC's device
registers (the IPIs); it only reads the frame, `ESR_EL1`, `FAR_EL1`,
`MPIDR_EL1`, `TPIDR_EL1`, this core's `PerCpu` and every `PerCpu`'s `id`
and `online`. Given that `TPIDR_EL1` is 8-aligned (0 until
`init_this_cpu`, as `__pt_cpu_setup` leaves it, then this core's
`&'static PerCpu`) and that the frame's 800 bytes do not wrap (the release
build wraps anyway; this is the debug build's overflow check of
`frame + TRAP_FRAME_SIZE`). -/
theorem fatal_exception_stops (hws : ConsoleOk ws) (hT : c.TPIDR_EL1.toNat % 8 = 0) {frame : UInt64}
    (hf : frame.toNat + 800 < 2 ^ 64) (kind : UInt64) (st : S) :
    Tail halt (Quiet st) (Fatal.fatal_exception c fmt ws halt frame kind st) :=
  fatal_exception_tail (keeps_quiet hws) hT hf kind st (quiet_panicked st)

/-- `Quiet`, and `PANICKED` stays set once it is. -/
def QuietP (st0 st : S) : Prop := Quiet st0 st ∧ (st0.PANICKED = true → st.PANICKED = true)

/-- A console that leaves `PANICKED` as it is (`PanicWriter::write_str`
is `UART.puts`: it does not touch it). -/
def ConsoleKeepsPanicked (ws : List UInt8 → S → Rust.Out (Rust.Result Unit Unit × S)) : Prop :=
  ∀ s st r, ws s st = .ok r → r.2.PANICKED = st.PANICKED

theorem keeps_quietP (hws : ConsoleOk ws) (hp : ConsoleKeepsPanicked ws) : Keeps ws QuietP := by
  refine ⟨fun s => ⟨quiet_refl s, fun h => h⟩, fun h1 h2 => ⟨quiet_trans h1.1 h2.1, fun h => h2.2 (h1.2 h)⟩, ?_⟩
  intro s st
  obtain ⟨r, hr, hq⟩ := hws s st
  exact ⟨r, hr, hq, fun h => by rw [hp s st r hr]; exact h⟩

/-- **The other cores are told to stop before `halt`.** With a console
that also leaves `PANICKED` alone, the state `halt` runs on has
`PANICKED` set (`irq_dispatch` on every other core then halts it at its
next interrupt, which the reschedule IPI raises), besides being `Quiet`
from `st`. -/
theorem fatal_exception_panicked (hws : ConsoleOk ws) (hp : ConsoleKeepsPanicked ws) (hT : c.TPIDR_EL1.toNat % 8 = 0)
    {frame : UInt64} (hf : frame.toNat + 800 < 2 ^ 64) (kind : UInt64) (st : S) :
    Tail halt (fun st1 => Quiet st st1 ∧ st1.PANICKED = true) (Fatal.fatal_exception c fmt ws halt frame kind st) := by
  obtain ⟨st1, hq, he⟩ := fatal_exception_tail (keeps_quietP hws hp) hT hf kind st
    (st0 := { st with PANICKED := true }) (Keeps.refl (keeps_quietP hws hp) _)
  exact ⟨st1, ⟨⟨hq.1.mem, hq.1.log⟩, hq.2 rfl⟩, he⟩

/-- **`fatal_exception` returns only if `halt` does**: under the same
conditions, every outcome `.ok r` of `fatal_exception` is an outcome of
`halt` on a `Quiet` state. -/
theorem fatal_exception_returns {r : Unit × S} (hws : ConsoleOk ws) (hT : c.TPIDR_EL1.toNat % 8 = 0) {frame : UInt64}
    (hf : frame.toNat + 800 < 2 ^ 64) {kind : UInt64} {st : S} (h : Fatal.fatal_exception c fmt ws halt frame kind st = .ok r) :
    ∃ st1, Quiet st st1 ∧ halt st1 = .ok r := by
  obtain ⟨st1, hq, he⟩ := fatal_exception_stops (halt := halt) (fmt := fmt) hws hT hf kind st
  exact ⟨st1, hq, he.symm.trans h⟩

end

/-- `arch::halt()` as a function of the state: `Rust.halt` (the core
stops, the run ends: `.panic`), the state unchanged up to it. -/
def haltSt (st : S) : Rust.Out (Unit × S) := Rust.bind Rust.halt (fun u => .ok (u, st))

/-- **`fatal_exception` never returns.** With `arch::halt` as it is
(`Rust.halt`: `msr daifset, #0xf`, then `wfe` for ever; the run ends),
the outcome of `fatal_exception(frame, kind)` is `.panic`, the end of the
run, for every formatter and every quiet console: not `.ok` (it does not
return to the fatal vector's `bl`) and not `.ub`. -/
theorem fatal_exception_no_return {c : Fatal.Ctx} {fmt : Rust.Fmt → List (List UInt8)}
    {ws : List UInt8 → S → Rust.Out (Rust.Result Unit Unit × S)} (hws : ConsoleOk ws) (hT : c.TPIDR_EL1.toNat % 8 = 0)
    {frame : UInt64} (hf : frame.toNat + 800 < 2 ^ 64) (kind : UInt64) (st : S) :
    Fatal.fatal_exception c fmt ws haltSt frame kind st = .panic := by
  obtain ⟨_, _, he⟩ := fatal_exception_stops (halt := haltSt) (fmt := fmt) hws hT hf kind st
  exact he


/-! ## With the fatal vector stubs, on the machine -/

/-- The page-table code's state once a fatal stub has written the trap
frame of `x` (the 800 bytes below `SP`): `m` with those bytes read off the
machine `z`. -/
def frameSt (m : Mmu.St) (x : XState) (z : State) : Mmu.St :=
  { m with mem := fun n => if enF x ≤ n ∧ n < enF x + 800 then UInt8.ofNat (z.mem (BitVec.ofNat 64 n)).toNat else m.mem n }

theorem frameSt_mem {m : Mmu.St} {x : XState} {z : State} (hm : x.core.mem = armMem m.mem)
    (hag : Agree z.mem x.core.mem (frW (enF x))) : z.mem = armMem (frameSt m x z).mem := by
  funext v
  show z.mem v = BitVec.ofNat 8 ((if enF x ≤ v.toNat ∧ v.toNat < enF x + 800 then
    UInt8.ofNat (z.mem (BitVec.ofNat 64 v.toNat)).toNat else m.mem v.toNat)).toNat
  by_cases hv : enF x ≤ v.toNat ∧ v.toNat < enF x + 800
  · rw [if_pos hv, UInt8.toNat_ofNat, BitVec.ofNat_toNat, Nat.mod_eq_of_lt (z.mem v).isLt, BitVec.ofNat_toNat]
  · rw [if_neg hv, hag v hv, hm]
    rfl

/-- **The fatal stubs keep `Mmu.RelF`**: their only writes are the trap
frame's 800 bytes, on a kernel stack (in no protected frame and in no frame
the model has free), and they change no translation register and no TLB
entry; the page-table code's state is the same, with the frame's bytes. -/
theorem fatal_stub_relF {σ : Sys} {x : XState} {z : State} {cm : Mmu.Ctx} {m : Mmu.St} (hr : Mmu.RelF cm σ m x.core)
    (hW : ∀ v, frW (enF x) v → ¬Protected σ (v / 4096) ∧ σ.owner (v / 4096) ≠ .free)
    (hag : Agree z.mem x.core.mem (frW (enF x))) (h1 : z.sys.TTBR0_EL1 = x.core.sys.TTBR0_EL1)
    (h2 : z.sys.TCR_EL1 = x.core.sys.TCR_EL1) (h3 : z.sys.SCTLR_EL1 = x.core.sys.SCTLR_EL1) (h4 : z.tlb = x.core.tlb) :
    Steps σ x.core σ z ∧ Mmu.RelF cm σ (frameSt m x z) z := by
  have hs : Steps σ x.core σ z := steps_one (trap_path_kstep (fun v hv => (hW v hv).1) hag h1 h2 h3 h4)
  have hrel : Mmu.Rel cm σ (frameSt m x z) z :=
    ⟨steps_good hr.rel.good hs, frameSt_mem hr.rel.mem hag, hr.rel.pool, hr.rel.coupled, hr.rel.live, hr.rel.asids,
      hr.rel.boot⟩
  refine ⟨hs, Mmu.relF_mem hr hrel rfl rfl ?_⟩
  intro n hn
  show (if enF x ≤ n ∧ n < enF x + 800 then UInt8.ofNat (z.mem (BitVec.ofNat 64 n)).toNat else m.mem n) = m.mem n
  by_cases hv : enF x ≤ n ∧ n < enF x + 800
  · exact ((hW n hv).2 hn).elim
  · rw [if_neg hv]

/-- **A quiet call keeps `Mmu.RelF`**: from a machine state whose memory
is the translation's, the state after a `Quiet` run (`land`: its
instructions, none a TTBR0 write, executed; the same memory) is reached by
`Steps` with the same abstract state, and `Mmu.RelF` still holds of it. -/
theorem quiet_relF {σ : Sys} {s : State} {cm : Mmu.Ctx} {m : Mmu.St} (hr : Mmu.RelF cm σ m s) {st st1 : S}
    (hm : st.mem = m.mem) (hq : Quiet st st1) :
    ∃ ins, st1.asm = st.asm ++ ins ∧ Steps σ s σ (land ins s st1.mem) ∧ Mmu.RelF cm σ m (land ins s st1.mem) := by
  obtain ⟨ins, hi, hn⟩ := hq.log
  have hsm : s.mem = armMem st.mem := by rw [hm]; exact hr.rel.mem
  have ha : Accepted σ ins st.mem st1.mem := ⟨allNoTtbr_allOk σ ins hn, fun x _ => by rw [hq.mem]⟩
  have hs := accepted_steps ha hsm
  have hm1 : (land ins s st1.mem).mem = armMem m.mem := by
    show armMem st1.mem = armMem m.mem
    rw [hq.mem, hm]
  exact ⟨ins, hi, hs, ⟨⟨steps_good hr.rel.good hs, hm1, hr.rel.pool, hr.rel.coupled, hr.rel.live, hr.rel.asids,
    hr.rel.boot⟩, hr.flist, hr.asid⟩⟩

/-- What the translation's context is on the machine at a fatal entry:
the system registers it reads (`mrs`), which the stub leaves as the
exception set them (`FatalOut.sys`). -/
structure Link (c : Fatal.Ctx) (s : State) : Prop where
  esr : c.ESR_EL1.toNat = s.sys.ESR_EL1.toNat
  far : c.FAR_EL1.toNat = s.sys.FAR_EL1.toNat
  tpidr : c.TPIDR_EL1.toNat = s.sys.TPIDR_EL1.toNat
  mpidr : c.MPIDR_EL1.toNat = s.sys.MPIDR_EL1.toNat

/-- **A fatal exception stops the kernel, through the Rust code too.**
From the first instruction of a fatal vector entry `e` (`FatalEntry e`:
every entry but the two EL0 paths and the EL1 IRQ), at EL1 with the
frame's 800 bytes below `SP_EL1` on a kernel stack (in no protected frame
and in no frame the model has free), in a state `Mmu.RelF`-related to the
page-table code's:

* the stub (`El1.fatal_path`, on its bytes: 43 steps) calls
  `fatal_exception(frame, e)` with the frame (`SP - 800`) holding the
  registers at the exception; the run there is `Steps` with the same
  abstract state, and `Mmu.RelF` (so `Good`) holds, with the frame's bytes;
* `fatal_exception` with the context the machine gives (`Link`, with
  `TPIDR_EL1` 8-aligned), for every formatter, every quiet console and
  every `halt`, on a state whose memory is the page-table code's, is
  `halt` run on a state `st1` reached by `Steps` with the same abstract
  state, `Mmu.RelF` still holding: up to its stopping point it writes no
  page-table frame, no user frame, no free frame and no TTBR0;
* with `arch::halt` (`haltSt`), its outcome is `.panic`: it never returns
  to the stub, whose `b .` (`El1.fatal_spin`) would hold the core at EL1
  anyway, with interrupts masked. -/
theorem fatal_vector_stops {σ : Sys} {r : State} {W : Nat → Prop} {x : XState} {e : Nat} (hf : FatalEntry e)
    (h : EntryPre r W x (32 * e)) (hc : CodeOk r W (handlerLo e) (handlerCode e))
    (hW : ∀ v, frW (enF x) v → ¬Protected σ (v / 4096) ∧ σ.owner (v / 4096) ≠ .free)
    {cm : Mmu.Ctx} {m : Mmu.St} (hr : Mmu.RelF cm σ m x.core)
    {c : Fatal.Ctx} (hl : Link c x.core) (hT : x.core.sys.TPIDR_EL1.toNat % 8 = 0)
    {fmt : Rust.Fmt → List (List UInt8)} {ws : List UInt8 → S → Rust.Out (Rust.Result Unit Unit × S)}
    (hws : ConsoleOk ws) :
    ∃ z, xrun 43 x = .normal z ∧ FatalOut x z (handlerLo e) e ∧ Link c z.core ∧
      Steps σ x.core σ z.core ∧ Mmu.RelF cm σ (frameSt m x z.core) z.core ∧
      ∀ (st : S), st.mem = (frameSt m x z.core).mem →
        (∀ halt, ∃ st1 ins, Fatal.fatal_exception c fmt ws halt (UInt64.ofNat (enF x)) (UInt64.ofNat e) st = halt st1 ∧
          Quiet st st1 ∧ st1.asm = st.asm ++ ins ∧ Steps σ z.core σ (land ins z.core st1.mem) ∧
          Mmu.RelF cm σ (frameSt m x z.core) (land ins z.core st1.mem)) ∧
        Fatal.fatal_exception c fmt ws haltSt (UInt64.ofNat (enF x)) (UInt64.ofNat e) st = .panic := by
  obtain ⟨z, hz, hO⟩ := fatal_path e hf h hc
  have hsys := hO.sys
  have h1 : z.core.sys.TTBR0_EL1 = x.core.sys.TTBR0_EL1 := by rw [hsys]
  have h2 : z.core.sys.TCR_EL1 = x.core.sys.TCR_EL1 := by rw [hsys]
  have h3 : z.core.sys.SCTLR_EL1 = x.core.sys.SCTLR_EL1 := by rw [hsys]
  obtain ⟨hs, hrz⟩ := fatal_stub_relF hr hW hO.mem h1 h2 h3 hO.tlb
  have hlz : Link c z.core :=
    ⟨by rw [hsys]; exact hl.esr, by rw [hsys]; exact hl.far, by rw [hsys]; exact hl.tpidr, by rw [hsys]; exact hl.mpidr⟩
  have hcT : c.TPIDR_EL1.toNat % 8 = 0 := by rw [hl.tpidr]; exact hT
  have hK := h.sp_ge
  have hS := x.core.SP_EL1.isLt
  have hF : (UInt64.ofNat (enF x)).toNat + 800 < 2 ^ 64 := by
    rw [UInt64.toNat_ofNat]
    unfold enF
    have e64 : UInt64.size = 2 ^ 64 := rfl
    rw [e64, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨z, hz, hO, hlz, hs, hrz, fun st hm => ⟨fun halt => ?_, fatal_exception_no_return hws hcT hF _ st⟩⟩
  obtain ⟨st1, hq, he⟩ := fatal_exception_stops (halt := halt) (fmt := fmt) hws hcT hF (UInt64.ofNat e) st
  obtain ⟨ins, hi, hs1, hr1⟩ := quiet_relF hrz hm hq
  exact ⟨st1, ins, he, hq, hi, hs1, hr1⟩

end PtOs.FatalRust

/-!
# The EL1 vector entries of pt-os, on the extracted bytes

The segments of `PtOs.El1Steps` composed into the paths every vector
entry other than 8 and 9 takes (all on the instruction words of the pinned
pt-os ELF):

* `takeException_vector`, `takeInterrupt_vector`: with `VBAR_EL1` at
  `__pt_vectors`, an exception enters entry `syncEntry p` (0 from EL1t, 4
  from EL1h, 8 from EL0) and an IRQ (FIQ) the next (second) one.
* `fatal_path` (43 steps): every entry `e` whose handler is `PT_FATAL e`
  (0–4, 6, 7, 10–15; 4 is `__pt_sync_el1h`) opens an 800-byte frame below
  `SP`, saves `x0`–`x30`, `ELR`, `SPSR`, `FPCR`, `FPSR`, `q0`–`q31` into it
  and calls `fatal_exception(frame, e)` with the return address at its
  `b .`; nothing outside the frame is written, `PSTATE` (EL1, `DAIF`
  masked) is untouched. `fatal_spin`: the `b .` never moves, so a fatal
  handler never returns to EL0 even if `fatal_exception` (`-> !`) did.
  `fatal_keeps` / `fatal_from_el0_keeps`: frames outside the new one, in
  particular a user's `TrapFrame` and `KCTX` block, are untouched.
  `el1_sync_fatal`: a synchronous exception at EL1h does exactly this with
  `e = 4`.
* `el1_irq_enter` (entry 5 and `__pt_irq_el1h` up to the call of
  `irq_stack_top`, 43 steps), `el1_irq_dispatch`, `el1_irq_exit` (the
  code between the Rust calls) and `el1_irq_return` (`b
  __pt_trap_return` and `__pt_trap_return`, 41 steps);
  `el1_irq_round_trip`: an IRQ taken at EL1h comes back to the interrupted
  instruction with `x0`–`x30`, `q0`–`q31`, `FPCR`, `FPSR`, `PSTATE` and
  `SP` restored, given what is assumed of the Rust calls
  (`ptos-spec/ASSUMPTIONS.md`).
* `el1_paths_good`: the fatal and IRQ paths are `KStep`s, so `Good` is
  kept.
* `vectors_layout`: the table is 2 KiB aligned and each of its 16 entries
  goes to its handler: 8 and 9 to the EL0 paths (`PtOs.Trap`), 5 to
  `__pt_irq_el1h`, every other one to `PT_FATAL e`.
-/

import PtOs.El1Steps
import PtOs.Trap

namespace PtOs

open Arm64

/-! ## Exception entry -/

/-- The vector-table entry a synchronous exception from `p` takes: 0 from
EL1t, 4 from EL1h, 8 from EL0. An IRQ takes the next one, an FIQ the one
after. -/
def syncEntry (p : PState) : Nat :=
  match p.EL with
  | .EL0 => 8
  | .EL1 => if p.SPSel = true then 4 else 0

theorem vbar_off (b : BitVec 64) (hv : b = ptVectorsAddr) (o : Nat) :
    BitVec.ofNat 64 (fld b 11 53 * 2048 + o) = BitVec.ofNat 64 (vecLo + o) := by
  rw [hv]
  rfl

theorem entry_off (p : PState) :
    (if (p.EL == .EL0) = true then 0x400 else if p.SPSel = true then 0x200 else 0) = 4 * (32 * syncEntry p) := by
  unfold syncEntry
  cases p.EL <;> cases p.SPSel <;> rfl

/-- **The vector of an exception.** -/
theorem takeException_vector (s : State) (e : Exception) (hv : s.sys.VBAR_EL1 = ptVectorsAddr) :
    (takeException s e).PC = BitVec.ofNat 64 (vecLo + 4 * (32 * syncEntry s.PSTATE)) := by
  show BitVec.ofNat 64 (fld s.sys.VBAR_EL1 11 53 * 2048 +
    (if (s.PSTATE.EL == .EL0) = true then 0x400 else if s.PSTATE.SPSel = true then 0x200 else 0)) = _
  rw [entry_off, vbar_off _ hv]

/-- An interrupt that is taken: the state it enters. -/
theorem takeInterrupt_some (s s' : State) (fiq : Bool) (h : takeInterrupt s fiq = .some s') :
    s' = { s with
      PC := BitVec.ofNat 64 (fld s.sys.VBAR_EL1 11 53 * 2048 +
        ((if (s.PSTATE.EL == .EL0) = true then 0x400 else if s.PSTATE.SPSel = true then 0x200 else 0) +
          (if fiq = true then 0x100 else 0x80)))
      PSTATE := { s.PSTATE with EL := .EL1, SPSel := true, D := true, A := true, I := true, F := true, IL := false }
      sys := { s.sys with ELR_EL1 := s.PC, SPSR_EL1 := spsrOf s.PSTATE } } := by
  unfold takeInterrupt at h
  by_cases hm : (if fiq = true then s.PSTATE.F else s.PSTATE.I) = true
  · rw [if_pos hm] at h
    cases h
  · rw [if_neg hm] at h
    exact (option_some_inj h).symm

/-- **The vector of an interrupt**: one entry (IRQ) or two (FIQ) after
the synchronous one. -/
theorem takeInterrupt_vector (s s' : State) (fiq : Bool) (hv : s.sys.VBAR_EL1 = ptVectorsAddr)
    (h : takeInterrupt s fiq = .some s') :
    s'.PC = BitVec.ofNat 64 (vecLo + 4 * (32 * (syncEntry s.PSTATE + if fiq = true then 2 else 1))) := by
  rw [takeInterrupt_some s s' fiq h]
  show BitVec.ofNat 64 (fld s.sys.VBAR_EL1 11 53 * 2048 +
    ((if (s.PSTATE.EL == .EL0) = true then 0x400 else if s.PSTATE.SPSel = true then 0x200 else 0) +
      (if fiq = true then 0x100 else 0x80))) = _
  rw [entry_off, vbar_off _ hv]
  cases fiq
  · show BitVec.ofNat 64 (vecLo + (4 * (32 * syncEntry s.PSTATE) + 0x80)) =
      BitVec.ofNat 64 (vecLo + 4 * (32 * (syncEntry s.PSTATE + 1)))
    exact congrArg (BitVec.ofNat 64) (by omega)
  · show BitVec.ofNat 64 (vecLo + (4 * (32 * syncEntry s.PSTATE) + 0x100)) =
      BitVec.ofNat 64 (vecLo + 4 * (32 * (syncEntry s.PSTATE + 2)))
    exact congrArg (BitVec.ofNat 64) (by omega)

/-- `ERET` with `SPSR_EL1` saved from an EL1h `PSTATE` (not illegal)
returns to it. -/
theorem spsr_el1h (n z c v d a i f : Bool) :
    bit (spsrOf ⟨n, z, c, v, d, a, i, f, .EL1, true, false⟩) 31 = n ∧
    bit (spsrOf ⟨n, z, c, v, d, a, i, f, .EL1, true, false⟩) 30 = z ∧
    bit (spsrOf ⟨n, z, c, v, d, a, i, f, .EL1, true, false⟩) 29 = c ∧
    bit (spsrOf ⟨n, z, c, v, d, a, i, f, .EL1, true, false⟩) 28 = v ∧
    bit (spsrOf ⟨n, z, c, v, d, a, i, f, .EL1, true, false⟩) 9 = d ∧
    bit (spsrOf ⟨n, z, c, v, d, a, i, f, .EL1, true, false⟩) 8 = a ∧
    bit (spsrOf ⟨n, z, c, v, d, a, i, f, .EL1, true, false⟩) 7 = i ∧
    bit (spsrOf ⟨n, z, c, v, d, a, i, f, .EL1, true, false⟩) 6 = f ∧
    fld (spsrOf ⟨n, z, c, v, d, a, i, f, .EL1, true, false⟩) 0 5 = 5 ∧
    bit (spsrOf ⟨n, z, c, v, d, a, i, f, .EL1, true, false⟩) 20 = false := by
  cases n <;> cases z <;> cases c <;> cases v <;> cases d <;> cases a <;> cases i <;> cases f <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem eret_el1h (s : State) (p : PState) (h : s.sys.SPSR_EL1 = spsrOf p) (hel : p.EL = .EL1)
    (hsp : p.SPSel = true) (hil : p.IL = false) : (eret s).PSTATE = p := by
  cases p with
  | mk n z c v d a i f el sp il =>
    have e1 : el = .EL1 := hel
    have e2 : sp = true := hsp
    have e3 : il = false := hil
    rw [e1, e2, e3] at h
    rw [e1, e2, e3]
    obtain ⟨b31, b30, b29, b28, b9, b8, b7, b6, hm, h20⟩ := spsr_el1h n z c v d a i f
    have l1 : (fld s.sys.SPSR_EL1 0 5 == 0 || fld s.sys.SPSR_EL1 0 5 == 4 || fld s.sys.SPSR_EL1 0 5 == 5) = true := by
      rw [h, hm] <;> rfl
    have l2 : (fld s.sys.SPSR_EL1 0 5 == 0) = false := by
      rw [h, hm] <;> rfl
    have l3 : (fld s.sys.SPSR_EL1 0 5 % 2 == 1) = true := by
      rw [h, hm] <;> rfl
    show ({ N := bit s.sys.SPSR_EL1 31, Z := bit s.sys.SPSR_EL1 30, C := bit s.sys.SPSR_EL1 29,
            V := bit s.sys.SPSR_EL1 28, D := bit s.sys.SPSR_EL1 9, A := bit s.sys.SPSR_EL1 8,
            I := bit s.sys.SPSR_EL1 7, F := bit s.sys.SPSR_EL1 6,
            EL := if (fld s.sys.SPSR_EL1 0 5 == 0 || fld s.sys.SPSR_EL1 0 5 == 4 || fld s.sys.SPSR_EL1 0 5 == 5) = true
              then (if (fld s.sys.SPSR_EL1 0 5 == 0) = true then .EL0 else .EL1) else s.PSTATE.EL,
            SPSel := if (fld s.sys.SPSR_EL1 0 5 == 0 || fld s.sys.SPSR_EL1 0 5 == 4 || fld s.sys.SPSR_EL1 0 5 == 5) = true
              then fld s.sys.SPSR_EL1 0 5 % 2 == 1 else s.PSTATE.SPSel,
            IL := bit s.sys.SPSR_EL1 20 || !(fld s.sys.SPSR_EL1 0 5 == 0 || fld s.sys.SPSR_EL1 0 5 == 4 ||
              fld s.sys.SPSR_EL1 0 5 == 5) } : PState) = _
    rw [if_pos l1, if_pos l1, l2, l3]
    rw [h, b31, b30, b29, b28, b9, b8, b7, b6, h20, hm]
    rfl

/-! ## The stack an EL1 path writes -/

/-- The kernel side of an exception taken with `SP_EL1 = S`: the vector
table in memory, and `[S - 800, S)` free stack that the path may write
(`W`), mapped by the identity. -/
structure El1Stack (r : State) (W : Nat → Prop) (S : Nat) : Prop where
  vec : CodeOk r W vecLo ptVectorsCode
  ge : 800 ≤ S
  al : S % 16 = 0
  wsub : ∀ v, frW (S - 800) v → W v
  write_id : ∀ va : BitVec 64, frW (S - 800) va.toNat → IdAt r W .WRITE va

/-- The first instruction of vector entry `e`, at EL1 on `SP_EL1 = S`. -/
theorem entry_pre {r : State} {W : Nat → Prop} {x : XState} {e : Nat} (hs : El1Stack r W x.core.SP_EL1.toNat)
    (hctx : Ctx r W x.core) (hpc : x.core.PC = BitVec.ofNat 64 (vecLo + 4 * (32 * e)))
    (hil : x.core.PSTATE.IL = false) (hel : x.core.PSTATE.EL = .EL1) (hsp : x.core.PSTATE.SPSel = true) :
    EntryPre r W x (32 * e) :=
  ⟨hctx, hpc, hs.vec, hil, hel, hsp, hs.ge, hs.al, hs.wsub, hs.write_id⟩

/-! ## From the entry into `PT_SAVE_REST` -/

section
variable {r : State} {W : Nat → Prop} {x y : XState} {B : Nat} {ws : List (BitVec 32)} {idx : Nat}

theorem entered_sp (h : EntryPre r W x idx) (he : Entered r W x y B) : y.core.SP_EL1 = BitVec.ofNat 64 (enF x) :=
  (congrArg State.SP_EL1 he.core).trans (entry_sub x h)

theorem entered_F (h : EntryPre r W x idx) (he : Entered r W x y B) : rsF y = enF x := by
  unfold rsF
  rw [entered_sp h he]
  have := (entry_K x h).1
  exact toNat_ofNat_lt (by omega)

theorem entered_frame (he : Entered r W x y B) : restFrame y = restFrame x := by
  unfold restFrame XState.rQ
  rw [he.core, he.V]
  rfl

theorem entered_pstate (he : Entered r W x y B) : y.core.PSTATE = x.core.PSTATE :=
  congrArg State.PSTATE he.core

theorem entry_lo (h : EntryPre r W x idx) :
    Span (entryMem x) (enF x) 0 16 (trapByte (restFrame x)) :=
  span_write (span_write (span_empty x.core.mem (enF x) 0 _) _ 8 (off_le (enF x) 800 0 8 _ (entry_K x h).1 (by decide))
      (trap_hv8 _ 0 0 (by decide) rfl (x.core.rX 0) rfl)) _ 8
    (off_le (enF x) 800 (0 + 8) 8 _ (entry_K x h).1 (by decide)) (trap_hv8 _ 1 (0 + 8) (by decide) rfl (x.core.rX 1) rfl)

/-- After the vector entry: `PT_SAVE_REST` of the handler at `B`. -/
theorem entered_save (h : EntryPre r W x idx) (he : Entered r W x y B) (hc : CodeOk r W B ws) (hlen : 37 ≤ ws.length)
    (hw : ∀ k, k < 37 → wordAt ws k = wordAt ptIrqEl1hCode k) : RestSavePre r W y B ws := by
  have eF := entered_F h he
  have ep := entered_pstate he
  have hK := entry_K x h
  refine ⟨he.ctx, he.pc, hc, hlen, hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ep]; exact h.il
  · rw [ep]; exact h.el
  · rw [ep]; exact h.spsel
  · rw [eF]; exact hK.2
  · rw [eF]; exact hK.1
  · rw [eF, entered_frame he, congrArg State.mem he.core]
    exact entry_lo h
  · rw [eF]; exact h.wsub
  · rw [eF]; exact h.write_id

end

/-! ## The fatal paths -/

/-- What a `PT_FATAL e` path leaves, from the vector entry `x` to the call
of `fatal_exception` in `z`, for the handler at `B`. -/
structure FatalOut (x z : XState) (B e : Nat) : Prop where
  pc : z.core.PC = BitVec.ofNat 64 (fatalExc + 4 * 0)
  /-- `fatal_exception`'s first argument: the frame, `SP - 800`. -/
  x0 : z.core.rX 0 = BitVec.ofNat 64 (enF x)
  /-- Its second: the entry. -/
  x1 : z.core.rX 1 = BitVec.ofNat 64 e
  /-- The return address: the handler's `b .`. -/
  x30 : z.core.rX 30 = BitVec.ofNat 64 (B + 4 * 40)
  /-- The frame holds the registers at the vector entry (`ELR`, `SPSR`
  being what the exception saved). -/
  frame : RestAt z.core.mem (enF x) (restFrame x)
  sp : z.core.SP_EL1 = BitVec.ofNat 64 (enF x)
  pstate : z.core.PSTATE = x.core.PSTATE
  sys : z.core.sys = x.core.sys
  spEl0 : z.core.SP_EL0 = x.core.SP_EL0
  tlb : z.core.tlb = x.core.tlb
  V : z.V = x.V
  /-- Nothing outside the frame is written. -/
  mem : Agree z.core.mem x.core.mem (frW (enF x))

section
variable {r : State} {W : Nat → Prop} {x y : XState} {B : Nat} {ws : List (BitVec 32)} {e : Nat}

theorem fatal_compose (h : EntryPre r W x (32 * e)) (he : Entered r W x y B) (hc : CodeOk r W B ws)
    (hlen : 37 ≤ ws.length) (hw : ∀ k, k < 37 → wordAt ws k = wordAt ptIrqEl1hCode k)
    (ht : ∀ y', AtPre r W y' B ws 37 → ∃ z, FatalTail y' z B e) :
    ∃ z, xrun 43 x = .normal z ∧ FatalOut x z B e := by
  have hs := entered_save h he hc hlen hw
  have eF := entered_F h he
  have ep := entered_pstate he
  have esp := entered_sp h he
  have efr := entered_frame he
  have esys := congrArg State.sys he.core
  have es0 := congrArg State.SP_EL0 he.core
  have etl := congrArg State.tlb he.core
  have emem := congrArg State.mem he.core
  have eV := he.V
  have hR := rsR hs
  have a1 := rsA33 hs
  obtain ⟨z, hz⟩ := ht (rs37 y B ws) ⟨rsC37 hs, rsP37 hs, hc, hs.il, hs.el, hs.spsel⟩
  refine ⟨z, xrun_comp (xrun_comp he.run (rs_run hs)) hz.run, ⟨hz.pc, ?_, hz.x1, hz.x30, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hz.x0]
    exact esp
  · rw [hz.mem, ← eF, ← efr]
    exact hR
  · rw [hz.sp]
    exact esp
  · rw [hz.pstate]
    exact ep
  · rw [hz.sys]
    exact esys
  · rw [hz.spEl0]
    exact es0
  · rw [hz.tlb]
    exact etl
  · rw [hz.V]
    exact eV
  · rw [hz.mem]
    rw [eF, emem] at a1
    exact agree_trans a1 he.agree (fun _ hv => hv)

end

/-- **The fatal paths.** From the first instruction of a vector entry `e`
whose handler is `PT_FATAL e` (`FatalEntry e`), at EL1 on `SP_EL1` with the
frame's 800 bytes below it writable: 43 steps later `fatal_exception` is
called with the frame (`x0 = SP - 800`) holding the registers at the
exception (`x0`–`x30`, `ELR`, `SPSR`, `FPCR`, `FPSR`, `q0`–`q31`), `x1 = e`
and the return address at the handler's `b .`; nothing but the frame is
written, and `PSTATE`, the system registers (translation, `VBAR`, `ELR`,
`SPSR`, `ESR`, `FAR`), `SP_EL0`, the TLB and the SIMD&FP registers are
unchanged. -/
theorem fatal_path {r : State} {W : Nat → Prop} {x : XState} (e : Nat) (hf : FatalEntry e)
    (h : EntryPre r W x (32 * e)) (hc : CodeOk r W (handlerLo e) (handlerCode e)) :
    ∃ z, xrun 43 x = .normal z ∧ FatalOut x z (handlerLo e) e := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fatal_compose h (en0_entered h) hc (by decide) (rest_words _ (by decide)) fun _ h' => ⟨_, fk0_tail h'⟩
  · exact fatal_compose h (en1_entered h) hc (by decide) (rest_words _ (by decide)) fun _ h' => ⟨_, fk1_tail h'⟩
  · exact fatal_compose h (en2_entered h) hc (by decide) (rest_words _ (by decide)) fun _ h' => ⟨_, fk2_tail h'⟩
  · exact fatal_compose h (en3_entered h) hc (by decide) (rest_words _ (by decide)) fun _ h' => ⟨_, fk3_tail h'⟩
  · exact fatal_compose h (en4_entered h) hc (by decide) (rest_words _ (by decide)) fun _ h' => ⟨_, fk4_tail h'⟩
  · exact fatal_compose h (en6_entered h) hc (by decide) (rest_words _ (by decide)) fun _ h' => ⟨_, fk6_tail h'⟩
  · exact fatal_compose h (en7_entered h) hc (by decide) (rest_words _ (by decide)) fun _ h' => ⟨_, fk7_tail h'⟩
  · exact fatal_compose h (en10_entered h) hc (by decide) (rest_words _ (by decide)) fun _ h' => ⟨_, fk10_tail h'⟩
  · exact fatal_compose h (en11_entered h) hc (by decide) (rest_words _ (by decide)) fun _ h' => ⟨_, fk11_tail h'⟩
  · exact fatal_compose h (en12_entered h) hc (by decide) (rest_words _ (by decide)) fun _ h' => ⟨_, fk12_tail h'⟩
  · exact fatal_compose h (en13_entered h) hc (by decide) (rest_words _ (by decide)) fun _ h' => ⟨_, fk13_tail h'⟩
  · exact fatal_compose h (en14_entered h) hc (by decide) (rest_words _ (by decide)) fun _ h' => ⟨_, fk14_tail h'⟩
  · exact fatal_compose h (en15_entered h) hc (by decide) (rest_words _ (by decide)) fun _ h' => ⟨_, fk15_tail h'⟩

/-- Exceptions and interrupts taken: `D`, `A`, `I`, `F` masked. -/
theorem takeInterrupt_masked (s : State) (fiq : Bool) (hi : s.PSTATE.I = true) (hf : s.PSTATE.F = true) :
    takeInterrupt s fiq = .none := by
  unfold takeInterrupt
  cases fiq
  · rw [if_pos (show (if false = true then s.PSTATE.F else s.PSTATE.I) = true from hi)]
  · rw [if_pos (show (if true = true then s.PSTATE.F else s.PSTATE.I) = true from hf)]

/-! ## A fatal handler never returns -/

theorem decode_bself : decode 0x14000000 = .B false (BitVec.ofNat 64 0) := rfl

theorem pc_add_zero (p : BitVec 64) : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p

/-- The `b .` at word 40 of a handler is a fixed point of the model. -/
theorem spin_step {r : State} {W : Nat → Prop} {z : XState} {B : Nat} {ws : List (BitVec 32)}
    (h : AtPre r W z B ws 40) (hl : 40 < ws.length) (hw : wordAt ws 40 = 0x14000000) : xstep z = .normal z := by
  have hs := xstep_exec z 0x14000000 (.B false (BitVec.ofNat 64 0)) { z.core with PC := z.core.PC + BitVec.ofNat 64 0 }
    (code_fetch h.code h.ctx 40 hl 0x14000000 hw h.pc) h.il rfl decode_bself
    (exec_b (translate z.core) z.core (BitVec.ofNat 64 0))
  rw [pc_add_zero, core_with_pc z.core z.core.PC rfl] at hs
  exact hs

theorem fatal_word40 (e : Nat) (hf : FatalEntry e) :
    40 < (handlerCode e).length ∧ wordAt (handlerCode e) 40 = 0x14000000 := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

/-- **A fatal handler never returns.** If `fatal_exception` (a Rust
`-> !`) ever came back to its return address, the handler's `b .` would
keep the core there for ever, at EL1: there is no path from a fatal
handler to EL0 (and with `I`, `F` masked, as the exception entry left
them, no interrupt is taken either: `takeInterrupt_masked`). -/
theorem fatal_spin {r : State} {W : Nat → Prop} {z : XState} (e : Nat) (hf : FatalEntry e)
    (h : AtPre r W z (handlerLo e) (handlerCode e) 40) : ∀ n, xrun n z = .normal z ∧ z.core.PSTATE.EL = .EL1 := by
  have hw := fatal_word40 e hf
  intro n
  refine ⟨?_, h.el⟩
  induction n with
  | zero => rfl
  | succ n ih => exact (xrun_succ_of_step n (spin_step h hw.1 hw.2)).trans ih

/-- **The fatal paths touch no other frame**: a trap frame (a user's
`TrapFrame`, say) or `KCTX` block outside the 800 bytes below `SP` is the
same when `fatal_exception` is called. -/
theorem fatal_keeps {x z : XState} {B e : Nat} (h : FatalOut x z B e) :
    (∀ (Fu : Nat) (fu : TrapFrame), TrapAt x.core.mem Fu fu → Fu + 800 ≤ 2 ^ 64 →
      (Fu + 800 ≤ enF x ∨ enF x + 800 ≤ Fu) → TrapAt z.core.mem Fu fu) ∧
    (∀ (C : Nat) (k : Kctx), KctxAt x.core.mem C k → C + 176 ≤ 2 ^ 64 →
      (C + 176 ≤ enF x ∨ enF x + 800 ≤ C) → KctxAt z.core.mem C k) :=
  ⟨fun _ _ ht hl hd => trap_agree ht h.mem (fun v h1 h2 hv => by
      have := hv.1
      have := hv.2
      omega) hl,
    fun _ _ hk hl hd => kctx_agree hk h.mem (fun v h1 h2 hv => by
      have := hv.1
      have := hv.2
      omega) hl⟩

/-! ## Into the EL1 vectors -/

/-- The state an exception or interrupt enters, at EL1h. -/
theorem entered_el1h (s : State) (hp : s.PSTATE = { q with EL := .EL1, SPSel := true, D := true, A := true, I := true,
      F := true, IL := false }) :
    s.PSTATE.IL = false ∧ s.PSTATE.EL = .EL1 ∧ s.PSTATE.SPSel = true ∧ s.PSTATE.I = true ∧ s.PSTATE.F = true := by
  rw [hp]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A synchronous exception at EL1 is fatal.** An instruction at EL1h
whose execution faults (`xstep x = .exception`) enters vector entry 4
(`__pt_sync_el1h`, `PT_FATAL 4`); 43 steps later `fatal_exception(frame,
4)` is called with the frame holding the registers at the fault, nothing
else written, and interrupts masked. At EL1t the same holds with entry 0.
-/
theorem el1_sync_fatal {r : State} {W : Nat → Prop} (x x' : XState) (ex : Exception) (hel : x.core.PSTATE.EL = .EL1)
    (hvbar : x.core.sys.VBAR_EL1 = ptVectorsAddr) (hx : xstep x = .exception ex x')
    (hs : El1Stack r W x.core.SP_EL1.toNat) (hctx : Ctx r W x'.core)
    (hc : CodeOk r W (handlerLo (syncEntry x.core.PSTATE)) (handlerCode (syncEntry x.core.PSTATE))) :
    syncEntry x.core.PSTATE ≠ 8 ∧
    ∃ z, xrun 43 x' = .normal z ∧ FatalOut x' z (handlerLo (syncEntry x.core.PSTATE)) (syncEntry x.core.PSTATE) ∧
      z.core.PSTATE.EL = .EL1 ∧ z.core.PSTATE.I = true ∧ z.core.PSTATE.F = true ∧
      z.core.sys.ELR_EL1 = ex.elr x.core.PC ∧ z.core.sys.SPSR_EL1 = spsrOf x.core.PSTATE := by
  rw [xstep_exception x ex x' hx]
  have hp : (takeException x.core ex).PSTATE = { x.core.PSTATE with EL := .EL1, SPSel := true, D := true, A := true,
      I := true, F := true, IL := false } := rfl
  obtain ⟨i1, i2, i3, i4, i5⟩ := entered_el1h _ hp
  have hE : syncEntry x.core.PSTATE = 0 ∨ syncEntry x.core.PSTATE = 4 := by
    unfold syncEntry
    rw [hel]
    cases x.core.PSTATE.SPSel
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hf : FatalEntry (syncEntry x.core.PSTATE) := by
    rcases hE with h0 | h4
    · exact Or.inl h0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  have hpre : EntryPre r W ⟨takeException x.core ex, x.V⟩ (32 * syncEntry x.core.PSTATE) := by
    rw [xstep_exception x ex x' hx] at hctx
    exact entry_pre hs hctx (takeException_vector x.core ex hvbar) i1 i2 i3
  obtain ⟨z, hz, hO⟩ := fatal_path _ hf hpre hc
  refine ⟨by rcases hE with h0 | h4 <;> rw [‹_›] <;> decide, z, hz, hO, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hO.pstate]; exact i2
  · rw [hO.pstate]; exact i4
  · rw [hO.pstate]; exact i5
  · rw [hO.sys]
    cases ex <;> rfl
  · rw [hO.sys]
    rfl

/-! ## The IRQ path at EL1 -/

/-- The state at a `bl` of `__pt_irq_el1h` into Rust (`target`), entered
at the vector in `x`: `x19` and the frame (`SP` at the vector minus 800)
are what the code after the call relies on. -/
structure IrqCall (x z : XState) (target ret : Nat) : Prop where
  pc : z.core.PC = BitVec.ofNat 64 (target + 4 * 0)
  x30 : z.core.rX 30 = BitVec.ofNat 64 ret
  x19 : z.core.rX 19 = BitVec.ofNat 64 (enF x)
  il : z.core.PSTATE.IL = false
  el : z.core.PSTATE.EL = .EL1
  spsel : z.core.PSTATE.SPSel = true
  frame : RestAt z.core.mem (enF x) (restFrame x)

/-- What is assumed of a Rust function called by `__pt_irq_el1h` in `z`
(AAPCS64, `ptos-spec/ASSUMPTIONS.md`): it comes back (`z'`) to `x30` at
EL1h with the callee-saved `x19` and `SP` as they were, without having
written the frame `F` (on the interrupted stack, below the Rust frames),
and with the kernel's identity map still mapping the handler,
`__pt_trap_return` and the frame (`irq_exit` may switch threads in
between). -/
structure Returns (z z' : XState) (F : Nat) (f : TrapFrame) : Prop where
  ctx : ∃ r W, Ctx r W z'.core ∧ CodeOk r W irq1Lo ptIrqEl1hCode ∧ CodeOk r W trLo ptTrapReturnCode ∧
    ∀ va : BitVec 64, frW F va.toNat → IdAt r W .READ va
  pc : z'.core.PC = z.core.rX 30
  il : z'.core.PSTATE.IL = false
  el : z'.core.PSTATE.EL = .EL1
  spsel : z'.core.PSTATE.SPSel = true
  x19 : z'.core.rX 19 = z.core.rX 19
  sp : z'.core.SP_EL1 = z.core.SP_EL1
  frame : RestAt z'.core.mem F f

/-- The frame registers loaded into a state (all but `SP_EL0`, which the
EL1 paths leave alone). -/
structure Restored1 (z : XState) (f : TrapFrame) : Prop where
  x : ∀ i, i < 31 → z.core.rX i = f.x i
  q : ∀ k, k < 32 → z.rQ k = f.q k
  fpcr : z.core.sys.FPCR = f.fpcr
  fpsr : z.core.sys.FPSR = f.fpsr
  elr : z.core.sys.ELR_EL1 = f.elr
  spsr : z.core.sys.SPSR_EL1 = f.spsr
  pc : z.core.PC = f.elr

section
variable {r : State} {W : Nat → Prop} {x y : XState} {f : TrapFrame}

theorem tr_restored (h : TrapRetPre r W y f) : Restored1 (tr40 y f) f :=
  { x := (forall_lt_succ (n := 30) (forall_lt_succ (n := 29) (forall_lt_succ (n := 28) (forall_lt_succ (n := 27) (forall_lt_succ (n := 26) (forall_lt_succ (n := 25) (forall_lt_succ (n := 24) (forall_lt_succ (n := 23) (forall_lt_succ (n := 22) (forall_lt_succ (n := 21) (forall_lt_succ (n := 20) (forall_lt_succ (n := 19) (forall_lt_succ (n := 18) (forall_lt_succ (n := 17) (forall_lt_succ (n := 16) (forall_lt_succ (n := 15) (forall_lt_succ (n := 14) (forall_lt_succ (n := 13) (forall_lt_succ (n := 12) (forall_lt_succ (n := 11) (forall_lt_succ (n := 10) (forall_lt_succ (n := 9) (forall_lt_succ (n := 8) (forall_lt_succ (n := 7) (forall_lt_succ (n := 6) (forall_lt_succ (n := 5) (forall_lt_succ (n := 4) (forall_lt_succ (n := 3) (forall_lt_succ (n := 2) (forall_lt_succ (n := 1) (forall_lt_succ (n := 0) forall_lt_zero rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl),
    q := (forall_lt_succ (n := 31) (forall_lt_succ (n := 30) (forall_lt_succ (n := 29) (forall_lt_succ (n := 28) (forall_lt_succ (n := 27) (forall_lt_succ (n := 26) (forall_lt_succ (n := 25) (forall_lt_succ (n := 24) (forall_lt_succ (n := 23) (forall_lt_succ (n := 22) (forall_lt_succ (n := 21) (forall_lt_succ (n := 20) (forall_lt_succ (n := 19) (forall_lt_succ (n := 18) (forall_lt_succ (n := 17) (forall_lt_succ (n := 16) (forall_lt_succ (n := 15) (forall_lt_succ (n := 14) (forall_lt_succ (n := 13) (forall_lt_succ (n := 12) (forall_lt_succ (n := 11) (forall_lt_succ (n := 10) (forall_lt_succ (n := 9) (forall_lt_succ (n := 8) (forall_lt_succ (n := 7) (forall_lt_succ (n := 6) (forall_lt_succ (n := 5) (forall_lt_succ (n := 4) (forall_lt_succ (n := 3) (forall_lt_succ (n := 2) (forall_lt_succ (n := 1) (forall_lt_succ (n := 0) forall_lt_zero rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl),
    fpcr := rfl, fpsr := rfl, elr := rfl, spsr := rfl, pc := rfl }

theorem irq_compose (h : EntryPre r W x (32 * 5)) (he : Entered r W x y irq1Lo) (hc : CodeOk r W irq1Lo ptIrqEl1hCode) :
    ∃ z, xrun 43 x = .normal z ∧ IrqCall x z irqStackTop (irq1Lo + 4 * 40) ∧ Ctx r W z.core ∧
      z.core.rX 0 = x.core.sys.TPIDR_EL1 ∧ z.core.SP_EL1 = BitVec.ofNat 64 (enF x) ∧
      z.core.PSTATE = x.core.PSTATE ∧ z.core.sys = x.core.sys ∧ z.core.tlb = x.core.tlb ∧ z.V = x.V ∧
      Agree z.core.mem x.core.mem (frW (enF x)) := by
  have hs := entered_save h he hc (by decide) (fun _ _ => rfl)
  have eF := entered_F h he
  have ep := entered_pstate he
  have esp := entered_sp h he
  have efr := entered_frame he
  have esys := congrArg State.sys he.core
  have etl := congrArg State.tlb he.core
  have emem := congrArg State.mem he.core
  have eV := he.V
  have hR := rsR hs
  have a1 := rsA33 hs
  have hk : AtPre r W (rs37 y irq1Lo ptIrqEl1hCode) irq1Lo ptIrqEl1hCode 37 :=
    ⟨rsC37 hs, rsP37 hs, hc, hs.il, hs.el, hs.spsel⟩
  have e0 : (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).core.rX 0 = y.core.sys.TPIDR_EL1 := rfl
  rw [esys] at e0
  rw [eF, emem] at a1
  rw [eF, efr] at hR
  have b1 : xrun 43 x = .normal (ik3 (rs37 y irq1Lo ptIrqEl1hCode)) :=
    xrun_comp (xrun_comp he.run (rs_run hs)) (ik_run hk)
  have b3 : (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).core.rX 30 = BitVec.ofNat 64 (irq1Lo + 4 * 40) :=
    pc_add4 _ irq1Lo 39 40 rfl (ikP2 hk)
  have b4 : (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).core.rX 19 = BitVec.ofNat 64 (enF x) := esp
  have b5 : (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).core.PSTATE = x.core.PSTATE := ep
  have b6 : (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).core.sys = x.core.sys := esys
  have b7 : RestAt (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).core.mem (enF x) (restFrame x) := hR
  have b8 : (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).core.SP_EL1 = BitVec.ofNat 64 (enF x) := esp
  have b9 : (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).core.tlb = x.core.tlb := etl
  have b10 : (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).V = x.V := eV
  have b11 : Agree (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).core.mem x.core.mem (frW (enF x)) :=
    agree_trans a1 he.agree (fun _ hv => hv)
  have b12 : (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).core.rX 0 = x.core.sys.TPIDR_EL1 := e0
  have c1 : (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).core.PSTATE.IL = false := by rw [b5]; exact h.il
  have c2 : (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).core.PSTATE.EL = .EL1 := by rw [b5]; exact h.el
  have c3 : (ik3 (rs37 y irq1Lo ptIrqEl1hCode)).core.PSTATE.SPSel = true := by rw [b5]; exact h.spsel
  have b13 : IrqCall x (ik3 (rs37 y irq1Lo ptIrqEl1hCode)) irqStackTop (irq1Lo + 4 * 40) :=
    ⟨ikP3 hk, b3, b4, c1, c2, c3, b7⟩
  exact ⟨_, b1, b13, ikC3 hk, b12, b8, b5, b6, b9, b10, b11⟩

/-- **IRQ entry at EL1 up to the Rust code** (vector entry 5 and
`__pt_irq_el1h` up to the call of `irq_stack_top`: 43 steps): the frame
800 bytes below `SP` holds the interrupted registers, `x19` points at it,
`irq_stack_top` is called with this core's `PerCpu` (`TPIDR_EL1`) and the
return address after the call; only the frame is written. -/
theorem el1_irq_enter (h : EntryPre r W x (32 * 5)) (hc : CodeOk r W irq1Lo ptIrqEl1hCode) :
    ∃ z, xrun 43 x = .normal z ∧ IrqCall x z irqStackTop (irq1Lo + 4 * 40) ∧ Ctx r W z.core ∧
      z.core.rX 0 = x.core.sys.TPIDR_EL1 ∧ z.core.SP_EL1 = BitVec.ofNat 64 (enF x) ∧
      z.core.PSTATE = x.core.PSTATE ∧ z.core.sys = x.core.sys ∧ z.core.tlb = x.core.tlb ∧ z.V = x.V ∧
      Agree z.core.mem x.core.mem (frW (enF x)) :=
  irq_compose h (en5_entered h) hc

/-- **`irq_stack_top` returned**: `SP` moves to the IRQ stack it returned
(`x0`) and `irq_dispatch` is called (2 steps), `x19` still at the frame. -/
theorem el1_irq_dispatch {z1 z2 : XState} (hc : IrqCall x z1 irqStackTop (irq1Lo + 4 * 40))
    (hr : Returns z1 z2 (enF x) (restFrame x)) :
    ∃ z3, xrun 2 z2 = .normal z3 ∧ IrqCall x z3 irqDispatch (irq1Lo + 4 * 42) ∧ z3.core.SP_EL1 = z2.core.rX 0 ∧
      z3.core.mem = z2.core.mem ∧ z3.core.tlb = z2.core.tlb ∧ z3.core.sys = z2.core.sys := by
  obtain ⟨r, W, hctx, hcode, _, _⟩ := hr.ctx
  have h : AtPre r W z2 irq1Lo ptIrqEl1hCode 40 := ⟨hctx, hr.pc.trans hc.x30, hcode, hr.il, hr.el, hr.spsel⟩
  have e19 := hr.x19.trans hc.x19
  have hfr := hr.frame
  exact ⟨im2 z2, im_run h, ⟨imP2 h, pc_add4 _ irq1Lo 41 42 rfl (imP1 h), e19, hr.il, hr.el, hr.spsel, hfr⟩, rfl, rfl,
    rfl, rfl⟩

/-- **`irq_dispatch` returned**: `SP` back at the frame (`mov sp, x19`)
and `irq_exit` is called (2 steps). -/
theorem el1_irq_exit {z3 z4 : XState} (hc : IrqCall x z3 irqDispatch (irq1Lo + 4 * 42))
    (hr : Returns z3 z4 (enF x) (restFrame x)) :
    ∃ z5, xrun 2 z4 = .normal z5 ∧ IrqCall x z5 irqExit (irq1Lo + 4 * 44) ∧ z5.core.SP_EL1 = BitVec.ofNat 64 (enF x) ∧
      z5.core.mem = z4.core.mem ∧ z5.core.tlb = z4.core.tlb ∧ z5.core.sys = z4.core.sys := by
  obtain ⟨r, W, hctx, hcode, _, _⟩ := hr.ctx
  have h : AtPre r W z4 irq1Lo ptIrqEl1hCode 42 := ⟨hctx, hr.pc.trans hc.x30, hcode, hr.il, hr.el, hr.spsel⟩
  have e19 := hr.x19.trans hc.x19
  have hfr := hr.frame
  exact ⟨ix2 z4, ix_run h, ⟨ixP2 h, pc_add4 _ irq1Lo 43 44 rfl (ixP1 h), e19, hr.il, hr.el, hr.spsel, hfr⟩, e19, rfl,
    rfl, rfl⟩

/-- **`irq_exit` returned: back to the interrupted code** (`b
__pt_trap_return` and `__pt_trap_return`: 41 steps). Every register the
frame holds is loaded back (`x0`–`x30`, `q0`–`q31`, `FPCR`, `FPSR`, `ELR`,
`SPSR`), the frame popped (`SP = F + 800`) and the `eret` returns to
`ELR` with `PSTATE` from `SPSR`. -/
theorem el1_irq_return {z5 z6 : XState} (hK : enF x + 800 ≤ 2 ^ 64 ∧ enF x % 16 = 0)
    (hc : IrqCall x z5 irqExit (irq1Lo + 4 * 44)) (hsp : z5.core.SP_EL1 = BitVec.ofNat 64 (enF x))
    (hr : Returns z5 z6 (enF x) (restFrame x)) :
    ∃ w, xrun 41 z6 = .normal w ∧ Restored1 w (restFrame x) ∧ w.core.SP_EL1 = BitVec.ofNat 64 (enF x + 800) ∧
      (∀ p : PState, x.core.sys.SPSR_EL1 = spsrOf p → p.EL = .EL1 → p.SPSel = true → p.IL = false →
        w.core.PSTATE = p) ∧
      w.core.mem = z6.core.mem ∧ w.core.tlb = z6.core.tlb ∧ w.core.sys.TTBR0_EL1 = z6.core.sys.TTBR0_EL1 ∧
      w.core.sys.TCR_EL1 = z6.core.sys.TCR_EL1 ∧ w.core.sys.SCTLR_EL1 = z6.core.sys.SCTLR_EL1 := by
  obtain ⟨r, W, hctx, hcode, htr, hrd⟩ := hr.ctx
  have h : AtPre r W z6 irq1Lo ptIrqEl1hCode 44 := ⟨hctx, hr.pc.trans hc.x30, hcode, hr.il, hr.el, hr.spsel⟩
  have e6 : z6.core.SP_EL1 = BitVec.ofNat 64 (enF x) := hr.sp.trans hsp
  have eF : trF (ib1 z6) = enF x := by
    show z6.core.SP_EL1.toNat = _
    rw [e6]
    exact toNat_ofNat_lt (by omega)
  have ht : TrapRetPre r W (ib1 z6) (restFrame x) := by
    refine ⟨ibC1 h, ibP1 h, htr, hr.il, hr.el, hr.spsel, ?_, ?_, ?_, ?_⟩
    · rw [eF]; exact hK.2
    · rw [eF]; exact hK.1
    · rw [eF]; exact hr.frame
    · rw [eF]; exact hrd
  refine ⟨tr40 (ib1 z6) (restFrame x), xrun_comp (ib_run h) (tr_run ht), tr_restored ht, ?_,
    fun p hp h1 h2 h3 => eret_el1h (tr39 (ib1 z6) (restFrame x)).core p hp h1 h2 h3, rfl, rfl, rfl, rfl, rfl⟩
  show z6.core.SP_EL1 + BitVec.ofNat 64 800 = _
  rw [e6, ofNat_add_ofNat]

end

/-- **An IRQ at EL1 comes back.** Kernel code at EL1h with IRQs unmasked
(`s`), `VBAR_EL1` at `__pt_vectors` and 800 bytes of stack below `SP`:
the IRQ enters vector entry 5 and, 43 steps later, `irq_stack_top` is
called. If it, `irq_dispatch` and `irq_exit` return as AAPCS64 says
(`Returns`, the assumption on the Rust code), after `43 + n1 + 2 + n2 + 2
+ n3 + 41` steps the core is back at the interrupted instruction with
`x0`–`x30`, `q0`–`q31`, `FPCR`, `FPSR`, `SP` and `PSTATE` as they were. -/
theorem el1_irq_round_trip {r : State} {W : Nat → Prop} (s s' : State) (V : Fin 32 → BitVec 128)
    (hel : s.PSTATE.EL = .EL1) (hspsel : s.PSTATE.SPSel = true) (hil : s.PSTATE.IL = false)
    (hvbar : s.sys.VBAR_EL1 = ptVectorsAddr) (hi : takeInterrupt s false = .some s')
    (hs : El1Stack r W s.SP_EL1.toNat) (hctx : Ctx r W s') (hc : CodeOk r W irq1Lo ptIrqEl1hCode) :
    ∃ z1, xrun 43 ⟨s', V⟩ = .normal z1 ∧ IrqCall ⟨s', V⟩ z1 irqStackTop (irq1Lo + 4 * 40) ∧
      z1.core.rX 0 = s.sys.TPIDR_EL1 ∧
    ∀ (n1 : Nat) (z2 : XState), xrun n1 z1 = .normal z2 → Returns z1 z2 (enF ⟨s', V⟩) (restFrame ⟨s', V⟩) →
    ∃ z3, xrun 2 z2 = .normal z3 ∧ IrqCall ⟨s', V⟩ z3 irqDispatch (irq1Lo + 4 * 42) ∧
      z3.core.SP_EL1 = z2.core.rX 0 ∧
    ∀ (n2 : Nat) (z4 : XState), xrun n2 z3 = .normal z4 → Returns z3 z4 (enF ⟨s', V⟩) (restFrame ⟨s', V⟩) →
    ∃ z5, xrun 2 z4 = .normal z5 ∧ IrqCall ⟨s', V⟩ z5 irqExit (irq1Lo + 4 * 44) ∧
    ∀ (n3 : Nat) (z6 : XState), xrun n3 z5 = .normal z6 → Returns z5 z6 (enF ⟨s', V⟩) (restFrame ⟨s', V⟩) →
    ∃ w, xrun (43 + n1 + 2 + n2 + 2 + n3 + 41) ⟨s', V⟩ = .normal w ∧
      (∀ i, i < 31 → w.core.rX i = s.rX i) ∧ (∀ k, k < 32 → w.rQ k = (XState.mk s V).rQ k) ∧
      w.core.sys.FPCR = s.sys.FPCR ∧ w.core.sys.FPSR = s.sys.FPSR ∧ w.core.PC = s.PC ∧
      w.core.PSTATE = s.PSTATE ∧ w.core.SP_EL1 = s.SP_EL1 := by
  have es' := takeInterrupt_some s s' false hi
  have hpc : s'.PC = BitVec.ofNat 64 (vecLo + 4 * (32 * 5)) := by
    have := takeInterrupt_vector s s' false hvbar hi
    rw [this]
    unfold syncEntry
    rw [hel, if_pos hspsel]
    rfl
  have hp : s'.PSTATE = { s.PSTATE with EL := .EL1, SPSel := true, D := true, A := true, I := true, F := true,
      IL := false } := by rw [es']
  obtain ⟨i1, i2, i3, _, _⟩ := entered_el1h s' hp
  have hsp : s'.SP_EL1 = s.SP_EL1 := by rw [es']
  have hs' : El1Stack r W s'.SP_EL1.toNat := by rw [hsp]; exact hs
  have h : EntryPre r W ⟨s', V⟩ (32 * 5) := entry_pre hs' hctx hpc i1 i2 i3
  have hK := entry_K ⟨s', V⟩ h
  obtain ⟨z1, hz1, hc1, _, h0, _⟩ := el1_irq_enter h hc
  refine ⟨z1, hz1, hc1, h0.trans (by rw [es']), fun n1 z2 hz2 hr2 => ?_⟩
  obtain ⟨z3, hz3, hc3, hsp3, _⟩ := el1_irq_dispatch hc1 hr2
  refine ⟨z3, hz3, hc3, hsp3, fun n2 z4 hz4 hr4 => ?_⟩
  obtain ⟨z5, hz5, hc5, hsp5, _⟩ := el1_irq_exit hc3 hr4
  refine ⟨z5, hz5, hc5, fun n3 z6 hz6 hr6 => ?_⟩
  obtain ⟨w, hw, hR, hwsp, hwp, _⟩ := el1_irq_return hK hc5 hsp5 hr6
  have hrun : xrun (43 + n1 + 2 + n2 + 2 + n3 + 41) ⟨s', V⟩ = .normal w :=
    xrun_comp (xrun_comp (xrun_comp (xrun_comp (xrun_comp (xrun_comp hz1 hz2) hz3) hz4) hz5) hz6) hw
  have hR' : s'.R = s.R := by rw [es']
  have hspsr : s'.sys.SPSR_EL1 = spsrOf s.PSTATE := by rw [es']
  refine ⟨w, hrun, fun i hi' => (hR.x i hi').trans ?_, fun k hk => hR.q k hk, ?_, ?_, ?_, ?_, ?_⟩
  · show s'.rX i = s.rX i
    unfold State.rX
    rw [hR']
  · rw [hR.fpcr]
    show s'.sys.FPCR = _
    rw [es']
  · rw [hR.fpsr]
    show s'.sys.FPSR = _
    rw [es']
  · rw [hR.pc]
    show s'.sys.ELR_EL1 = _
    rw [es']
  · exact hwp s.PSTATE hspsr hel hspsel hil
  · rw [hwsp]
    show BitVec.ofNat 64 (s'.SP_EL1.toNat - 800 + 800) = _
    rw [hsp, Nat.sub_add_cancel hs.ge, BitVec.ofNat_toNat]

/-! ## The vector table -/

/-- **Every entry of `__pt_vectors`.** The table is 2 KiB aligned (what
`VBAR_EL1` requires). Each of its 16 entries goes to its handler
(`handlerLo e`): entries 8 and 9 (lower EL, AArch64, synchronous and IRQ)
to the EL0 paths `__pt_el0_sync` and `__pt_el0_irq` (`PtOs.Trap`), every
other one by `PT_ENTRY` (`sub sp, sp, #0x320; stp x0, x1, [sp]; b
handler`, `Entered`); entry 5 (IRQ at EL1h) to `__pt_irq_el1h`, and every
other one (`FatalEntry`) to a handler that is `PT_SAVE_REST` followed by
`PT_FATAL e` (`mov x0, sp; mov x1, #e; bl fatal_exception; b .`). -/
theorem vectors_layout :
    ptVectorsAddr.toNat % 2048 = 0 ∧
    (∀ e, e < 16 → e ≠ 8 → e ≠ 9 →
      wordAt ptVectorsCode (32 * e) = 0xd10c83ff ∧ wordAt ptVectorsCode (32 * e + 1) = 0xa90007e0 ∧
      ∀ (r : State) (W : Nat → Prop) (x : XState), EntryPre r W x (32 * e) → ∃ y, Entered r W x y (handlerLo e)) ∧
    (∀ (r : State) (W : Nat → Prop) (y : XState) (fp : BitVec 64), VecPre r W y (32 * 8) fp →
      ∃ z, xrun 3 y = .normal z ∧ z.core.PC = BitVec.ofNat 64 (handlerLo 8 + 4 * 0)) ∧
    (∀ (r : State) (W : Nat → Prop) (y : XState) (fp : BitVec 64), VecPre r W y (32 * 9) fp →
      ∃ z, xrun 3 y = .normal z ∧ z.core.PC = BitVec.ofNat 64 (handlerLo 9 + 4 * 0)) ∧
    (∀ e, e < 16 → e = 5 ∨ e = 8 ∨ e = 9 ∨ FatalEntry e) ∧
    (∀ e, FatalEntry e →
      (∀ k, k < 37 → wordAt (handlerCode e) k = wordAt ptIrqEl1hCode k) ∧
      40 < (handlerCode e).length ∧ wordAt (handlerCode e) 40 = 0x14000000 ∧
      ∀ (r : State) (W : Nat → Prop) (y : XState), AtPre r W y (handlerLo e) (handlerCode e) 37 →
        ∃ z, FatalTail y z (handlerLo e) e) := by
  refine ⟨by decide, (forall_lt_succ (n := 15) (forall_lt_succ (n := 14) (forall_lt_succ (n := 13) (forall_lt_succ (n := 12) (forall_lt_succ (n := 11) (forall_lt_succ (n := 10) (forall_lt_succ (n := 9) (forall_lt_succ (n := 8) (forall_lt_succ (n := 7) (forall_lt_succ (n := 6) (forall_lt_succ (n := 5) (forall_lt_succ (n := 4) (forall_lt_succ (n := 3) (forall_lt_succ (n := 2) (forall_lt_succ (n := 1) (forall_lt_succ (n := 0) forall_lt_zero (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en0_entered h⟩⟩)) (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en1_entered h⟩⟩)) (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en2_entered h⟩⟩)) (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en3_entered h⟩⟩)) (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en4_entered h⟩⟩)) (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en5_entered h⟩⟩)) (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en6_entered h⟩⟩)) (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en7_entered h⟩⟩)) (fun h8 h9 => absurd rfl h8)) (fun h8 h9 => absurd rfl h9)) (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en10_entered h⟩⟩)) (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en11_entered h⟩⟩)) (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en12_entered h⟩⟩)) (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en13_entered h⟩⟩)) (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en14_entered h⟩⟩)) (fun _ _ => ⟨by decide, by decide, fun _ _ _ h => ⟨_, en15_entered h⟩⟩)),
    fun _ _ _ _ h => ⟨_, vs_run h, vsP3 h⟩, fun _ _ _ _ h => ⟨_, vi_run h, viP3 h⟩, (forall_lt_succ (n := 15) (forall_lt_succ (n := 14) (forall_lt_succ (n := 13) (forall_lt_succ (n := 12) (forall_lt_succ (n := 11) (forall_lt_succ (n := 10) (forall_lt_succ (n := 9) (forall_lt_succ (n := 8) (forall_lt_succ (n := 7) (forall_lt_succ (n := 6) (forall_lt_succ (n := 5) (forall_lt_succ (n := 4) (forall_lt_succ (n := 3) (forall_lt_succ (n := 2) (forall_lt_succ (n := 1) (forall_lt_succ (n := 0) forall_lt_zero (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))), fun e hf => ?_⟩
  have hw := fatal_word40 e hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rest_words _ (by decide), hw.1, hw.2, fun _ _ _ h => ⟨_, fk0_tail h⟩⟩
  · exact ⟨rest_words _ (by decide), hw.1, hw.2, fun _ _ _ h => ⟨_, fk1_tail h⟩⟩
  · exact ⟨rest_words _ (by decide), hw.1, hw.2, fun _ _ _ h => ⟨_, fk2_tail h⟩⟩
  · exact ⟨rest_words _ (by decide), hw.1, hw.2, fun _ _ _ h => ⟨_, fk3_tail h⟩⟩
  · exact ⟨rest_words _ (by decide), hw.1, hw.2, fun _ _ _ h => ⟨_, fk4_tail h⟩⟩
  · exact ⟨rest_words _ (by decide), hw.1, hw.2, fun _ _ _ h => ⟨_, fk6_tail h⟩⟩
  · exact ⟨rest_words _ (by decide), hw.1, hw.2, fun _ _ _ h => ⟨_, fk7_tail h⟩⟩
  · exact ⟨rest_words _ (by decide), hw.1, hw.2, fun _ _ _ h => ⟨_, fk10_tail h⟩⟩
  · exact ⟨rest_words _ (by decide), hw.1, hw.2, fun _ _ _ h => ⟨_, fk11_tail h⟩⟩
  · exact ⟨rest_words _ (by decide), hw.1, hw.2, fun _ _ _ h => ⟨_, fk12_tail h⟩⟩
  · exact ⟨rest_words _ (by decide), hw.1, hw.2, fun _ _ _ h => ⟨_, fk13_tail h⟩⟩
  · exact ⟨rest_words _ (by decide), hw.1, hw.2, fun _ _ _ h => ⟨_, fk14_tail h⟩⟩
  · exact ⟨rest_words _ (by decide), hw.1, hw.2, fun _ _ _ h => ⟨_, fk15_tail h⟩⟩

/-! ## The EL1 paths preserve `Good` -/

theorem same_good {σ : Sys} {s s' : State} (hm : s'.mem = s.mem) (h1 : s'.sys.TTBR0_EL1 = s.sys.TTBR0_EL1)
    (h2 : s'.sys.TCR_EL1 = s.sys.TCR_EL1) (h3 : s'.sys.SCTLR_EL1 = s.sys.SCTLR_EL1) (h4 : s'.tlb = s.tlb)
    (hg : Good σ s) : Good σ s' := by
  have hag : Agree s'.mem s.mem (fun _ => False) := by
    rw [hm]
    exact agree_self _
  exact kstep_good hg (trap_path_kstep (fun _ hv => False.elim hv) hag h1 h2 h3 h4)

/-- **`Good` is preserved** by the fatal paths and by every piece of the
IRQ path at EL1, when the frame below `SP` is not a table frame (it is on
a kernel stack). -/
theorem el1_paths_good {σ : Sys} {r : State} {W : Nat → Prop} {x : XState}
    (hW : ∀ v, frW (enF x) v → ¬Protected σ (v / 4096)) (hg : Good σ x.core) :
    (∀ e, FatalEntry e → EntryPre r W x (32 * e) → CodeOk r W (handlerLo e) (handlerCode e) →
      ∃ z, xrun 43 x = .normal z ∧ Good σ z.core) ∧
    (EntryPre r W x (32 * 5) → CodeOk r W irq1Lo ptIrqEl1hCode → ∃ z, xrun 43 x = .normal z ∧ Good σ z.core) := by
  refine ⟨fun e hf h hc => ?_, fun h hc => ?_⟩
  · obtain ⟨z, hz, hO⟩ := fatal_path e hf h hc
    have hs := hO.sys
    have h1 : z.core.sys.TTBR0_EL1 = x.core.sys.TTBR0_EL1 := by rw [hs]
    have h2 : z.core.sys.TCR_EL1 = x.core.sys.TCR_EL1 := by rw [hs]
    have h3 : z.core.sys.SCTLR_EL1 = x.core.sys.SCTLR_EL1 := by rw [hs]
    exact ⟨z, hz, kstep_good hg (trap_path_kstep hW hO.mem h1 h2 h3 hO.tlb)⟩
  · obtain ⟨z, hz, _, _, _, _, _, hs, h4, _, hag⟩ := el1_irq_enter h hc
    have h1 : z.core.sys.TTBR0_EL1 = x.core.sys.TTBR0_EL1 := by rw [hs]
    have h2 : z.core.sys.TCR_EL1 = x.core.sys.TCR_EL1 := by rw [hs]
    have h3 : z.core.sys.SCTLR_EL1 = x.core.sys.SCTLR_EL1 := by rw [hs]
    exact ⟨z, hz, kstep_good hg (trap_path_kstep hW hag h1 h2 h3 h4)⟩

/-- The code between and after the Rust calls of the EL1 IRQ path writes
no memory and no translation register: `Good` is preserved. -/
theorem el1_irq_tail_good {σ : Sys} {x z1 z2 z3 z4 z5 z6 : XState}
    (hc1 : IrqCall x z1 irqStackTop (irq1Lo + 4 * 40)) (hr2 : Returns z1 z2 (enF x) (restFrame x))
    (hc3 : IrqCall x z3 irqDispatch (irq1Lo + 4 * 42)) (hr4 : Returns z3 z4 (enF x) (restFrame x))
    (hc5 : IrqCall x z5 irqExit (irq1Lo + 4 * 44)) (hsp5 : z5.core.SP_EL1 = BitVec.ofNat 64 (enF x))
    (hr6 : Returns z5 z6 (enF x) (restFrame x)) (hK : enF x + 800 ≤ 2 ^ 64 ∧ enF x % 16 = 0) :
    (Good σ z2.core → ∃ z, xrun 2 z2 = .normal z ∧ Good σ z.core) ∧
    (Good σ z4.core → ∃ z, xrun 2 z4 = .normal z ∧ Good σ z.core) ∧
    (Good σ z6.core → ∃ z, xrun 41 z6 = .normal z ∧ Good σ z.core) := by
  refine ⟨fun hg => ?_, fun hg => ?_, fun hg => ?_⟩
  · obtain ⟨z, hz, _, _, hm, ht, hs⟩ := el1_irq_dispatch hc1 hr2
    exact ⟨z, hz, same_good hm (by rw [hs]) (by rw [hs]) (by rw [hs]) ht hg⟩
  · obtain ⟨z, hz, _, _, hm, ht, hs⟩ := el1_irq_exit hc3 hr4
    exact ⟨z, hz, same_good hm (by rw [hs]) (by rw [hs]) (by rw [hs]) ht hg⟩
  · obtain ⟨z, hz, _, _, _, hm, ht, h1, h2, h3⟩ := el1_irq_return hK hc5 hsp5 hr6
    exact ⟨z, hz, same_good hm h1 h2 h3 ht hg⟩

end PtOs

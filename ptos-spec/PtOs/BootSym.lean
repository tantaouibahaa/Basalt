/-!
# Running boot code: Hoare triples over a partly known state

pt-os's boot code (`src/arch/boot.rs`) runs on a state that is mostly
unknown (whatever the firmware left) but in which every register the code
uses is set to a known value before it is read. `At s0 p m s` says what is
known of `s`, a state reached from the entry state `s0`:

* `p : Pt`, a closed record: the PC, the values of some general registers
  (`regs`, looked up with `getR`), `SP_EL1` and `NZCV` when known, the
  system registers written so far (`sysw`, newest first, applied to
  `s0`'s with `applySys`), and whether the TLB has been emptied;
* `m`, the memory (a term: the entry memory with the code's stores);
* EL1h, `PSTATE.IL = 0`, and `SP_EL0`, `DAIF` and the exclusive monitor as
  at entry.

`Triple (At s0 p m) 1 (At s0 p' m')` (`Arm64.Triple`) is then proved once
per instruction form (`at_*` below), with side conditions that are closed
computations on `p` for the code's concrete values (`rfl`), or arithmetic
for the loop's. The fetch and the data accesses take the translation as a
hypothesis (`IdT`): with the MMU off it is the identity (`idT_off`), with
the MMU on it comes from the kernel's tables (`PtOs/BootMmu.lean`).
-/

import Arm64.SymTrap

namespace PtOs.Boot

open Arm64

/-! ## Known register values -/

/-- The first value listed for register `n`. -/
def getR : List (Nat × BitVec 64) → Nat → Option (BitVec 64)
  | [], _ => .none
  | (k, v) :: l, n => if k == n then .some v else getR l n

/-- The list without register `n`. -/
def delR : List (Nat × BitVec 64) → Nat → List (Nat × BitVec 64)
  | [], _ => []
  | (k, v) :: l, n => if k == n then delR l n else (k, v) :: delR l n

/-- Register `d` now holds `v`. -/
def setR (l : List (Nat × BitVec 64)) (d : Nat) (v : BitVec 64) : List (Nat × BitVec 64) := (d, v) :: delR l d

theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases e : (a == b)
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true a b e) h

theorem getR_cons (k n : Nat) (v : BitVec 64) (l : List (Nat × BitVec 64)) :
    getR ((k, v) :: l) n = if (k == n) = true then .some v else getR l n := rfl

theorem delR_cons (k d : Nat) (v : BitVec 64) (l : List (Nat × BitVec 64)) :
    delR ((k, v) :: l) d = if (k == d) = true then delR l d else (k, v) :: delR l d := rfl

theorem getR_delR_ne : ∀ (l : List (Nat × BitVec 64)) (d n : Nat), d ≠ n → getR (delR l d) n = getR l n := by
  intro l
  induction l with
  | nil => intro _ _ _; rfl
  | cons a l ih =>
    intro d n hdn
    obtain ⟨k, v⟩ := a
    rw [delR_cons]
    by_cases hk : (k == d) = true
    · rw [if_pos hk, ih d n hdn, getR_cons]
      have ekd := Nat.eq_of_beq_eq_true k d hk
      have hkn : (k == n) = false := beq_false_of_ne (fun e => hdn (ekd.symm.trans e))
      rw [hkn]
      rfl
    · rw [if_neg hk, getR_cons, getR_cons, ih d n hdn]

theorem beq_self : ∀ n : Nat, (n == n) = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem getR_setR (l : List (Nat × BitVec 64)) (d n : Nat) (v : BitVec 64) :
    getR (setR l d v) n = if (d == n) = true then .some v else getR l n := by
  show (if (d == n) = true then .some v else getR (delR l d) n) = _
  by_cases h : (d == n) = true
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, getR_delR_ne l d n (fun e => h (by rw [e]; exact beq_self n))]

/-! ## System registers -/

/-- The plain system-register writes of the boot code: `MSR <reg>, Xt`
stores `Xt` (the timer controls keep bits 1:0). -/
def sysUpd (k : Nat) (v : BitVec 64) (r : SysRegs) : SysRegs :=
  if k == sreg 3 0 1 0 0 then { r with SCTLR_EL1 := v }
  else if k == sreg 3 0 1 0 2 then { r with CPACR_EL1 := v }
  else if k == sreg 3 0 2 0 0 then { r with TTBR0_EL1 := v }
  else if k == sreg 3 0 2 0 2 then { r with TCR_EL1 := v }
  else if k == sreg 3 0 10 2 0 then { r with MAIR_EL1 := v }
  else if k == sreg 3 0 12 0 0 then { r with VBAR_EL1 := v }
  else if k == sreg 3 3 13 0 3 then { r with TPIDRRO_EL0 := v }
  else if k == sreg 3 0 13 0 4 then { r with TPIDR_EL1 := v }
  else if k == sreg 2 0 0 2 2 then { r with MDSCR_EL1 := v }
  else if k == sreg 3 0 14 1 0 then { r with CNTKCTL_EL1 := v }
  else if k == sreg 3 3 14 2 1 then { r with CNTP_CTL_EL0 := BitVec.ofNat 64 (fld v 0 2) }
  else if k == sreg 3 3 14 3 1 then { r with CNTV_CTL_EL0 := BitVec.ofNat 64 (fld v 0 2) }
  else if k == sreg 3 3 9 14 0 then { r with PMUSERENR_EL0 := v }
  else r

/-- `MSR` to `k` is `sysUpd` (checked per key by `rfl`). -/
def SysPlain (k : Nat) : Prop := ∀ (s : State) (v : BitVec 64), sysWrite s k v = .some { s with sys := sysUpd k v s.sys }

/-- The writes `l` (newest first) applied to `r`. -/
def applySys : List (Nat × BitVec 64) → SysRegs → SysRegs
  | [], r => r
  | (k, v) :: l, r => sysUpd k v (applySys l r)

/-! ## What is known of a state -/

structure Pt where
  pc : Nat
  regs : List (Nat × BitVec 64)
  sp : Option (BitVec 64)
  flags : Option BitVec.Nzcv
  sysw : List (Nat × BitVec 64)
  tlb0 : Bool

/-- `s` (reached from `s0`) has the PC, the listed registers, `SP_EL1`,
flags, system registers and TLB `p` says, and memory `m`. -/
structure At (s0 : State) (p : Pt) (m : BitVec 64 → BitVec 8) (s : State) : Prop where
  pc : s.PC = BitVec.ofNat 64 p.pc
  regs : ∀ n v, getR p.regs n = .some v → s.rX n = v
  sp : ∀ v, p.sp = .some v → s.SP_EL1 = v
  flags : ∀ f, p.flags = .some f → s.PSTATE.N = f.n ∧ s.PSTATE.Z = f.z ∧ s.PSTATE.C = f.c ∧ s.PSTATE.V = f.v
  el : s.PSTATE.EL = .EL1
  spsel : s.PSTATE.SPSel = true
  il : s.PSTATE.IL = false
  daif : s.PSTATE.D = s0.PSTATE.D ∧ s.PSTATE.A = s0.PSTATE.A ∧ s.PSTATE.I = s0.PSTATE.I ∧ s.PSTATE.F = s0.PSTATE.F
  sys : s.sys = applySys p.sysw s0.sys
  tlb : s.tlb = (if p.tlb0 then [] else s0.tlb)
  mem : s.mem = m
  sp0 : s.SP_EL0 = s0.SP_EL0
  excl : s.excl = s0.excl

/-- Every state `p` describes translates `acc` at `va` to itself. -/
def IdT (s0 : State) (p : Pt) (m : BitVec 64 → BitVec 8) (acc : AccType) (va : Nat) : Prop :=
  ∀ s, At s0 p m s → ∃ d, translate s acc (BitVec.ofNat 64 va) = .ok (BitVec.ofNat 64 va) d

/-- With the MMU off (`SCTLR_EL1.M = 0`) every address below `2 ^ 48` is
the identity. -/
theorem idT_off {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} (acc : AccType) {va : Nat}
    (hM : bit (applySys p.sysw s0.sys).SCTLR_EL1 0 = false) (hva : va < 2 ^ 48) : IdT s0 p m acc va := by
  intro s hs
  have h64 : va < 2 ^ 64 := Nat.lt_of_lt_of_le hva (Nat.pow_le_pow_right (by decide : 48 ≤ 64))
  have hs48 : (BitVec.ofNat 64 va).toNat >>> 48 = 0 := by
    rw [toNat_ofNat_lt h64, Nat.shiftRight_eq]
    exact Nat.div_eq_of_lt hva
  refine ⟨acc != .FETCH, ?_⟩
  have hb : bit s.sys.SCTLR_EL1 0 = false := by rw [hs.sys]; exact hM
  unfold translate translateUsing
  rw [hb, hs48]
  rfl

/-- The word at the PC, fetched. -/
structure Fetch (s0 : State) (p : Pt) (m : BitVec 64 → BitVec 8) (w : BitVec 32) : Prop where
  word : readLE m (BitVec.ofNat 64 p.pc) 4 = w.toNat
  al : p.pc % 4 = 0
  lt : p.pc < 2 ^ 64
  tr : IdT s0 p m .FETCH p.pc

theorem at_fetch {s0 s : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} (hs : At s0 p m s)
    (hf : Fetch s0 p m w) : fetch (translate s) s = .ok w := by
  have ht := toNat_ofNat_lt hf.lt
  apply fetch_id
  · rw [hs.pc, ht]; exact hf.al
  · rw [hs.pc]; exact hf.tr s hs
  · rw [hs.pc, hs.mem]; exact hf.word

/-- One instruction: the fetched word decodes to `i`, whose execution from
every state `p` describes is one `p'` describes. -/
theorem at_step {s0 : State} {p p' : Pt} {m m' : BitVec 64 → BitVec 8} {w : BitVec 32} {i : Instr}
    (hf : Fetch s0 p m w) (hd : decode w = i)
    (hx : ∀ s, At s0 p m s → ∃ s', exec false (translate s) i s = .ok s' ∧ At s0 p' m' s') :
    Triple (At s0 p m) 1 (At s0 p' m') := by
  apply Triple.step
  intro s hs
  obtain ⟨s', he, hs'⟩ := hx s hs
  refine ⟨s', ?_, hs'⟩
  unfold step stepWith
  rw [at_fetch hs hf]
  unfold execWord
  rw [hs.il]
  show (match exec false (translate s) (decode w) s with
    | .ok s' => StepResult.normal s'
    | .exc e => .exception e (takeException s e)) = _
  rw [hd, he]

/-! ## The state after one instruction -/

def Pt.adv (p : Pt) : Pt := { p with pc := p.pc + 4 }

def Pt.wr (p : Pt) (d : Nat) (v : BitVec 64) : Pt := { p with pc := p.pc + 4, regs := setR p.regs d v }

theorem wX_eq (s : State) (d : Nat) (v : BitVec 64) (hd : d < 31) :
    s.wX d v = { s with R := fun j => if j = ⟨d, hd⟩ then v else s.R j } := dif_pos hd

theorem pc_next {s : State} {pc : Nat} (h : s.PC = BitVec.ofNat 64 pc) : s.PC + 4 = BitVec.ofNat 64 (pc + 4) := by
  rw [h, ofNat_add_four]

/-- A sequential instruction that changes nothing `At` tracks. -/
theorem at_next {s0 s : State} {p : Pt} {m : BitVec 64 → BitVec 8} (hs : At s0 p m s) : At s0 p.adv m s.next :=
  ⟨pc_next hs.pc, hs.regs, hs.sp, hs.flags, hs.el, hs.spsel, hs.il, hs.daif, hs.sys, hs.tlb, hs.mem, hs.sp0, hs.excl⟩

/-- A sequential instruction writing `Xd`. -/
theorem at_wX {s0 s : State} {p : Pt} {m : BitVec 64 → BitVec 8} (hs : At s0 p m s) (d : Nat) (v : BitVec 64)
    (hd : d < 31) : At s0 (p.wr d v) m (s.wX d v).next := by
  rw [wX_eq s d v hd]
  refine ⟨pc_next hs.pc, ?_, hs.sp, hs.flags, hs.el, hs.spsel, hs.il, hs.daif, hs.sys, hs.tlb, hs.mem, hs.sp0, hs.excl⟩
  intro n x hx
  have hx' : getR (setR p.regs d v) n = .some x := hx
  rw [getR_setR] at hx'
  rw [← wX_eq s d v hd]
  show (s.wX d v).rX n = x
  by_cases e : (d == n) = true
  · rw [if_pos e] at hx'
    have edn := Nat.eq_of_beq_eq_true d n e
    rw [← edn, rX_wX_same s d v hd]
    cases hx'
    rfl
  · rw [if_neg e] at hx'
    rw [rX_wX_ne s d n v (fun h => e (by rw [h]; exact beq_self d))]
    exact hs.regs n x hx'

/-- Register `n` (`XZR` for 31) has the value `v`. -/
def RegIs (p : Pt) (n : Nat) (v : BitVec 64) : Prop := (n = 31 ∧ v = 0) ∨ getR p.regs n = .some v

theorem at_rX {s0 s : State} {p : Pt} {m : BitVec 64 → BitVec 8} (hs : At s0 p m s) {n : Nat} {v : BitVec 64}
    (h : RegIs p n v) : s.rX n = v := by
  rcases h with ⟨e, ev⟩ | h
  · rw [e, ev]; rfl
  · exact hs.regs n v h

/-! ## Instruction forms -/

theorem at_nop {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} (hf : Fetch s0 p m w)
    (hd : decode w = .NOP) : Triple (At s0 p m) 1 (At s0 p.adv m) :=
  at_step hf hd (fun s hs => ⟨s.next, rfl, at_next hs⟩)

/-- `ADR`/`ADRP`. -/
theorem at_adr {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {page : Bool} {d : Nat}
    {imm v : BitVec 64} (hf : Fetch s0 p m w) {N : Nat} (hN : p.pc = N) (hdec : decode w = .ADR page d imm) (hd : d < 31)
    (hv : (if page then BitVec.ofNat 64 (fld (BitVec.ofNat 64 N) 12 52 * 4096) else BitVec.ofNat 64 N) + imm = v) :
    Triple (At s0 p m) 1 (At s0 (p.wr d v) m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨(s.wX d v).next, ?_, at_wX hs d v hd⟩
  show Res.ok (State.next (s.wX d ((if page then BitVec.ofNat 64 (fld s.PC 12 52 * 4096) else s.PC) + imm))) = _
  rw [hs.pc, hN, hv]

/-- `MOVZ`. -/
theorem at_movz {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {sf : Bool} {d pos : Nat}
    {imm : BitVec 16} {v : BitVec 64} (hf : Fetch s0 p m w) (hdec : decode w = .MOVE_WIDE sf .Z d imm pos)
    (hd : d < 31) (hv : BitVec.ofNat 64 (imm.toNat * 2 ^ pos) = v) : Triple (At s0 p m) 1 (At s0 (p.wr d v) m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨(s.wX d v).next, ?_, at_wX hs d v hd⟩
  show Res.ok (State.next (s.wX d (BitVec.ofNat 64 (imm.toNat * 2 ^ pos)))) = _
  rw [hv]

/-- `MRS Xt, <reg>` at EL1, reading `v`. -/
theorem at_mrs {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {t key : Nat} {v : BitVec 64}
    (hf : Fetch s0 p m w) (hdec : decode w = .MRS t key) (ht : t < 31)
    (hv : ∀ s, At s0 p m s → sysRead s key = .some v) : Triple (At s0 p m) 1 (At s0 (p.wr t v) m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨(s.wX t v).next, ?_, at_wX hs t v ht⟩
  show sysGate s key t false (fun _ => match sysRead s key with
      | .some v => Res.ok (s.wX t v).next
      | .none => Res.exc .UNDEFINED) = _
  unfold sysGate
  rw [hs.el]
  show (match sysRead s key with
      | .some v => Res.ok (s.wX t v).next
      | .none => Res.exc .UNDEFINED) = _
  rw [hv s hs]

/-- `CurrentEL` reads EL1. -/
theorem read_currentEL {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} :
    ∀ s, At s0 p m s → sysRead s (sreg 3 0 4 2 2) = .some (BitVec.ofNat 64 4) := by
  intro s hs
  show Option.some (BitVec.ofNat 64 (s.elNat * 4)) = _
  unfold State.elNat
  rw [hs.el]

/-- `MPIDR_EL1` reads as at entry. -/
theorem read_mpidr {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} :
    ∀ s, At s0 p m s → sysRead s (sreg 3 0 0 0 5) = .some (applySys p.sysw s0.sys).MPIDR_EL1 := by
  intro s hs
  show Option.some s.sys.MPIDR_EL1 = _
  rw [hs.sys]

def logOp (op : LogicalOp) (x y : BitVec 64) : BitVec 64 :=
  match op with
  | .AND => x &&& y
  | .ORR => x ||| y
  | .EOR => x ^^^ y

/-- `AND`/`ORR`/`EOR` (immediate), without flags. -/
theorem at_logImm {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {sf : Bool} {op : LogicalOp}
    {d n : Nat} {imm x v : BitVec 64} (hf : Fetch s0 p m w) (hdec : decode w = .LOGICAL_IMM sf op false d n imm)
    (hd : d < 31) (hx : RegIs p n x) (hv : trunc sf (logOp op x imm) = v) :
    Triple (At s0 p m) 1 (At s0 (p.wr d v) m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨(s.wX d v).next, ?_, at_wX hs d v hd⟩
  show Res.ok (State.next (s.wXSP d (trunc sf (logOp op (s.rX n) imm)))) = _
  rw [at_rX hs hx, hv, wXSP_lt s d v hd]

/-- `AND`/`ORR`/`EOR` (shifted register), without flags (`MOV` is `ORR`
with `XZR`). -/
theorem at_logShift {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {sf inv : Bool}
    {op : LogicalOp} {d n k : Nat} {sh : ShiftType} {amt : Nat} {x y v : BitVec 64} (hf : Fetch s0 p m w)
    (hdec : decode w = .LOGICAL_SHIFT sf op false inv d n k sh amt) (hd : d < 31) (hx : RegIs p n x) (hy : RegIs p k y)
    (hv : trunc sf (logOp op x (if inv then ~~~(BitVec.ofNat 64 (shiftW (dsz sf) (trunc sf y).toNat sh amt))
      else BitVec.ofNat 64 (shiftW (dsz sf) (trunc sf y).toNat sh amt))) = v) :
    Triple (At s0 p m) 1 (At s0 (p.wr d v) m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨(s.wX d v).next, ?_, at_wX hs d v hd⟩
  show Res.ok (State.next (s.wX d (trunc sf (logOp op (s.rX n) (if inv then
    ~~~(BitVec.ofNat 64 (shiftW (dsz sf) (trunc sf (s.rX k)).toNat sh amt))
    else BitVec.ofNat 64 (shiftW (dsz sf) (trunc sf (s.rX k)).toNat sh amt)))))) = _
  rw [at_rX hs hx, at_rX hs hy, hv]

/-- `UBFM` (`LSR`, `UBFX`, …): the bitfield move of `x`. -/
def ubfm (sf extend : Bool) (R S wmask tmask : Nat) (x : BitVec 64) : BitVec 64 :=
  let w := dsz sf
  let src := (trunc sf x).toNat
  let bot := (0 &&& (ones w - wmask)) ||| (rorN w src R &&& wmask)
  let top := if extend then (if nbit src S then ones w else 0) else 0
  BitVec.ofNat 64 ((top &&& (ones w - tmask)) ||| (bot &&& tmask))

theorem at_ubfm {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {sf extend : Bool}
    {d n R S wmask tmask : Nat} {x v : BitVec 64} (hf : Fetch s0 p m w)
    (hdec : decode w = .BITFIELD sf true extend d n R S wmask tmask) (hd : d < 31) (hx : RegIs p n x)
    (hv : ubfm sf extend R S wmask tmask x = v) : Triple (At s0 p m) 1 (At s0 (p.wr d v) m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨(s.wX d v).next, ?_, at_wX hs d v hd⟩
  show Res.ok (State.next (s.wX d (ubfm sf extend R S wmask tmask (s.rX n)))) = _
  rw [at_rX hs hx, hv]

/-- `ADD Xd, Xn, #imm` (no flags, `d`, `n` not SP). -/
theorem at_addImm {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {sf : Bool} {d n : Nat}
    {imm x v : BitVec 64} (hf : Fetch s0 p m w) (hdec : decode w = .ADD_SUB_IMM sf false false d n imm) (hd : d < 31)
    (hn : n < 31) (hx : RegIs p n x) (hv : (addWithCarry sf (trunc sf x) imm false).1 = v) :
    Triple (At s0 p m) 1 (At s0 (p.wr d v) m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨(s.wX d v).next, ?_, at_wX hs d v hd⟩
  show Res.ok (State.next (s.wXSP d (addWithCarry sf (trunc sf (s.rXSP n)) imm false).1)) = _
  rw [rXSP_lt s n hn, at_rX hs hx, hv, wXSP_lt s d v hd]

/-- `MOV SP, Xn` (`ADD SP, Xn, #0`) at EL1h. -/
theorem at_movToSP {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {n : Nat} {x : BitVec 64}
    (hf : Fetch s0 p m w) (hdec : decode w = .ADD_SUB_IMM true false false 31 n 0) (hn : n < 31) (hx : RegIs p n x) :
    Triple (At s0 p m) 1 (At s0 { p with pc := p.pc + 4, sp := .some x } m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨{ s with SP_EL1 := x, PC := s.PC + 4 }, ?_, ?_⟩
  · show Res.ok (State.next (s.wXSP 31 (addWithCarry true (trunc true (s.rXSP n)) 0 false).1)) = _
    rw [rXSP_lt s n hn, at_rX hs hx, wXSP_31 s _ hs.el hs.spsel]
    show Res.ok { s with SP_EL1 := (BitVec.adc x 0 false).1, PC := s.PC + 4 } = _
    rw [BitVec.adc_false_fst, BitVec.add_zero]
  · refine ⟨pc_next hs.pc, hs.regs, fun v hv => ?_, hs.flags, hs.el, hs.spsel, hs.il, hs.daif, hs.sys, hs.tlb, hs.mem,
      hs.sp0, hs.excl⟩
    cases hv
    rfl

theorem wX_31 (s : State) (v : BitVec 64) : s.wX 31 v = s := dif_neg (Nat.lt_irrefl 31)

def Pt.fl (p : Pt) (f : BitVec.Nzcv) : Pt := { p with pc := p.pc + 4, flags := .some f }

theorem at_setNZCV {s0 s : State} {p : Pt} {m : BitVec 64 → BitVec 8} (hs : At s0 p m s) (f : BitVec.Nzcv) :
    At s0 (p.fl f) m (s.setNZCV f).next :=
  ⟨pc_next hs.pc, hs.regs, hs.sp, fun g hg => by cases hg; exact ⟨rfl, rfl, rfl, rfl⟩, hs.el, hs.spsel, hs.il,
    hs.daif, hs.sys, hs.tlb, hs.mem, hs.sp0, hs.excl⟩

/-- `CMP Xn, #imm` (`SUBS XZR, Xn, #imm`). -/
theorem at_cmpImm {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {sf : Bool} {n : Nat}
    {imm x : BitVec 64} {f : BitVec.Nzcv} (hf : Fetch s0 p m w) (hdec : decode w = .ADD_SUB_IMM sf true true 31 n imm)
    (hn : n < 31) (hx : RegIs p n x) (hv : (addWithCarry sf (trunc sf x) (~~~imm) true).2 = f) :
    Triple (At s0 p m) 1 (At s0 (p.fl f) m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨(s.setNZCV f).next, ?_, at_setNZCV hs f⟩
  show Res.ok (State.next ((s.setNZCV (addWithCarry sf (trunc sf (s.rXSP n)) (~~~imm) true).2).wX 31
    (addWithCarry sf (trunc sf (s.rXSP n)) (~~~imm) true).1)) = _
  rw [wX_31, rXSP_lt s n hn, at_rX hs hx, hv]

/-- `ADD Xd, Xn, Xm, <shift> #amt` (no flags). -/
theorem at_addShift {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {sf : Bool} {d n k : Nat}
    {sh : ShiftType} {amt : Nat} {x y v : BitVec 64} (hf : Fetch s0 p m w)
    (hdec : decode w = .ADD_SUB_SHIFT sf false false d n k sh amt) (hd : d < 31) (hx : RegIs p n x) (hy : RegIs p k y)
    (hv : (addWithCarry sf (trunc sf x) (BitVec.ofNat 64 (shiftW (dsz sf) (trunc sf y).toNat sh amt)) false).1 = v) :
    Triple (At s0 p m) 1 (At s0 (p.wr d v) m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨(s.wX d v).next, ?_, at_wX hs d v hd⟩
  show Res.ok (State.next (s.wX d (addWithCarry sf (trunc sf (s.rX n))
    (BitVec.ofNat 64 (shiftW (dsz sf) (trunc sf (s.rX k)).toNat sh amt)) false).1)) = _
  rw [at_rX hs hx, at_rX hs hy, hv]

/-- `CMP Xn, Xm, <shift> #amt` (`SUBS XZR, …`). -/
theorem at_cmpShift {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {sf : Bool} {n k : Nat}
    {sh : ShiftType} {amt : Nat} {x y : BitVec 64} {f : BitVec.Nzcv} (hf : Fetch s0 p m w)
    (hdec : decode w = .ADD_SUB_SHIFT sf true true 31 n k sh amt) (hx : RegIs p n x) (hy : RegIs p k y)
    (hv : (addWithCarry sf (trunc sf x) (~~~(BitVec.ofNat 64 (shiftW (dsz sf) (trunc sf y).toNat sh amt))) true).2 = f) :
    Triple (At s0 p m) 1 (At s0 (p.fl f) m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨(s.setNZCV f).next, ?_, at_setNZCV hs f⟩
  show Res.ok (State.next ((s.setNZCV (addWithCarry sf (trunc sf (s.rX n))
    (~~~(BitVec.ofNat 64 (shiftW (dsz sf) (trunc sf (s.rX k)).toNat sh amt))) true).2).wX 31
    (addWithCarry sf (trunc sf (s.rX n)) (~~~(BitVec.ofNat 64 (shiftW (dsz sf) (trunc sf (s.rX k)).toNat sh amt))) true).1)) = _
  rw [wX_31, at_rX hs hx, at_rX hs hy, hv]

/-- `ConditionHolds` on known flags. -/
def condOf (c : Nat) (f : BitVec.Nzcv) : Bool :=
  let r := match c / 2 with
    | 0 => f.z
    | 1 => f.c
    | 2 => f.n
    | 3 => f.v
    | 4 => f.c && !f.z
    | 5 => f.n == f.v
    | 6 => f.n == f.v && !f.z
    | _ => true
  if c % 2 == 1 && c != 15 then !r else r

theorem condHolds_of {s0 s : State} {p : Pt} {m : BitVec 64 → BitVec 8} (hs : At s0 p m s) {f : BitVec.Nzcv}
    (hfl : p.flags = .some f) (c : Nat) : condHolds c s = condOf c f := by
  obtain ⟨hn, hz, hc, hv⟩ := hs.flags f hfl
  unfold condHolds condOf
  rw [hn, hz, hc, hv]

def Pt.go (p : Pt) (pc : Nat) : Pt := { p with pc := pc }

theorem at_go {s0 s : State} {p : Pt} {m : BitVec 64 → BitVec 8} (hs : At s0 p m s) (pc : Nat) {v : BitVec 64}
    (h : v = BitVec.ofNat 64 pc) : At s0 (p.go pc) m { s with PC := v } :=
  ⟨h, hs.regs, hs.sp, hs.flags, hs.el, hs.spsel, hs.il, hs.daif, hs.sys, hs.tlb, hs.mem, hs.sp0, hs.excl⟩

/-- `B.cond`, taken. -/
theorem at_bcondT {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {c pc : Nat} {off : BitVec 64}
    {f : BitVec.Nzcv} (hf : Fetch s0 p m w) {N : Nat} (hN : p.pc = N) (hdec : decode w = .B_COND c off) (hfl : p.flags = .some f)
    (hc : condOf c f = true) (hpc : BitVec.ofNat 64 N + off = BitVec.ofNat 64 pc) :
    Triple (At s0 p m) 1 (At s0 (p.go pc) m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨{ s with PC := s.PC + off }, ?_, at_go hs pc (by rw [hs.pc, hN, hpc])⟩
  show Res.ok (if condHolds c s then { s with PC := s.PC + off } else s.next) = _
  rw [condHolds_of hs hfl, hc]
  rfl

/-- `B.cond`, not taken. -/
theorem at_bcondF {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {c : Nat} {off : BitVec 64}
    {f : BitVec.Nzcv} (hf : Fetch s0 p m w) (hdec : decode w = .B_COND c off) (hfl : p.flags = .some f)
    (hc : condOf c f = false) : Triple (At s0 p m) 1 (At s0 p.adv m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨s.next, ?_, at_next hs⟩
  show Res.ok (if condHolds c s then { s with PC := s.PC + off } else s.next) = _
  rw [condHolds_of hs hfl, hc]
  rfl

/-- `B`. -/
theorem at_b {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {pc : Nat} {off : BitVec 64}
    (hf : Fetch s0 p m w) {N : Nat} (hN : p.pc = N) (hdec : decode w = .B false off) (hpc : BitVec.ofNat 64 N + off = BitVec.ofNat 64 pc) :
    Triple (At s0 p m) 1 (At s0 (p.go pc) m) :=
  at_step hf hdec (fun s hs => ⟨{ s with PC := s.PC + off }, rfl, at_go hs pc (by rw [hs.pc, hN, hpc])⟩)

/-- `BL`. -/
theorem at_bl {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {pc : Nat} {off : BitVec 64}
    (hf : Fetch s0 p m w) {N : Nat} (hN : p.pc = N) (hdec : decode w = .B true off) (hpc : BitVec.ofNat 64 N + off = BitVec.ofNat 64 pc) :
    Triple (At s0 p m) 1 (At s0 { p with pc := pc, regs := setR p.regs 30 (BitVec.ofNat 64 (N + 4)) } m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨{ s.wX 30 (BitVec.ofNat 64 (N + 4)) with PC := s.PC + off }, ?_, ?_⟩
  · show Res.ok { s.wX 30 (s.PC + 4) with PC := s.PC + off } = _
    rw [pc_next hs.pc, hN]
  have h1 := at_wX hs 30 (BitVec.ofNat 64 (N + 4)) (by decide)
  refine ⟨?_, h1.regs, h1.sp, h1.flags, h1.el, h1.spsel, h1.il, h1.daif, h1.sys, h1.tlb, h1.mem, h1.sp0, h1.excl⟩
  show s.PC + off = _
  rw [hs.pc, hN, hpc]

/-- `RET`. -/
theorem at_ret {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {pc : Nat} (hf : Fetch s0 p m w)
    (hdec : decode w = .BRANCH_REG .RET 30) (hx : RegIs p 30 (BitVec.ofNat 64 pc)) :
    Triple (At s0 p m) 1 (At s0 (p.go pc) m) :=
  at_step hf hdec (fun s hs => ⟨{ s with PC := s.rX 30 }, rfl, at_go hs pc (at_rX hs hx)⟩)

/-- `CBZ`, taken. -/
theorem at_cbzT {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {sf : Bool} {t pc : Nat}
    {off x : BitVec 64} (hf : Fetch s0 p m w) {N : Nat} (hN : p.pc = N) (hdec : decode w = .CBZ sf false t off) (hx : RegIs p t x)
    (hz : (trunc sf x).toNat = 0) (hpc : BitVec.ofNat 64 N + off = BitVec.ofNat 64 pc) :
    Triple (At s0 p m) 1 (At s0 (p.go pc) m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨{ s with PC := s.PC + off }, ?_, at_go hs pc (by rw [hs.pc, hN, hpc])⟩
  show Res.ok (if ((trunc sf (s.rX t)).toNat == 0) != false then { s with PC := s.PC + off } else s.next) = _
  rw [at_rX hs hx, hz]
  rfl

/-- `MSR <reg>, Xt` for a plain register. -/
theorem at_msr {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {key t : Nat} {v : BitVec 64}
    (hf : Fetch s0 p m w) (hdec : decode w = .MSR_REG key t) (hk : SysPlain key) (hx : RegIs p t v) :
    Triple (At s0 p m) 1 (At s0 { p with pc := p.pc + 4, sysw := (key, v) :: p.sysw } m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨({ s with sys := sysUpd key v s.sys } : State).next, ?_, ?_⟩
  · show sysGate s key t true (fun _ => match sysWrite s key (s.rX t) with
      | .some s' => Res.ok s'.next
      | .none => Res.exc .UNDEFINED) = _
    unfold sysGate
    rw [hs.el]
    show (match sysWrite s key (s.rX t) with
      | .some s' => Res.ok s'.next
      | .none => Res.exc .UNDEFINED) = _
    rw [at_rX hs hx, hk s v]
  · refine ⟨pc_next hs.pc, hs.regs, hs.sp, hs.flags, hs.el, hs.spsel, hs.il, hs.daif, ?_, hs.tlb, hs.mem, hs.sp0,
      hs.excl⟩
    show sysUpd key v s.sys = sysUpd key v (applySys p.sysw s0.sys)
    rw [hs.sys]

theorem filterL_false {α : Type} : ∀ l : List α, filterL (fun _ => false) l = [] := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

/-- `TLBI VMALLE1`: the TLB is empty. -/
theorem at_tlbiAll {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {t : Nat} (hf : Fetch s0 p m w)
    (hdec : decode w = .TLBI .VMALLE1 t) :
    Triple (At s0 p m) 1 (At s0 { p with pc := p.pc + 4, tlb0 := true } m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨({ s with tlb := [] } : State).next, ?_, ⟨pc_next hs.pc, hs.regs, hs.sp, hs.flags, hs.el, hs.spsel, hs.il,
    hs.daif, hs.sys, rfl, hs.mem, hs.sp0, hs.excl⟩⟩
  show (match s.PSTATE.EL with
    | .EL0 => Res.exc .UNDEFINED
    | .EL1 => Res.ok (tlbi .VMALLE1 (s.rX t) s).next) = _
  rw [hs.el]
  show Res.ok ({ s with tlb := filterL (fun _ => false) s.tlb } : State).next = _
  rw [filterL_false]

theorem at_mem {s0 s : State} {p : Pt} {m : BitVec 64 → BitVec 8} (hs : At s0 p m s) (m' : BitVec 64 → BitVec 8) :
    At s0 p.adv m' ({ s with mem := m' } : State).next :=
  ⟨pc_next hs.pc, hs.regs, hs.sp, hs.flags, hs.el, hs.spsel, hs.il, hs.daif, hs.sys, hs.tlb, rfl, hs.sp0, hs.excl⟩

theorem ofNat_al {A : Nat} (hA : A < 2 ^ 64) (hal : A % 8 = 0) : (BitVec.ofNat 64 A).toNat % 8 = 0 := by
  rw [toNat_ofNat_lt hA]; exact hal

/-- `STR Xt, [Xn, #off]`. -/
theorem at_strImm {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {t n A : Nat}
    {off b v : BitVec 64} (hf : Fetch s0 p m w) (hdec : decode w = .LDST .STORE 3 false 64 t n (.imm off false false) false)
    (hn : n < 31) (hb : RegIs p n b) (hv : RegIs p t v) (ha : b + off = BitVec.ofNat 64 A) (hA : A < 2 ^ 64)
    (hal : A % 8 = 0) (hT : IdT s0 p m .WRITE A) :
    Triple (At s0 p m) 1 (At s0 p.adv (writeLE m (BitVec.ofNat 64 A) v.toNat 8)) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨({ s with mem := writeLE m (BitVec.ofNat 64 A) v.toNat 8 } : State).next, ?_, at_mem hs _⟩
  show (memWrite (translate s) s (s.rXSP n + off) 8 (storeVal s t 8) false).bind (fun s1 => Res.ok s1.next) = _
  rw [rXSP_lt s n hn, at_rX hs hb, ha, storeVal_8, at_rX hs hv,
    memWrite_id (translate s) s _ 8 v.toNat (ofNat_al hA hal) (hT s hs), hs.mem]
  rfl

/-- `STR Xt, [Xn, Xm, <extend> #sh]`. -/
theorem at_strReg {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {t n k sh A : Nat}
    {ext : ExtendType} {b y v : BitVec 64} (hf : Fetch s0 p m w)
    (hdec : decode w = .LDST .STORE 3 false 64 t n (.reg k ext sh) false) (hn : n < 31) (hb : RegIs p n b)
    (hy : RegIs p k y) (hv : RegIs p t v) (ha : b + extendReg true y ext sh = BitVec.ofNat 64 A) (hA : A < 2 ^ 64)
    (hal : A % 8 = 0) (hT : IdT s0 p m .WRITE A) :
    Triple (At s0 p m) 1 (At s0 p.adv (writeLE m (BitVec.ofNat 64 A) v.toNat 8)) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨({ s with mem := writeLE m (BitVec.ofNat 64 A) v.toNat 8 } : State).next, ?_, at_mem hs _⟩
  show (memWrite (translate s) s (s.rXSP n + extendReg true (s.rX k) ext sh) 8 (storeVal s t 8) false).bind
    (fun s1 => Res.ok s1.next) = _
  rw [rXSP_lt s n hn, at_rX hs hb, at_rX hs hy, ha, storeVal_8, at_rX hs hv,
    memWrite_id (translate s) s _ 8 v.toNat (ofNat_al hA hal) (hT s hs), hs.mem]
  rfl

/-- `LDR Xt, <literal>`, reading `r`. -/
theorem at_ldrLit {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {t A r : Nat} {off : BitVec 64}
    (hf : Fetch s0 p m w) {N : Nat} (hN : p.pc = N) (hdec : decode w = .LDR_LIT 3 false t off) (ht : t < 31)
    (ha : BitVec.ofNat 64 N + off = BitVec.ofNat 64 A) (hA : A < 2 ^ 64) (hal : A % 8 = 0)
    (hT : IdT s0 p m .READ A) (hr : readLE m (BitVec.ofNat 64 A) 8 = r) :
    Triple (At s0 p m) 1 (At s0 (p.wr t (BitVec.ofNat 64 r)) m) := by
  apply at_step hf hdec
  intro s hs
  refine ⟨(s.wX t (BitVec.ofNat 64 r)).next, ?_, at_wX hs t _ ht⟩
  show (memRead (translate s) s (s.PC + off) 8 false).bind (fun v => Res.ok (s.wX t (loadExt 8 false 64 v)).next) = _
  rw [hs.pc, hN, ha, memRead_id (translate s) s _ 8 (ofNat_al hA hal) (hT s hs), hs.mem, hr]
  show Res.ok (State.next (s.wX t (loadExt 8 false 64 r))) = _
  rw [loadExt_8']

/-- `STP XZR, XZR, [Xn], #off` (post-index): 16 zero bytes. -/
theorem at_stpZeroPost {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {w : BitVec 32} {n A : Nat}
    {off : BitVec 64} (hf : Fetch s0 p m w) (hdec : decode w = .LDST_PAIR .STORE 3 false 31 31 n off true true)
    (hn : n < 31) (hb : RegIs p n (BitVec.ofNat 64 A)) (hA : A + 8 < 2 ^ 64) (hal : A % 8 = 0)
    (hT : IdT s0 p m .WRITE A) (hT8 : IdT s0 p m .WRITE (A + 8)) :
    Triple (At s0 p m) 1 (At s0 (p.wr n (BitVec.ofNat 64 A + off))
      (writeLE (writeLE m (BitVec.ofNat 64 A) 0 8) (BitVec.ofNat 64 (A + 8)) 0 8)) := by
  apply at_step hf hdec
  intro s hs
  have hs2 : At s0 p (writeLE (writeLE m (BitVec.ofNat 64 A) 0 8) (BitVec.ofNat 64 (A + 8)) 0 8)
      { s with mem := writeLE (writeLE m (BitVec.ofNat 64 A) 0 8) (BitVec.ofNat 64 (A + 8)) 0 8 } :=
    ⟨hs.pc, hs.regs, hs.sp, hs.flags, hs.el, hs.spsel, hs.il, hs.daif, hs.sys, hs.tlb, rfl, hs.sp0, hs.excl⟩
  have h2 := at_wX hs2 n (BitVec.ofNat 64 A + off) hn
  refine ⟨_, ?_, h2⟩
  have hA8 : A + 8 < 2 ^ 64 := hA
  show (memWrite (translate s) s (s.rXSP n) 8 (storeVal s 31 8) false).bind (fun s1 =>
    (memWrite (translate s) s1 (s.rXSP n + BitVec.ofNat 64 8) 8 (storeVal s 31 8) false).bind (fun s2 =>
      Res.ok (s2.wXSP n (s.rXSP n + off)).next)) = _
  have z : storeVal s 31 8 = 0 := rfl
  rw [rXSP_lt s n hn, at_rX hs hb, z, memWrite_id (translate s) s _ 8 0 (ofNat_al (by omega) hal) (hT s hs), hs.mem]
  show (memWrite (translate s) { s with mem := writeLE m (BitVec.ofNat 64 A) 0 8 }
      (BitVec.ofNat 64 A + BitVec.ofNat 64 8) 8 0 false).bind (fun s2 => Res.ok (s2.wXSP n (BitVec.ofNat 64 A + off)).next) = _
  rw [ofNat_add_ofNat, memWrite_id _ _ _ 8 0 (ofNat_al hA8 (by omega)) (hT8 s hs)]
  exact congrArg (fun x => Res.ok (State.next x)) (wXSP_lt _ n _ hn)

/-! ## The system registers the boot code writes -/

theorem plain_sctlr : SysPlain (sreg 3 0 1 0 0) := fun _ _ => rfl
theorem plain_cpacr : SysPlain (sreg 3 0 1 0 2) := fun _ _ => rfl
theorem plain_ttbr0 : SysPlain (sreg 3 0 2 0 0) := fun _ _ => rfl
theorem plain_tcr : SysPlain (sreg 3 0 2 0 2) := fun _ _ => rfl
theorem plain_mair : SysPlain (sreg 3 0 10 2 0) := fun _ _ => rfl
theorem plain_vbar : SysPlain (sreg 3 0 12 0 0) := fun _ _ => rfl
theorem plain_tpidrro : SysPlain (sreg 3 3 13 0 3) := fun _ _ => rfl
theorem plain_tpidr1 : SysPlain (sreg 3 0 13 0 4) := fun _ _ => rfl
theorem plain_mdscr : SysPlain (sreg 2 0 0 2 2) := fun _ _ => rfl
theorem plain_cntkctl : SysPlain (sreg 3 0 14 1 0) := fun _ _ => rfl
theorem plain_cntp : SysPlain (sreg 3 3 14 2 1) := fun _ _ => rfl
theorem plain_cntv : SysPlain (sreg 3 3 14 3 1) := fun _ _ => rfl
theorem plain_pmuserenr : SysPlain (sreg 3 3 9 14 0) := fun _ _ => rfl

/-! ## Forgetting -/

/-- Every register `l` lists is listed in `l'` with the same value. -/
def SubR (l' : List (Nat × BitVec 64)) : List (Nat × BitVec 64) → Prop
  | [] => True
  | (d, v) :: l => getR l' d = .some v ∧ SubR l' l

theorem getR_sub {l' : List (Nat × BitVec 64)} (l : List (Nat × BitVec 64)) :
    SubR l' l → ∀ n v, getR l n = .some v → getR l' n = .some v := by
  induction l with
  | nil => intro _ n v h; cases h
  | cons a l ih =>
    intro hs n v h
    obtain ⟨d, w⟩ := a
    obtain ⟨h1, h2⟩ := hs
    rw [getR_cons] at h
    by_cases e : (d == n) = true
    · rw [if_pos e] at h
      cases h
      rw [← Nat.eq_of_beq_eq_true _ _ e]
      exact h1
    · rw [if_neg e] at h
      exact ih h2 n v h

/-- `p` says at least what `q` says (same PC, system registers, TLB). -/
structure Weaker (p q : Pt) : Prop where
  pc : q.pc = p.pc
  regs : SubR p.regs q.regs
  sp : q.sp = .none ∨ q.sp = p.sp
  flags : q.flags = .none ∨ q.flags = p.flags
  sysw : q.sysw = p.sysw
  tlb0 : q.tlb0 = p.tlb0

theorem at_weaken {s0 s : State} {p q : Pt} {m : BitVec 64 → BitVec 8} (hw : Weaker p q) (hs : At s0 p m s) :
    At s0 q m s := by
  refine ⟨by rw [hw.pc]; exact hs.pc, fun n v h => hs.regs n v (getR_sub q.regs hw.regs n v h), ?_, ?_, hs.el,
    hs.spsel, hs.il, hs.daif, by rw [hw.sysw]; exact hs.sys, by rw [hw.tlb0]; exact hs.tlb, hs.mem, hs.sp0, hs.excl⟩
  · intro v h
    rcases hw.sp with e | e
    · rw [e] at h; cases h
    · rw [e] at h; exact hs.sp v h
  · intro f h
    rcases hw.flags with e | e
    · rw [e] at h; cases h
    · rw [e] at h; exact hs.flags f h

theorem triple_weaken {P : State → Prop} {n : Nat} {s0 : State} {p q : Pt} {m : BitVec 64 → BitVec 8}
    (h : Triple P n (At s0 p m)) (hw : Weaker p q) : Triple P n (At s0 q m) :=
  Triple.conseq (fun _ x => x) (fun _ x => at_weaken hw x) h

/-- Same memory, described differently. -/
theorem triple_mem {P : State → Prop} {n : Nat} {s0 : State} {p : Pt} {m m' : BitVec 64 → BitVec 8}
    (h : Triple P n (At s0 p m)) (e : m = m') : Triple P n (At s0 p m') := by
  rw [← e]; exact h

theorem triple_zero (P : State → Prop) : Triple P 0 P := fun s h => ⟨s, rfl, h⟩

/-! ## The MMU stays off until `SCTLR_EL1` is written -/

theorem sysUpd_sctlr {k : Nat} {v : BitVec 64} {r : SysRegs} (hk : (k == sreg 3 0 1 0 0) = false) :
    (sysUpd k v r).SCTLR_EL1 = r.SCTLR_EL1 := by
  unfold sysUpd
  split
  · rename_i h
    rw [hk] at h
    cases h
  split; rfl
  split; rfl
  split; rfl
  split; rfl
  split; rfl
  split; rfl
  split; rfl
  split; rfl
  split; rfl
  split; rfl
  split; rfl
  split; rfl
  rfl

def noSctlr : List (Nat × BitVec 64) → Bool
  | [] => true
  | (k, _) :: l => !(k == sreg 3 0 1 0 0) && noSctlr l

theorem applySys_sctlr (r : SysRegs) : ∀ l : List (Nat × BitVec 64), noSctlr l = true →
    (applySys l r).SCTLR_EL1 = r.SCTLR_EL1 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    obtain ⟨k, v⟩ := a
    have h' : (!(k == sreg 3 0 1 0 0) && noSctlr l) = true := h
    cases hk : (k == sreg 3 0 1 0 0)
    · rw [hk] at h'
      show (sysUpd k v (applySys l r)).SCTLR_EL1 = _
      rw [sysUpd_sctlr hk]
      exact ih h'
    · rw [hk] at h'
      cases h'

/-! ## Reachability -/

/-- From every state satisfying `P`, a run reaches one satisfying `Q`. -/
def Reach (P Q : State → Prop) : Prop := ∃ n, Triple P n Q

theorem reach_of {P Q : State → Prop} {n : Nat} (h : Triple P n Q) : Reach P Q := ⟨n, h⟩

theorem reach_trans {P Q R : State → Prop} (h1 : Reach P Q) (h2 : Reach Q R) : Reach P R := by
  obtain ⟨m, a⟩ := h1
  obtain ⟨n, b⟩ := h2
  exact ⟨m + n, Triple.seq a b⟩

theorem reach_refl (P : State → Prop) : Reach P P := ⟨0, triple_zero P⟩

theorem reach_conseq {P Q Q' : State → Prop} (h : Reach P Q) (hq : ∀ s, Q s → Q' s) : Reach P Q' := by
  obtain ⟨n, a⟩ := h
  exact ⟨n, Triple.conseq (fun _ x => x) hq a⟩

end PtOs.Boot

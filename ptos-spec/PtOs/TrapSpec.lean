/-!
# The EL0 exception paths: frames, segments and their hypotheses

pt-os runs user code on a kernel thread (`src/arch/user.rs`,
`src/arch/vectors.rs`): `__pt_run_user(frame)` pushes a kernel context
block (`KCTX`) on the thread's stack and falls into `__pt_eret_to_user`,
which loads the user registers from the `TrapFrame` and `eret`s to EL0.
An exception from EL0 enters the vector table at `VBAR_EL1 + 0x400`
(synchronous) or `+ 0x480` (IRQ) with `SP_EL1` at the `KCTX` block:

* synchronous: `stp x0, x1, [sp, #-16]!; ldr x0, [sp, #16]; b
  __pt_el0_sync`, which saves the user state into the frame
  (`PT_SAVE_USER`), sets `x1 = 0` and branches to `__pt_leave_user`,
  which restores the kernel context and returns from `__pt_run_user`;
* IRQ: the same entry into `__pt_el0_irq`, the same save, then calls into
  Rust (`irq_stack_top`, `irq_dispatch`, `irq_exit`, `el0_irq_leave`) and
  either goes back to EL0 through `__pt_eret_to_user` or leaves through
  `__pt_leave_user` with `x1 = 1`.

The code is cut into straight-line segments, each proved on its own
(`PtOs.TrapSteps`) from the hypotheses here:

| segment | code (extracted) | steps |
|---|---|---|
| `push` | `__pt_run_user` | 13 |
| `restore` | `__pt_eret_to_user` | 40 (ends with `eret`) |
| `vsync`, `virq` | `__pt_vectors` entries 8 and 9 | 3 each |
| `save` | `__pt_el0_sync` / `__pt_el0_irq` words 0–39 | 40 |
| `stail` | `__pt_el0_sync` words 40–41 | 2 |
| `leave` | `__pt_leave_user` | 15 (ends with `ret`) |
| `icall` | `__pt_el0_irq` words 40–43 | 4 (ends with `bl`) |
| `res0`, `res1` | `__pt_el0_irq` words 49–51 / 49, 52, 53 | 3 each |

Every segment runs in the translation context `Ctx r W` of its path:
the reference state `r`'s translation registers and EL, its memory
outside the bytes `W` the path writes, and the kernel's identity map for
the code, the frame, the scratch slot and the `KCTX` block (`IdAt`).
-/

import Arm64.SymTrap
import PtOs.Generated.PtVectors
import PtOs.Generated.PtRunUser
import PtOs.Generated.PtEretToUser
import PtOs.Generated.PtLeaveUser
import PtOs.Generated.PtEl0Sync
import PtOs.Generated.PtEl0Irq

namespace PtOs

open Arm64

/-! ## Code -/

/-- The extracted addresses, as numbers. -/
def vecLo : Nat := ptVectorsAddr.toNat
def runLo : Nat := ptRunUserAddr.toNat
def eretLo : Nat := ptEretToUserAddr.toNat
def leaveLo : Nat := ptLeaveUserAddr.toNat
def syncLo : Nat := ptEl0SyncAddr.toNat
def irqLo : Nat := ptEl0IrqAddr.toNat

/-- `__pt_run_user` falls through into `__pt_eret_to_user`. -/
theorem run_falls_through : runLo + 4 * ptRunUserCode.length = eretLo := by decide

/-- The EL0 synchronous and IRQ entries of the table (offsets 0x400 and
0x480, words 256 and 288). -/
def vecSyncIdx : Nat := 256
def vecIrqIdx : Nat := 288

/-- The target of the `bl` at word 43 of `__pt_el0_irq` (`irq_stack_top` in
the ELF's symbol table). -/
def irqStackTop : Nat := 0x4008bc70

/-- The first 40 words of `__pt_el0_irq` are those of `__pt_el0_sync`
(both are `PT_SAVE_USER`). -/
theorem save_words_same : ∀ k, k < 40 → wordAt ptEl0IrqCode k = wordAt ptEl0SyncCode k := by
  intro k hk
  have h := forallBelow_spec (fun k => (wordAt ptEl0IrqCode k).toNat == (wordAt ptEl0SyncCode k).toNat) 40
    (by decide) k hk
  exact BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true _ _ h)

/-! ## The trap frame -/

/-- The Rust `TrapFrame` (`src/arch/vectors.rs`, `repr(C, align(16))`,
800 bytes): `x0`–`x30`, `ELR`, `SPSR`, `FPCR`, `FPSR`, `SP_EL0`, `q0`–`q31`. -/
structure TrapFrame where
  x : Nat → BitVec 64
  elr : BitVec 64
  spsr : BitVec 64
  fpcr : BitVec 64
  fpsr : BitVec 64
  spEl0 : BitVec 64
  q : Nat → BitVec 128

/-- The 64-bit slot at byte offset `8 i`, `i < 36`. -/
def TrapFrame.slot (f : TrapFrame) (i : Nat) : BitVec 64 :=
  if i < 31 then f.x i else if i = 31 then f.elr else if i = 32 then f.spsr else if i = 33 then f.fpcr
  else if i = 34 then f.fpsr else f.spEl0

/-- Byte `o` of the frame: `x` at 0, `elr` at 248, `spsr` 256, `fpcr` 264,
`fpsr` 272, `sp_el0` 280, `q k` at `288 + 16 k`. -/
def trapByte (f : TrapFrame) (o : Nat) : BitVec 8 :=
  if o < 288 then BitVec.ofNat 8 ((f.slot (o / 8)).toNat >>> (8 * (o % 8)))
  else BitVec.ofNat 8 ((f.q ((o - 288) / 16)).toNat >>> (8 * ((o - 288) % 16)))

/-- Memory holds the frame `f` at `F`. -/
def TrapAt (m : BitVec 64 → BitVec 8) (F : Nat) (f : TrapFrame) : Prop := Span m F 0 800 (trapByte f)

theorem div16 (i k : Nat) (hk : k < 16) : (16 * i + k) / 16 = i := Nat.div_eq_of_lt_le (by omega) (by omega)

theorem mod16 (i k : Nat) (hk : k < 16) : (16 * i + k) % 16 = k :=
  (Nat.div_mod_unique (q := i) (r := k) hk (by omega)).2

theorem trapByte_slot (f : TrapFrame) (i j : Nat) (hi : i < 36) (hj : j < 8) :
    trapByte f (8 * i + j) = BitVec.ofNat 8 ((f.slot i).toNat >>> (8 * j)) := by
  unfold trapByte
  rw [if_pos (by omega), div8 i j hj, mod8 i j hj]

theorem trapByte_q (f : TrapFrame) (k j : Nat) (hk : k < 32) (hj : j < 16) :
    trapByte f (288 + 16 * k + j) = BitVec.ofNat 8 ((f.q k).toNat >>> (8 * j)) := by
  unfold trapByte
  have e : 288 + 16 * k + j - 288 = 16 * k + j := by omega
  rw [if_neg (by omega), e, div16 k j hj, mod16 k j hj]

/-- The bytes of slot `i` written with `w = f.slot i`. -/
theorem trap_hv8 (f : TrapFrame) (i c : Nat) (hi : i < 36) (hc : 8 * i = c) (w : BitVec 64) (hw : f.slot i = w) :
    ∀ j, j < 8 → BitVec.ofNat 8 (w.toNat >>> (8 * j)) = trapByte f (c + j) := by
  intro j hj
  rw [← hc, trapByte_slot f i j hi hj, hw]

/-- The bytes of `q k` written with `w = f.q k`. -/
theorem trap_hv16 (f : TrapFrame) (k c : Nat) (hk : k < 32) (hc : 288 + 16 * k = c) (w : BitVec 128) (hw : f.q k = w) :
    ∀ j, j < 16 → BitVec.ofNat 8 (w.toNat >>> (8 * j)) = trapByte f (c + j) := by
  intro j hj
  rw [← hc, trapByte_q f k j hk hj, hw]

/-- Slot `i` of a frame in memory. -/
theorem trap_rd8 {m : BitVec 64 → BitVec 8} {F : Nat} {f : TrapFrame} (h : TrapAt m F f) (hF : F + 800 ≤ 2 ^ 64)
    (i o : Nat) (hi : i < 36) (ho : 8 * i = o) : readLE m (BitVec.ofNat 64 (F + o)) 8 = (f.slot i).toNat :=
  (readLE_span h (f.slot i).toNat o 8 (Nat.zero_le _) (by omega) hF
    (fun j hj => (trap_hv8 f i o hi ho _ rfl j hj).symm)).trans (BitVec.toNat_mod _)

/-- `q k` of a frame in memory. -/
theorem trap_rd16 {m : BitVec 64 → BitVec 8} {F : Nat} {f : TrapFrame} (h : TrapAt m F f) (hF : F + 800 ≤ 2 ^ 64)
    (k o : Nat) (hk : k < 32) (ho : 288 + 16 * k = o) : readLE m (BitVec.ofNat 64 (F + o)) 16 = (f.q k).toNat :=
  (readLE_span h (f.q k).toNat o 16 (Nat.zero_le _) (by omega) hF
    (fun j hj => (trap_hv16 f k o hk ho _ rfl j hj).symm)).trans (BitVec.toNat_mod _)

/-- Two frames with the same slots and `q` registers have the same bytes. -/
theorem trapAt_congr {m : BitVec 64 → BitVec 8} {F : Nat} {f g : TrapFrame} (h : TrapAt m F f)
    (hs : ∀ i, i < 36 → f.slot i = g.slot i) (hq : ∀ k, k < 32 → f.q k = g.q k) : TrapAt m F g := by
  intro j h0 hj
  rw [h j h0 hj]
  by_cases hlt : j < 288
  · have e : j = 8 * (j / 8) + j % 8 := (Nat.div_add_mod j 8 (by decide)).symm
    rw [e, trapByte_slot f _ _ (by omega) (Nat.mod_lt _ (by decide)),
      trapByte_slot g _ _ (by omega) (Nat.mod_lt _ (by decide)), hs _ (by omega)]
  · have e : j = 288 + 16 * ((j - 288) / 16) + (j - 288) % 16 := by
      have := Nat.div_add_mod (j - 288) 16 (by decide)
      omega
    rw [e, trapByte_q f _ _ (by omega) (Nat.mod_lt _ (by decide)),
      trapByte_q g _ _ (by omega) (Nat.mod_lt _ (by decide)), hq _ (by omega)]

/-! ## The kernel context block -/

/-- What `__pt_run_user` keeps at `SP_EL1` while the thread runs at EL0
(`KCTX_SIZE` = 176): the trap frame pointer, the kernel's FPCR, `x19`–`x30`
and `d8`–`d15`, in 22 slots. -/
structure Kctx where
  frame : BitVec 64
  fpcr : BitVec 64
  x : Nat → BitVec 64
  d : Nat → BitVec 64

def Kctx.slot (k : Kctx) (i : Nat) : BitVec 64 :=
  if i = 0 then k.frame else if i = 1 then k.fpcr else if i < 14 then k.x (i + 17) else k.d (i - 6)

/-- Memory holds the block `k` at `C`. -/
def KctxAt (m : BitVec 64 → BitVec 8) (C : Nat) (k : Kctx) : Prop :=
  ∀ i, i < 22 → readLE m (BitVec.ofNat 64 (C + 8 * i)) 8 = (k.slot i).toNat

/-- The block `__pt_run_user` pushes in the state it is entered in. -/
def kctxOf (y : XState) : Kctx :=
  { frame := y.core.rX 0, fpcr := y.core.sys.FPCR, x := fun i => y.core.rX i, d := fun i => y.rD i }

theorem kctx_rd {m : BitVec 64 → BitVec 8} {C : Nat} {k : Kctx} (h : KctxAt m C k) (i o : Nat) (hi : i < 22)
    (ho : 8 * i = o) : readLE m (BitVec.ofNat 64 (C + o)) 8 = (k.slot i).toNat := by
  rw [← ho]
  exact h i hi

/-- The block survives writes elsewhere. -/
theorem kctx_agree {m m' : BitVec 64 → BitVec 8} {C : Nat} {k : Kctx} {W : Nat → Prop} (h : KctxAt m C k)
    (hag : Agree m' m W) (hW : ∀ y, C ≤ y → y < C + 176 → ¬ W y) (hC : C + 176 ≤ 2 ^ 64) : KctxAt m' C k := by
  intro i hi
  rw [readLE_of_agree hag (C + 8 * i) 8 (by omega) (fun y h1 h2 => hW y (by omega) (by omega))]
  exact h i hi

theorem trap_agree {m m' : BitVec 64 → BitVec 8} {F : Nat} {f : TrapFrame} {W : Nat → Prop} (h : TrapAt m F f)
    (hag : Agree m' m W) (hW : ∀ y, F ≤ y → y < F + 800 → ¬ W y) (hF : F + 800 ≤ 2 ^ 64) : TrapAt m' F f :=
  span_agree h hag (fun y h1 h2 => hW y (by omega) (by omega)) hF

/-! ## Arithmetic on offsets

Stated for a variable bound `P` so that `omega` never sees `2 ^ 64` as a
numeral (`checker2` is slow on large ones). -/

theorem off_lt (F n o P : Nat) (h : F + n ≤ P) (ho : o < n) : F + o < P := by omega

theorem off_le (F n o k P : Nat) (h : F + n ≤ P) (hk : o + k ≤ n) : F + o + k ≤ P := by omega

theorem toNat_off {F n : Nat} (h : F + n ≤ 2 ^ 64) (o : Nat) (ho : o < n) :
    (BitVec.ofNat 64 (F + o)).toNat = F + o :=
  toNat_ofNat_lt (off_lt F n o _ h ho)

theorem al_off {F n : Nat} (h : F + n ≤ 2 ^ 64) (hF : F % 16 = 0) (o k : Nat) (ho : o < n) (hk : o % k = 0)
    (hk16 : k = 8 ∨ k = 16) : (BitVec.ofNat 64 (F + o)).toNat % k = 0 := by
  rw [toNat_off h o ho]
  rcases hk16 with e | e <;> rw [e] at hk ⊢ <;> omega

theorem in_off (F n o k : Nat) (h : o + k ≤ n) : ∀ y, F + o ≤ y → y < F + o + k → F ≤ y ∧ y < F + n :=
  fun _ h1 h2 => ⟨by omega, by omega⟩

/-- A frame/region slot of a 64-bit `BitVec` read back. -/
theorem ofNat_toNat' (v : BitVec 64) : BitVec.ofNat 64 v.toNat = v := BitVec.ofNat_toNat v

/-! ## Regions -/

/-- The 800 bytes of a trap frame at `F`. -/
def frW (F : Nat) : Nat → Prop := fun v => F ≤ v ∧ v < F + 800

/-- The 176 bytes of a `KCTX` block at `C`. -/
def kcW (C : Nat) : Nat → Prop := fun v => C ≤ v ∧ v < C + 176

/-- The 16 bytes of the scratch slot at `S` (the user's `x0`, `x1`). -/
def scW (S : Nat) : Nat → Prop := fun v => S ≤ v ∧ v < S + 16

/-! ## Segment hypotheses

Each segment is entered in `y` and runs in the context `Ctx r W`. The
common part: entered at its first word, at EL1 on `SP_EL1`, not in an
illegal state. -/

/-- `push` (`__pt_run_user`): `x0` the frame, the block pushed at
`SP - 176`. -/
def puK (y : XState) : Nat := y.core.SP_EL1.toNat - 176

structure PushPre (r : State) (W : Nat → Prop) (y : XState) : Prop where
  ctx : Ctx r W y.core
  pc : y.core.PC = BitVec.ofNat 64 (runLo + 4 * 0)
  code : CodeOk r W runLo ptRunUserCode
  il : y.core.PSTATE.IL = false
  el : y.core.PSTATE.EL = .EL1
  spsel : y.core.PSTATE.SPSel = true
  sp_ge : 176 ≤ y.core.SP_EL1.toNat
  sp_al : y.core.SP_EL1.toNat % 16 = 0
  wsub : ∀ v, kcW (puK y) v → W v
  write_id : ∀ va : BitVec 64, kcW (puK y) va.toNat → IdAt r W .WRITE va

/-- `restore` (`__pt_eret_to_user`): `x0` the frame holding `f`. -/
def reF (y : XState) : Nat := (y.core.rX 0).toNat

structure RestorePre (r : State) (W : Nat → Prop) (y : XState) (f : TrapFrame) : Prop where
  ctx : Ctx r W y.core
  pc : y.core.PC = BitVec.ofNat 64 (eretLo + 4 * 0)
  code : CodeOk r W eretLo ptEretToUserCode
  il : y.core.PSTATE.IL = false
  el : y.core.PSTATE.EL = .EL1
  spsel : y.core.PSTATE.SPSel = true
  fr_al : reF y % 16 = 0
  fr_lt : reF y + 800 ≤ 2 ^ 64
  frame : TrapAt y.core.mem (reF y) f
  read_id : ∀ va : BitVec 64, frW (reF y) va.toNat → IdAt r W .READ va

/-- `vsync`/`virq` (vector table word `idx`): `SP` the `KCTX` block,
whose first slot is the frame pointer; the scratch slot below it. -/
def veC (y : XState) : Nat := y.core.SP_EL1.toNat

structure VecPre (r : State) (W : Nat → Prop) (y : XState) (idx : Nat) (fp : BitVec 64) : Prop where
  ctx : Ctx r W y.core
  pc : y.core.PC = BitVec.ofNat 64 (vecLo + 4 * idx)
  code : CodeOk r W vecLo ptVectorsCode
  il : y.core.PSTATE.IL = false
  el : y.core.PSTATE.EL = .EL1
  spsel : y.core.PSTATE.SPSel = true
  sp_ge : 16 ≤ veC y
  sp_al : veC y % 16 = 0
  sp_lt : veC y + 176 ≤ 2 ^ 64
  wsub : ∀ v, scW (veC y - 16) v → W v
  write_id : ∀ va : BitVec 64, scW (veC y - 16) va.toNat → IdAt r W .WRITE va
  read_id : ∀ va : BitVec 64, veC y ≤ va.toNat → va.toNat < veC y + 8 → IdAt r W .READ va
  kc0 : readLE y.core.mem (BitVec.ofNat 64 (veC y + 0)) 8 = fp.toNat

/-- `save` (`PT_SAVE_USER` at `B`, the first 40 words of `ws`): `x0` the
frame, `SP` the scratch slot holding the user's `x0` and `x1`. -/
def saS (y : XState) : Nat := y.core.SP_EL1.toNat
def saF (y : XState) : Nat := (y.core.rX 0).toNat

structure SavePre (r : State) (W : Nat → Prop) (y : XState) (B : Nat) (ws : List (BitVec 32)) (u0 u1 : BitVec 64) :
    Prop where
  ctx : Ctx r W y.core
  pc : y.core.PC = BitVec.ofNat 64 (B + 4 * 0)
  code : CodeOk r W B ws
  len : 40 ≤ ws.length
  words : ∀ k, k < 40 → wordAt ws k = wordAt ptEl0SyncCode k
  il : y.core.PSTATE.IL = false
  el : y.core.PSTATE.EL = .EL1
  spsel : y.core.PSTATE.SPSel = true
  sc_al : saS y % 16 = 0
  sc_lt : saS y + 16 ≤ 2 ^ 64
  sc0 : readLE y.core.mem (BitVec.ofNat 64 (saS y + 0)) 8 = u0.toNat
  sc1 : readLE y.core.mem (BitVec.ofNat 64 (saS y + 8)) 8 = u1.toNat
  fr_al : saF y % 16 = 0
  fr_lt : saF y + 800 ≤ 2 ^ 64
  disj : saS y + 16 ≤ saF y ∨ saF y + 800 ≤ saS y
  wsub : ∀ v, frW (saF y) v → W v
  write_id : ∀ va : BitVec 64, frW (saF y) va.toNat → IdAt r W .WRITE va
  read_id : ∀ va : BitVec 64, scW (saS y) va.toNat → IdAt r W .READ va

/-- The frame `PT_SAVE_USER` writes, entered in `y` with the user's `x0`,
`x1` in the scratch slot. -/
def userFrame (y : XState) (u0 u1 : BitVec 64) : TrapFrame :=
  { x := fun i => if i = 0 then u0 else if i = 1 then u1 else y.core.rX i,
    elr := y.core.sys.ELR_EL1, spsr := y.core.sys.SPSR_EL1, fpcr := y.core.sys.FPCR, fpsr := y.core.sys.FPSR,
    spEl0 := y.core.SP_EL0, q := fun k => y.rQ k }

/-- `stail` (`__pt_el0_sync` words 40, 41). -/
structure TailPre (r : State) (W : Nat → Prop) (y : XState) : Prop where
  ctx : Ctx r W y.core
  pc : y.core.PC = BitVec.ofNat 64 (syncLo + 4 * 40)
  code : CodeOk r W syncLo ptEl0SyncCode
  il : y.core.PSTATE.IL = false
  el : y.core.PSTATE.EL = .EL1

/-- `leave` (`__pt_leave_user`): `SP` the `KCTX` block holding `k`. -/
def leC (y : XState) : Nat := y.core.SP_EL1.toNat

structure LeavePre (r : State) (W : Nat → Prop) (y : XState) (k : Kctx) : Prop where
  ctx : Ctx r W y.core
  pc : y.core.PC = BitVec.ofNat 64 (leaveLo + 4 * 0)
  code : CodeOk r W leaveLo ptLeaveUserCode
  il : y.core.PSTATE.IL = false
  el : y.core.PSTATE.EL = .EL1
  spsel : y.core.PSTATE.SPSel = true
  kc_al : leC y % 16 = 0
  kc_lt : leC y + 176 ≤ 2 ^ 64
  kctx : KctxAt y.core.mem (leC y) k
  read_id : ∀ va : BitVec 64, kcW (leC y) va.toNat → IdAt r W .READ va

/-- `icall` (`__pt_el0_irq` words 40–43, up to the call of
`irq_stack_top`). -/
structure ICallPre (r : State) (W : Nat → Prop) (y : XState) : Prop where
  ctx : Ctx r W y.core
  pc : y.core.PC = BitVec.ofNat 64 (irqLo + 4 * 40)
  code : CodeOk r W irqLo ptEl0IrqCode
  il : y.core.PSTATE.IL = false
  el : y.core.PSTATE.EL = .EL1
  spsel : y.core.PSTATE.SPSel = true

/-- `res0`/`res1` (`__pt_el0_irq` from word 49, after `el0_irq_leave`
returned). -/
structure ResPre (r : State) (W : Nat → Prop) (y : XState) : Prop where
  ctx : Ctx r W y.core
  pc : y.core.PC = BitVec.ofNat 64 (irqLo + 4 * 49)
  code : CodeOk r W irqLo ptEl0IrqCode
  il : y.core.PSTATE.IL = false
  el : y.core.PSTATE.EL = .EL1

/-! ## Translation facts for the segments -/

section
variable {r : State} {W : Nat → Prop}

theorem push_wr {y : XState} (h : PushPre r W y) (o : Nat) (ho : o < 176) {s : State} (hs : Ctx r W s) :
    ∃ d, translate s .WRITE (BitVec.ofNat 64 (puK y + o)) = .ok (BitVec.ofNat 64 (puK y + o)) d := by
  have hK : puK y + 176 ≤ 2 ^ 64 := by
    have := y.core.SP_EL1.isLt
    have := h.sp_ge
    unfold puK
    omega
  exact ctx_tr hs (h.write_id _ (by rw [toNat_off hK o ho]; exact ⟨Nat.le_add_right _ _, by omega⟩))

theorem push_K (y : XState) (h : PushPre r W y) : puK y + 176 ≤ 2 ^ 64 ∧ puK y % 16 = 0 := by
  have := y.core.SP_EL1.isLt
  have := h.sp_ge
  have := h.sp_al
  unfold puK
  exact ⟨by omega, by omega⟩

theorem push_sub (y : XState) (h : PushPre r W y) : y.core.SP_EL1 - BitVec.ofNat 64 176 = BitVec.ofNat 64 (puK y) :=
  sub_ofNat_of_le y.core.SP_EL1 176 h.sp_ge

theorem restore_rd {y : XState} {f : TrapFrame} (h : RestorePre r W y f) (o : Nat) (ho : o < 800) {s : State}
    (hs : Ctx r W s) :
    ∃ d, translate s .READ (BitVec.ofNat 64 (reF y + o)) = .ok (BitVec.ofNat 64 (reF y + o)) d :=
  ctx_tr hs (h.read_id _ (by rw [toNat_off h.fr_lt o ho]; exact ⟨Nat.le_add_right _ _, by omega⟩))

theorem vec_wr {y : XState} {idx : Nat} {fp : BitVec 64} (h : VecPre r W y idx fp) (o : Nat) (ho : o < 16) {s : State}
    (hs : Ctx r W s) :
    ∃ d, translate s .WRITE (BitVec.ofNat 64 (veC y - 16 + o)) = .ok (BitVec.ofNat 64 (veC y - 16 + o)) d := by
  have hS : veC y - 16 + 16 ≤ 2 ^ 64 := by have := h.sp_lt; have := h.sp_ge; omega
  exact ctx_tr hs (h.write_id _ (by rw [toNat_off hS o ho]; exact ⟨Nat.le_add_right _ _, by omega⟩))

theorem vec_rd {y : XState} {idx : Nat} {fp : BitVec 64} (h : VecPre r W y idx fp) {s : State} (hs : Ctx r W s) :
    ∃ d, translate s .READ (BitVec.ofNat 64 (veC y - 16 + 16)) = .ok (BitVec.ofNat 64 (veC y - 16 + 16)) d := by
  have e : veC y - 16 + 16 = veC y + 0 := by have := h.sp_ge; omega
  rw [e]
  exact ctx_tr hs (h.read_id _ (by rw [toNat_off h.sp_lt 0 (by decide)]; omega)
    (by rw [toNat_off h.sp_lt 0 (by decide)]; omega))

theorem vec_rd_o {y : XState} {idx : Nat} {fp : BitVec 64} (h : VecPre r W y idx fp) (o : Nat) (ho : o = 16)
    {s : State} (hs : Ctx r W s) :
    ∃ d, translate s .READ (BitVec.ofNat 64 (veC y - 16 + o)) = .ok (BitVec.ofNat 64 (veC y - 16 + o)) d := by
  rw [ho]
  exact vec_rd h hs

theorem save_wr {y : XState} {B : Nat} {ws : List (BitVec 32)} {u0 u1 : BitVec 64} (h : SavePre r W y B ws u0 u1)
    (o : Nat) (ho : o < 800) {s : State} (hs : Ctx r W s) :
    ∃ d, translate s .WRITE (BitVec.ofNat 64 (saF y + o)) = .ok (BitVec.ofNat 64 (saF y + o)) d :=
  ctx_tr hs (h.write_id _ (by rw [toNat_off h.fr_lt o ho]; exact ⟨Nat.le_add_right _ _, by omega⟩))

theorem save_rd {y : XState} {B : Nat} {ws : List (BitVec 32)} {u0 u1 : BitVec 64} (h : SavePre r W y B ws u0 u1)
    (o : Nat) (ho : o < 16) {s : State} (hs : Ctx r W s) :
    ∃ d, translate s .READ (BitVec.ofNat 64 (saS y + o)) = .ok (BitVec.ofNat 64 (saS y + o)) d :=
  ctx_tr hs (h.read_id _ (by rw [toNat_off h.sc_lt o ho]; exact ⟨Nat.le_add_right _ _, by omega⟩))

theorem leave_rd {y : XState} {k : Kctx} (h : LeavePre r W y k) (o : Nat) (ho : o < 176) {s : State}
    (hs : Ctx r W s) :
    ∃ d, translate s .READ (BitVec.ofNat 64 (leC y + o)) = .ok (BitVec.ofNat 64 (leC y + o)) d :=
  ctx_tr hs (h.read_id _ (by rw [toNat_off h.kc_lt o ho]; exact ⟨Nat.le_add_right _ _, by omega⟩))

/-- A save word, through `SavePre.words`. -/
theorem save_word {y : XState} {B : Nat} {ws : List (BitVec 32)} {u0 u1 : BitVec 64} (h : SavePre r W y B ws u0 u1)
    (k : Nat) (hk : k < 40) (w : BitVec 32) (hw : wordAt ptEl0SyncCode k = w) : wordAt ws k = w :=
  (h.words k hk).trans hw

theorem save_len {y : XState} {B : Nat} {ws : List (BitVec 32)} {u0 u1 : BitVec 64} (h : SavePre r W y B ws u0 u1)
    (k : Nat) (hk : k < 40) : k < ws.length := Nat.lt_of_lt_of_le hk h.len

/-! ### Base registers -/

theorem le_sp {y : XState} {k : Kctx} (_h : LeavePre r W y k) : y.core.SP_EL1 = BitVec.ofNat 64 (leC y) :=
  (BitVec.ofNat_toNat _).symm

theorem re_x0 {y : XState} {f : TrapFrame} (_h : RestorePre r W y f) : y.core.rX 0 = BitVec.ofNat 64 (reF y) :=
  (BitVec.ofNat_toNat _).symm

theorem sa_x0 {y : XState} {B : Nat} {ws : List (BitVec 32)} {u0 u1 : BitVec 64} (_h : SavePre r W y B ws u0 u1) :
    y.core.rX 0 = BitVec.ofNat 64 (saF y) :=
  (BitVec.ofNat_toNat _).symm

theorem sa_sp {y : XState} {B : Nat} {ws : List (BitVec 32)} {u0 u1 : BitVec 64} (_h : SavePre r W y B ws u0 u1) :
    y.core.SP_EL1 = BitVec.ofNat 64 (saS y + 0) :=
  (BitVec.ofNat_toNat _).symm

theorem sa_al {y : XState} {B : Nat} {ws : List (BitVec 32)} {u0 u1 : BitVec 64} (h : SavePre r W y B ws u0 u1)
    (o : Nat) (ho : o = 0 ∨ o = 8) : (BitVec.ofNat 64 (saS y + o)).toNat % 8 = 0 := by
  have := h.sc_lt
  have := h.sc_al
  rw [toNat_off h.sc_lt o (by omega)]
  omega

/-- The scratch slot is outside the frame the save writes. -/
theorem sa_sc {y : XState} {B : Nat} {ws : List (BitVec 32)} {u0 u1 : BitVec 64} (h : SavePre r W y B ws u0 u1)
    {m : BitVec 64 → BitVec 8} (hag : Agree m y.core.mem (frW (saF y))) (o : Nat) (ho : o = 0 ∨ o = 8) (v : BitVec 64)
    (hv : readLE y.core.mem (BitVec.ofNat 64 (saS y + o)) 8 = v.toNat) :
    readLE m (BitVec.ofNat 64 (saS y + o)) 8 = v.toNat := by
  have h1 := h.sc_lt
  have h2 := h.disj
  rw [readLE_of_agree hag (saS y + o) 8 (by omega) (fun v hv1 hv2 hw => by
    have := hw.1
    have := hw.2
    omega)]
  exact hv

/-- The scratch slot `pre-index` address: `SP - 16`. -/
theorem vec_sc_lt {y : XState} {idx : Nat} {fp : BitVec 64} (h : VecPre r W y idx fp) : veC y - 16 + 16 ≤ 2 ^ 64 := by
  have h1 := h.sp_ge
  have h2 := h.sp_lt
  omega

theorem wrap_sub (P x c : Nat) (hx : x < P) (hc : c ≤ x) (h0 : 0 < c) : (x + (P - c) % P) % P = x - c := by
  have h1 : (P - c) % P = P - c := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have e : x + (P - c) = (x - c) + 1 * P := by omega
  rw [e, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem vec_pre {y : XState} {idx : Nat} {fp : BitVec 64} (h : VecPre r W y idx fp) :
    y.core.SP_EL1 + BitVec.ofNat 64 (2 ^ 64 - 16) = BitVec.ofNat 64 (veC y - 16 + 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    wrap_sub (2 ^ 64) y.core.SP_EL1.toNat 16 y.core.SP_EL1.isLt h.sp_ge (by decide)]
  exact (Nat.mod_eq_of_lt (off_lt (veC y - 16) 16 0 _ (vec_sc_lt h) (by decide))).symm

theorem vec_al {y : XState} {idx : Nat} {fp : BitVec 64} (h : VecPre r W y idx fp) (o : Nat) (ho : o = 0 ∨ o = 8 ∨ o = 16) :
    (BitVec.ofNat 64 (veC y - 16 + o)).toNat % 8 = 0 := by
  have h1 := h.sp_ge
  have h2 := h.sp_lt
  have h3 := h.sp_al
  rw [toNat_ofNat_lt (A := veC y - 16 + o) (by omega)]
  omega

/-- The frame pointer at the bottom of the `KCTX` block, read after the
scratch slot below it was written. -/
theorem vec_kc0 {y : XState} {idx : Nat} {fp : BitVec 64} (h : VecPre r W y idx fp) {m : BitVec 64 → BitVec 8}
    (hag : Agree m y.core.mem (scW (veC y - 16))) : readLE m (BitVec.ofNat 64 (veC y - 16 + 16)) 8 = fp.toNat := by
  have h1 := h.sp_ge
  have h2 := h.sp_lt
  have e : veC y - 16 + 16 = veC y + 0 := by omega
  rw [e, readLE_of_agree hag (veC y + 0) 8 (by omega) (fun v hv1 hv2 hw => by
    have := hw.2
    omega)]
  exact h.kc0

end

/-- `msr SP_EL0, Xt` at `SPSel = 1`. -/
theorem sysWrite_spEl0' (s : State) (v : BitVec 64) (h : s.PSTATE.SPSel = true) :
    sysWrite s 0xc208 v = .some { s with SP_EL0 := v } := by
  show (if s.PSTATE.SPSel then Option.some { s with SP_EL0 := v } else Option.none) = _
  rw [h]
  rfl

end PtOs

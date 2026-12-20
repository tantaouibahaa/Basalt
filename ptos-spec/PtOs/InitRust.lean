/-!
# pt-os's Rust boot path, from `boot_primary` to `kernel_main`

`PtOs.Generated.Init` is `boot_primary` (`kernel.rs:46-83`) and what it
calls on the QEMU `virt` board, translated by `basalt-rust` (unit
`ptos-init`): `percpu::init_this_cpu` (`msr tpidr_el1`), the PSCI
conduit, the PL011's `init` and the GICv2's `init_distributor` and
`init_cpu` (MMIO, `Rust.mmioRead32`/`mmioWrite32` on `St.dev`), the frame
allocator's `init` (`PtOs.Generated.Frame`) and `PERCPU[0].online`. Not
translated, and parameters of the translation: the boot breadcrumbs
(`print_cpu_breadcrumb`, `print_boot_info`: `println!`), the heap's
`init` (`linked_list_allocator`), the idle thread
(`sched::init_idle_thread`) and the application's `kernel_main`, where
the path ends.

* `Calls R f`: what the proofs assume of an untranslated call `f`: it
  returns, logs no TTBR0 write, writes memory only in `R`, accesses
  devices only below RAM, and leaves the frame allocator alone. The heap's
  `init` may write the heap region `__heap_start..__heap_end`
  (`InHeap`), the others no memory of the translation.
* `boot_primary_spec`: for every device input and every initial state,
  the code before `kernel_main` returns (no panic, no undefined
  behaviour): `boot_primary` is `kernel_main` on a state `st1` that is
  `Kept` (only `msr tpidr_el1` and what the calls above log, memory
  written only in the heap region, device accesses only below RAM), whose
  frame allocator is exactly what one call of `frame::init` with
  `kernel_region()`, `kernel_text()` and `ram_end()` leaves: `PoolInv`,
  no frame marked, every frame of the pool past `__kernel_end`.
* `PtOs/InitMain.lean` joins this with the assembly boot path:
  `heap_not_protected` (the heap region holds no protected or pool
  frame), `init_rel` (from `BootPost`, `Steps` to the machine after the
  Rust code and `Mmu.Rel` there) and `reset_to_rel` (from `BootPre`).
-/

import PtOs.Generated.Init
import PtOs.MmuBoot

namespace PtOs.InitRust

open Arm64
open PtOs.MmuBits

abbrev S := Init.St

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

theorem okP_mul {ov : Rust.Overflow} {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) :
    OkP (Rust.mul ov a b) (fun v => v.toNat = a.toNat * b.toNat) := by
  refine ⟨a * b, if_pos h, ?_⟩
  show (a * b).toNat = a.toNat * b.toNat
  rw [UInt64.toNat_mul]
  exact Nat.mod_eq_of_lt h

theorem okP_sub {ov : Rust.Overflow} {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    OkP (Rust.sub ov a b) (fun v => v.toNat = a.toNat - b.toNat) := by
  refine ⟨a - b, if_pos h, ?_⟩
  show (a - b).toNat = a.toNat - b.toNat
  rw [UInt64.toNat_sub]
  have := a.toNat_lt
  have := b.toNat_lt
  rw [show UInt64.size - b.toNat + a.toNat = (a.toNat - b.toNat) + UInt64.size * 1 by omega, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem okP_add32 {ov : Rust.Overflow} {a b : UInt32} (h : a.toNat + b.toNat < 2 ^ 32) :
    OkP (Rust.add32 ov a b) (fun v => v.toNat = a.toNat + b.toNat) := by
  refine ⟨a + b, if_pos h, ?_⟩
  show (a + b).toNat = a.toNat + b.toNat
  rw [UInt32.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem okP_mul32 {ov : Rust.Overflow} {a b : UInt32} (h : a.toNat * b.toNat < 2 ^ 32) :
    OkP (Rust.mul32 ov a b) (fun v => v.toNat = a.toNat * b.toNat) := by
  refine ⟨a * b, if_pos h, ?_⟩
  show (a * b).toNat = a.toNat * b.toNat
  rw [UInt32.toNat_mul]
  exact Nat.mod_eq_of_lt h

theorem okP_shl32 {ov : Rust.Overflow} {a b : UInt32} (h : b.toNat < 32) :
    OkP (Rust.shl32 ov a b) (fun v => v = a <<< b) :=
  ⟨a <<< b, if_pos h, rfl⟩

theorem okP_index {α : Type} {n : Nat} {a : Rust.Arr α} {i : UInt64} (h : i.toNat < n) :
    OkP (Rust.index n a i) (fun v => v = a i.toNat) :=
  ⟨a i.toNat, Rust.index_ok a h, rfl⟩

/-! ## Loops -/

/-- What holds of a loop body's outcome: `I` of the state it goes on
with, `J` of the result it returns. -/
def CtlOk {α ρ : Type} (I : α → Prop) (J : ρ → Prop) : Rust.Ctl α ρ → Prop
  | .next s => I s
  | .brk s => I s
  | .ret r => J r

/-- `n` iterations from `i` toward `top`: each body call sees an index
below `top`. -/
theorem forN_total {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)}
    {top : Nat} (htop : top < 2 ^ 64) (hb : ∀ (i : UInt64) (s : α), i.toNat < top → I s → OkP (body i s) (CtlOk I J)) :
    ∀ (n : Nat) (i : UInt64) (s : α), i.toNat + n = top → I s → OkP (Rust.forN n i s body) (CtlOk I J) := by
  intro n
  induction n with
  | zero =>
    intro i s _ hs
    exact okP_ok hs
  | succ n ih =>
    intro i s hn hs
    unfold Rust.forN
    refine okP_bind (hb i s (by omega) hs) ?_
    intro c hc
    have hi1 : (i + 1).toNat = i.toNat + 1 := Frame.u64_add (by have e : (1 : UInt64).toNat = 1 := rfl; rw [e]; omega)
    cases c with
    | next s' => exact ih (i + 1) s' (by rw [hi1]; omega) hc
    | brk s' => exact okP_ok hc
    | ret r => exact okP_ok hc

theorem forRange_total {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)}
    {lo hi : UInt64} {s : α} (hle : lo.toNat ≤ hi.toNat) (hb : ∀ (i : UInt64) (s : α), i.toNat < hi.toNat → I s → OkP (body i s) (CtlOk I J))
    (hs : I s) : OkP (Rust.forRange lo hi s body) (CtlOk I J) :=
  forN_total hi.toNat_lt hb (hi.toNat - lo.toNat) lo s (by omega) hs

theorem forStep32N_total {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt32 → α → Rust.Out (Rust.Ctl α ρ)}
    (hb : ∀ i s, I s → OkP (body i s) (CtlOk I J)) :
    ∀ (n : Nat) (i step : UInt32) (s : α), I s → OkP (Rust.forStep32N n i step s body) (CtlOk I J) := by
  intro n
  induction n with
  | zero =>
    intro i step s hs
    exact okP_ok hs
  | succ n ih =>
    intro i step s hs
    unfold Rust.forStep32N
    refine okP_bind (hb i s hs) ?_
    intro c hc
    cases c with
    | next s' => exact ih (i + step) step s' hc
    | brk s' => exact okP_ok hc
    | ret r => exact okP_ok hc

theorem forRangeStep32_total {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt32 → α → Rust.Out (Rust.Ctl α ρ)}
    {lo hi step : UInt32} {s : α} (hb : ∀ i s, I s → OkP (body i s) (CtlOk I J)) (hs : I s) :
    OkP (Rust.forRangeStep32 lo hi step s body) (CtlOk I J) :=
  forStep32N_total hb _ lo step s hs

theorem loopThen_total {α ρ β : Type} {I : α → Prop} {J : ρ → Prop} {P : β → Prop} {c : Rust.Ctl α ρ}
    {k : α → Rust.Out β} {ret : ρ → Rust.Out β} (hc : CtlOk I J c) (hk : ∀ s, I s → OkP (k s) P)
    (hr : ∀ x, J x → OkP (ret x) P) : OkP (Rust.loopThen c k ret) P := by
  cases c with
  | next s => exact hk s hc
  | brk s => exact hk s hc
  | ret x => exact hr x hc

/-! ## What the boot path's Rust code may do -/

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

/-- The address of a device access. -/
def accAddr : Rust.DevAccess → UInt64
  | .read32 a _ => a
  | .write32 a _ => a

/-- An address of `virt`'s first GiB (flash, the GIC, the UART, ...: all
MMIO, `virt.rs:31`), below RAM (`RAM_START = 0x4000_0000`). -/
def DevAddr (a : UInt64) : Prop := a.toNat < 0x40000000

def AllDev : List Rust.DevAccess → Prop
  | [] => True
  | x :: l => DevAddr (accAddr x) ∧ AllDev l

theorem allDev_append : ∀ (a b : List Rust.DevAccess), AllDev a → AllDev b → AllDev (a ++ b)
  | [], _, _, hb => hb
  | _ :: l, b, ha, hb => ⟨ha.1, allDev_append l b ha.2 hb⟩

/-- From `st0` to `st`: the instructions logged write no TTBR0, memory is
written only at addresses in `R`, and every device access is below RAM. -/
structure Kept (R : Nat → Prop) (st0 st : S) : Prop where
  log : ∃ ins, st.asm = st0.asm ++ ins ∧ AllNoTtbr ins
  mem : ∀ x, ¬R x → st.mem x = st0.mem x
  dev : ∃ acc, st.dev.log = st0.dev.log ++ acc ∧ AllDev acc

theorem kept_refl (R : Nat → Prop) (st : S) : Kept R st st :=
  ⟨⟨[], (List.append_nil _).symm, True.intro⟩, fun _ _ => rfl, ⟨[], (List.append_nil _).symm, True.intro⟩⟩

theorem kept_trans {R : Nat → Prop} {st1 st2 st3 : S} (h1 : Kept R st1 st2) (h2 : Kept R st2 st3) : Kept R st1 st3 := by
  obtain ⟨a, ha, aa⟩ := h1.log
  obtain ⟨b, hb, ab⟩ := h2.log
  obtain ⟨x, hx, ax⟩ := h1.dev
  obtain ⟨y, hy, ay⟩ := h2.dev
  refine ⟨⟨a ++ b, ?_, allNoTtbr_append a b aa ab⟩, fun z hz => (h2.mem z hz).trans (h1.mem z hz),
    ⟨x ++ y, ?_, allDev_append x y ax ay⟩⟩
  · rw [hb, ha, List.append_assoc]
  · rw [hy, hx, List.append_assoc]

theorem kept_mono {R R' : Nat → Prop} {st0 st : S} (h : Kept R st0 st) (hr : ∀ x, R x → R' x) : Kept R' st0 st :=
  ⟨h.log, fun x hx => h.mem x (fun h' => hx (hr x h')), h.dev⟩

/-- No address. -/
def NoMem (_ : Nat) : Prop := False

/-- `Kept`, and the frame allocator unchanged. -/
def Calm (R : Nat → Prop) (st0 st : S) : Prop := Kept R st0 st ∧ st.POOL = st0.POOL

theorem calm_refl (R : Nat → Prop) (st : S) : Calm R st st := ⟨kept_refl R st, rfl⟩

theorem calm_trans {R : Nat → Prop} {st1 st2 st3 : S} (h1 : Calm R st1 st2) (h2 : Calm R st2 st3) : Calm R st1 st3 :=
  ⟨kept_trans h1.1 h2.1, h2.2.trans h1.2⟩

theorem calm_mono {R R' : Nat → Prop} {st0 st : S} (h : Calm R st0 st) (hr : ∀ x, R x → R' x) : Calm R' st0 st :=
  ⟨kept_mono h.1 hr, h.2⟩

/-- A step that only changes fields `Calm` does not look at. -/
theorem calm_upd {R : Nat → Prop} {st0 st st' : S} (h : Calm R st0 st) (ha : st'.asm = st.asm) (hm : st'.mem = st.mem)
    (hd : st'.dev.log = st.dev.log) (hp : st'.POOL = st.POOL) : Calm R st0 st' := by
  refine calm_trans h ⟨⟨⟨[], ?_, True.intro⟩, fun x _ => by rw [hm], ⟨[], ?_, True.intro⟩⟩, hp⟩
  · rw [ha, List.append_nil]
  · rw [hd, List.append_nil]

/-- A step that logs one device access below RAM. -/
theorem calm_dev {R : Nat → Prop} {st0 st st' : S} (h : Calm R st0 st) (ha : st'.asm = st.asm) (hm : st'.mem = st.mem)
    (hp : st'.POOL = st.POOL) {x : Rust.DevAccess} (hd : st'.dev.log = st.dev.log ++ [x]) (hx : DevAddr (accAddr x)) :
    Calm R st0 st' := by
  refine calm_trans h ⟨⟨⟨[], ?_, True.intro⟩, fun y _ => by rw [hm], ⟨[x], hd, ⟨hx, True.intro⟩⟩⟩, hp⟩
  rw [ha, List.append_nil]

/-- **An untranslated call** (`Unit::opaque`, `Unit::extern_opaque`), as
the proofs assume it to be: from every state it returns, and the state
after it is `Calm` with memory written only in `R`. -/
def Calls (R : Nat → Prop) (f : S → Rust.Out (Unit × S)) : Prop := ∀ st, OkP (f st) (fun r => Calm R st r.2)

/-! ## The devices -/

section
variable {c : Init.Ctx}

theorem mmioRead_total {d : Rust.Dev} {a : UInt64} (h4 : a.toNat % 4 = 0) (h0 : a.toNat ≠ 0) :
    OkP (Rust.mmioRead32 d a) (fun r => r.2.log = d.log ++ [.read32 a r.1]) := by
  unfold Rust.mmioRead32
  rw [if_pos (And.intro h4 h0)]
  exact okP_ok rfl

theorem mmioWrite_total {d : Rust.Dev} {a : UInt64} {v : UInt32} (h4 : a.toNat % 4 = 0) (h0 : a.toNat ≠ 0) :
    OkP (Rust.mmioWrite32 d a v) (fun d' => d'.log = d.log ++ [.write32 a v]) := by
  unfold Rust.mmioWrite32
  rw [if_pos (And.intro h4 h0)]
  exact okP_ok rfl

/-- `gic::wr(a, v)` at an aligned device address. -/
theorem wr_total {a : UInt64} {v : UInt32} {st0 st : S} (hk : Calm NoMem st0 st) (h4 : a.toNat % 4 = 0)
    (h0 : a.toNat ≠ 0) (hd : a.toNat < 0x40000000) : OkP (Init.wr c a v st) (fun r => Calm NoMem st0 r.2) := by
  unfold Init.wr
  refine okP_bind (mmioWrite_total (v := v) h4 h0) ?_
  intro d hdl
  exact okP_ok (calm_dev hk rfl rfl rfl hdl hd)

/-- `gic::rd(a)` at an aligned device address. -/
theorem rd_total {a : UInt64} {st0 st : S} (hk : Calm NoMem st0 st) (h4 : a.toNat % 4 = 0) (h0 : a.toNat ≠ 0)
    (hd : a.toNat < 0x40000000) : OkP (Init.rd c a st) (fun r => Calm NoMem st0 r.2) := by
  unfold Init.rd
  refine okP_bind (mmioRead_total h4 h0) ?_
  intro r hr
  exact okP_ok (calm_dev hk rfl rfl rfl hr hd)

theorem uart_base : (Init.UART c).base.toNat = 0x09000000 := rfl

/-- `UART.reg(off)`: `0x0900_0000 + off`. -/
theorem reg_total {off : UInt64} (h : off.toNat < 0x1000) :
    OkP (Init.Pl011.reg c (Init.UART c) off) (fun v => v.toNat = 0x09000000 + off.toNat) := by
  unfold Init.Pl011.reg
  refine okP_bind (okP_add (by rw [uart_base]; omega)) ?_
  intro v hv
  rw [uart_base] at hv
  exact okP_ok hv

/-- `s` with the devices `d`. -/
def devSet (s : S) (d : Rust.Dev) : S := { s with dev := d }

theorem devSet_self (s : S) : devSet s s.dev = s := rfl

/-- A store to the UART's register at `off`, from `s` with the devices
`d0`. (The states stay `devSet s d`: no nesting of updates.) -/
theorem uart_wr {β : Type} {off : UInt64} {v : UInt32} {st0 s : S} {d0 : Rust.Dev} {P : β → Prop}
    {k : UInt64 → Rust.Dev → Rust.Out β} (hk : Calm NoMem st0 (devSet s d0)) (h : off.toNat < 0x1000)
    (h4 : off.toNat % 4 = 0) (hc : ∀ a d, Calm NoMem st0 (devSet s d) → OkP (k a d) P) :
    OkP (Rust.bind (Init.Pl011.reg c (Init.UART c) off) (fun a => Rust.bind (Rust.mmioWrite32 d0 a v) (k a))) P := by
  refine okP_bind (reg_total h) ?_
  intro a ha
  refine okP_bind (mmioWrite_total (v := v) (by omega) (by omega)) ?_
  intro d hd
  exact hc a d (calm_dev hk (st' := devSet s d) rfl rfl rfl hd (show a.toNat < 0x40000000 by omega))

/-- **`UART.init(divisor)`** (`pl011.rs:48-68`) returns: the wait for
`BUSY` (at most a million reads of `FR`) and eight register writes, all
to the PL011 at `0x0900_0000`. -/
theorem pl011_init_total {d : UInt32 × UInt32} {st0 st : S} (hk : Calm NoMem st0 st) :
    OkP (Init.Pl011.init c (Init.UART c) d st) (fun r => Calm NoMem st0 r.2) := by
  unfold Init.Pl011.init
  refine okP_bind (forRange_total (I := fun s => Calm NoMem st0 s) (J := fun _ => False) (by decide) ?_ hk) ?_
  · intro i s _ hs
    refine okP_bind (reg_total (by decide)) ?_
    intro a ha
    refine okP_bind (mmioRead_total (by rw [ha]; try decide) (by rw [ha]; try decide)) ?_
    intro r hr
    have k2 : Calm NoMem st0 { s with dev := r.2 } := calm_dev hs rfl rfl rfl hr (show a.toNat < 0x40000000 by rw [ha]; decide)
    exact okP_ite (fun _ => okP_ok k2) (fun _ => okP_ok k2)
  · intro c0 hc0
    refine loopThen_total hc0 ?_ (fun x hx => hx.elim)
    intro s hs
    rw [← devSet_self s] at hs
    refine uart_wr hs (by decide) (by decide) ?_
    intro _ d1 h1
    refine uart_wr h1 (by decide) (by decide) ?_
    intro _ d2 h2
    refine uart_wr h2 (by decide) (by decide) ?_
    intro _ d3 h3
    refine uart_wr h3 (by decide) (by decide) ?_
    intro _ d4 h4
    refine uart_wr h4 (by decide) (by decide) ?_
    intro _ d5 h5
    refine uart_wr h5 (by decide) (by decide) ?_
    intro _ d6 h6
    refine uart_wr h6 (by decide) (by decide) ?_
    intro _ d7 h7
    refine uart_wr h7 (by decide) (by decide) ?_
    intro _ d8 h8
    exact okP_ok h8

theorem toU64_toNat (i : UInt32) : (UInt32.toUInt64 i).toNat = i.toNat := by
  unfold UInt32.toUInt64
  rw [UInt64.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := i.toNat_lt; show i.toNat < 2 ^ 64; have e : UInt32.size = 2 ^ 32 := rfl; omega)

/-- The `i`-th register of a bank of `u32` registers of the distributor at
`base` (`GICD + base + (i / 32) * 4`), for any `i : u32`. -/
theorem bank_total {β : Type} {base : UInt64} {i : UInt32} {P : β → Prop} {k : UInt64 → Rust.Out β}
    (hb : 0x08000000 ≤ base.toNat ∧ base.toNat < 0x10000000 ∧ base.toNat % 4 = 0)
    (hk : ∀ a : UInt64, a.toNat % 4 = 0 → a.toNat ≠ 0 → a.toNat < 0x40000000 → OkP (k a) P) :
    OkP (Rust.bind (Rust.mul c.ov ((UInt32.toUInt64 i) / (32 : UInt64)) (4 : UInt64)) (fun t =>
      Rust.bind (Rust.add c.ov base t) k)) P := by
  have hi := i.toNat_lt
  have e32 : UInt32.size = 2 ^ 32 := rfl
  have hd : ((UInt32.toUInt64 i) / (32 : UInt64)).toNat = i.toNat / 32 := by
    rw [UInt64.toNat_div, toU64_toNat]
    rfl
  refine okP_bind (okP_mul (by rw [hd]; show i.toNat / 32 * 4 < 2 ^ 64; omega)) ?_
  intro t ht
  rw [hd] at ht
  have h4 : (4 : UInt64).toNat = 4 := rfl
  rw [h4] at ht
  refine okP_bind (okP_add (by rw [ht]; omega)) ?_
  intro a ha
  rw [ht] at ha
  exact hk a (by omega) (by omega) (by omega)

/-- **`gic::init_distributor()`** (`gic.rs:51-59`) returns, whatever the
GIC answers for `GICD_TYPER`: `GICD_CTLR`, then `GICD_ICENABLER`/
`GICD_ICPENDR` of every bank of 32 shared interrupts the GIC reports, then
`GICD_CTLR` again; every access to the distributor at `0x0800_0000`. -/
theorem init_distributor_total {st0 st : S} (hk : Calm NoMem st0 st) :
    OkP (Init.init_distributor c st) (fun r => Calm NoMem st0 r.2) := by
  unfold Init.init_distributor
  refine okP_bind (okP_add (by decide)) ?_
  intro a ha
  have ha' : a.toNat = 0x08000000 := ha
  refine okP_bind (wr_total hk (by rw [ha']; try decide) (by rw [ha']; try decide) (by rw [ha']; try decide)) ?_
  intro r1 h1
  refine okP_bind (okP_add (by decide)) ?_
  intro a2 ha2
  have ha2' : a2.toNat = 0x08000004 := ha2
  refine okP_bind (rd_total h1 (by rw [ha2']; try decide) (by rw [ha2']; try decide) (by rw [ha2']; try decide)) ?_
  intro r2 h2
  have hand : (r2.1 &&& (31 : UInt32)).toNat < 32 := by
    rw [UInt32.toNat_and]
    show r2.1.toNat &&& (2 ^ 5 - 1) < 32
    rw [land_mod]
    exact Nat.mod_lt _ (by decide)
  have e1 : (1 : UInt32).toNat = 1 := rfl
  refine okP_bind (okP_add32 (by rw [e1]; omega)) ?_
  intro t4 ht4
  rw [e1] at ht4
  have e32 : (32 : UInt32).toNat = 32 := rfl
  refine okP_bind (okP_mul32 (by rw [ht4, e32]; omega)) ?_
  intro lines _
  refine okP_bind (forRangeStep32_total (I := fun s => Calm NoMem st0 s) (J := fun _ => False) ?_ h2) ?_
  · intro i s hs
    refine okP_bind (okP_add (by decide)) ?_
    intro a6 ha6
    have ha6' : a6.toNat = 0x08000180 := ha6
    refine bank_total (by rw [ha6']; try decide) ?_
    intro a8 h84 h80 h8d
    refine okP_bind (wr_total hs h84 h80 h8d) ?_
    intro r9 h9
    refine okP_bind (okP_add (by decide)) ?_
    intro a10 ha10
    have ha10' : a10.toNat = 0x08000280 := ha10
    refine bank_total (by rw [ha10']; try decide) ?_
    intro a12 h124 h120 h12d
    refine okP_bind (wr_total h9 h124 h120 h12d) ?_
    · intro r13 h13
      exact okP_ok h13
  · intro c0 hc0
    refine loopThen_total hc0 ?_ (fun x hx => hx.elim)
    intro s hs
    refine okP_bind (okP_add (by decide)) ?_
    intro a14 ha14
    have ha14' : a14.toNat = 0x08000000 := ha14
    refine okP_bind (wr_total hs (by rw [ha14']; try decide) (by rw [ha14']; try decide) (by rw [ha14']; try decide)) ?_
    intro r15 h15
    exact okP_ok h15

/-- **`gic::init_cpu()`** (`gic.rs:73-82`) returns: the priorities of the
banked SGIs and PPIs, the timer PPI and the SGIs enabled, then the CPU
interface's `PMR`, `BPR` and `CTLR` (at `0x0801_0000`). -/
theorem init_cpu_total {st0 st : S} (hk : Calm NoMem st0 st) :
    OkP (Init.init_cpu c st) (fun r => Calm NoMem st0 r.2) := by
  unfold Init.init_cpu
  refine okP_bind (forRange_total (I := fun s => Calm NoMem st0 s) (J := fun _ => False) (by decide) ?_ hk) ?_
  · intro i s hi hs
    have hi8 : i.toNat < 8 := hi
    refine okP_bind (okP_add (by decide)) ?_
    intro a ha
    have ha' : a.toNat = 0x08000400 := ha
    have e4 : (4 : UInt64).toNat = 4 := rfl
    refine okP_bind (okP_mul (by rw [e4]; omega)) ?_
    intro t1 ht1
    rw [e4] at ht1
    refine okP_bind (okP_add (by rw [ha', ht1]; omega)) ?_
    intro a2 ha2
    rw [ha', ht1] at ha2
    refine okP_bind (wr_total hs (by omega) (by omega) (by omega)) ?_
    intro r3 h3
    exact okP_ok h3
  · intro c0 hc0
    refine loopThen_total hc0 ?_ (fun x hx => hx.elim)
    intro s hs
    refine okP_bind (okP_add (by decide)) ?_
    intro a4 ha4
    have ha4' : a4.toNat = 0x08000100 := ha4
    refine okP_bind (okP_shl32 (by decide)) ?_
    intro t5 _
    refine okP_bind (wr_total hs (by rw [ha4']; try decide) (by rw [ha4']; try decide) (by rw [ha4']; try decide)) ?_
    intro r6 h6
    refine okP_bind (okP_add (by decide)) ?_
    intro a7 ha7
    have ha7' : a7.toNat = 0x08010004 := ha7
    refine okP_bind (wr_total h6 (by rw [ha7']; try decide) (by rw [ha7']; try decide) (by rw [ha7']; try decide)) ?_
    intro r8 h8
    refine okP_bind (okP_add (by decide)) ?_
    intro a9 ha9
    have ha9' : a9.toNat = 0x08010008 := ha9
    refine okP_bind (wr_total h8 (by rw [ha9']; try decide) (by rw [ha9']; try decide) (by rw [ha9']; try decide)) ?_
    intro r10 h10
    refine okP_bind (okP_add (by decide)) ?_
    intro a11 ha11
    have ha11' : a11.toNat = 0x08010000 := ha11
    refine okP_bind (wr_total h10 (by rw [ha11']; try decide) (by rw [ha11']; try decide) (by rw [ha11']; try decide)) ?_
    intro r12 h12
    exact okP_ok h12

/-- `platform::early_init(boot_el)` (`virt.rs:88-92`): the PSCI conduit
(`USE_SMC`, `psci.rs:15-17`) and the UART. -/
theorem early_init_total {b : UInt8} {st0 st : S} (hk : Calm NoMem st0 st) :
    OkP (Init.early_init c b st) (fun r => Calm NoMem st0 r.2) := by
  unfold Init.early_init Init.set_conduit_from_boot_el
  rw [Rust.bind_ok]
  exact okP_bind (pl011_init_total (calm_upd hk rfl rfl rfl rfl)) (fun r h => okP_ok h)

theorem irq_init_global_total {st0 st : S} (hk : Calm NoMem st0 st) :
    OkP (Init.irq_init_global c st) (fun r => Calm NoMem st0 r.2) := by
  unfold Init.irq_init_global
  exact okP_bind (init_distributor_total hk) (fun r h => okP_ok h)

theorem irq_init_cpu_total {n : UInt64} {st0 st : S} (hk : Calm NoMem st0 st) :
    OkP (Init.irq_init_cpu c n st) (fun r => Calm NoMem st0 r.2) := by
  unfold Init.irq_init_cpu
  exact okP_bind (init_cpu_total hk) (fun r h => okP_ok h)

/-- `percpu::init_this_cpu(0)` (`percpu.rs:87-91`): `msr tpidr_el1` of
`PERCPU[0]`'s address, nothing else. -/
theorem init_this_cpu_total {st0 st : S} (hc : 0 < c.MAX_CPUS.toNat) (hk : Calm NoMem st0 st) :
    OkP (Init.init_this_cpu c 0 st) (fun r => Calm NoMem st0 r.2 ∧ r.2.asm = st.asm ++ [.msrTpidr (c.PERCPU 0)]) := by
  unfold Init.init_this_cpu
  refine okP_bind (okP_index hc) ?_
  intro p hp
  rw [hp]
  refine okP_ok ⟨calm_trans hk ⟨⟨⟨[.msrTpidr (c.PERCPU 0)], rfl, ⟨True.intro, True.intro⟩⟩, fun _ _ => rfl,
    ⟨[], (List.append_nil _).symm, True.intro⟩⟩, rfl⟩, rfl⟩

end

/-! ## `frame::init` returns -/

theorem nextMultipleOf_ok {ov : Rust.Overflow} {a b : UInt64} (hb : 0 < b.toNat) (hab : a.toNat + b.toNat < 2 ^ 64) :
    ∃ r, Rust.nextMultipleOf ov a b = .ok r := by
  unfold Rust.nextMultipleOf
  rw [if_neg (show ¬b.toNat = 0 by omega)]
  by_cases hm : a.toNat % b.toNat = 0
  · rw [if_pos hm]
    exact ⟨a, rfl⟩
  · rw [if_neg hm]
    have hR := Nat.mod_lt a.toNat hb
    have hq : (UInt64.ofNat (a.toNat % b.toNat)).toNat = a.toNat % b.toNat := by
      rw [UInt64.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := b.toNat_lt; show _ < 2 ^ 64; omega)
    have hs : (b - UInt64.ofNat (a.toNat % b.toNat)).toNat = b.toNat - a.toNat % b.toNat := by
      rw [Frame.u64_sub (by rw [hq]; omega), hq]
    exact ⟨_, Rust.add_ok ov (by rw [hs]; show _ < 2 ^ 64; omega)⟩

/-- **`frame::init()` returns** for a kernel image and code ending below
`2^48` (`kernel_region().1`, `kernel_text().1`), and writes no memory. -/
theorem frame_init_ok {fc : Frame.Ctx} (hc : Frame.CtxOk fc) {kr kt : UInt64 × UInt64} {re : UInt64}
    (hk : kr.2.toNat < 2 ^ 48) (ht : kt.2.toNat < 2 ^ 48) (fs : Frame.St) :
    ∃ fs', Frame.init fc kr kt re fs = .ok ((), fs') ∧ fs'.mem = fs.mem := by
  have hlt := hc.lt
  have hle := hc.le
  have e21 : ((1 : UInt64) <<< (21 : UInt64)).toNat = 2 ^ 21 := by decide
  obtain ⟨t, h1⟩ := nextMultipleOf_ok (ov := fc.ov) (a := kt.2) (b := (1 : UInt64) <<< (21 : UInt64))
    (by rw [e21]; decide) (by rw [e21]; omega)
  have ht1 := Frame.nextMultipleOf_spec h1 (by rw [e21]; decide) (by rw [e21]; omega)
  rw [e21] at ht1
  have hm1 := Frame.max_spec kr.2 fc.RAM_START
  have hm2 := Frame.max_spec (Rust.max kr.2 fc.RAM_START) t
  obtain ⟨start, h2⟩ := nextMultipleOf_ok (ov := fc.ov) (a := Rust.max (Rust.max kr.2 fc.RAM_START) t)
    (b := Frame.FRAME_SIZE fc) (by rw [Frame.frame_size]; decide) (by rw [Frame.frame_size]; omega)
  have hs := Frame.nextMultipleOf_spec h2 (by rw [Frame.frame_size]; decide) (by rw [Frame.frame_size]; omega)
  rw [Frame.frame_size] at hs
  unfold Frame.init
  rw [h1, Rust.bind_ok, h2, Rust.bind_ok, Rust.sub_ok fc.ov (show (1 : UInt64).toNat ≤ (Frame.FRAME_SIZE fc).toNat by
    rw [Frame.frame_size]; decide), Rust.bind_ok]
  have hm3 := Frame.max_spec (Rust.min re fc.RAM_END &&& ~~~(Frame.FRAME_SIZE fc - 1)) start
  rw [Rust.sub_ok fc.ov hm3.2.1, Rust.bind_ok]
  unfold Rust.div
  rw [if_neg (by rw [Frame.frame_size]; decide), Rust.bind_ok]
  exact ⟨_, rfl, rfl⟩

/-! ## `boot_primary` -/

/-- The heap region `__heap_start..__heap_end` of the pinned ELF
(`qemu_virt.ld:50-52`: 64 MiB after the boot stacks). -/
def InHeap (x : Nat) : Prop := 0x40171000 ≤ x ∧ x < 0x44171000

/-- The link-time and board facts the boot path depends on: the pinned
ELF's symbols, which `kernel_region()` and `kernel_text()` return
(`boot.rs:309-316`: `__kernel_start`, `__kernel_end`, `__text_end`), what
`ram_end()` returns on `virt` (`virt.rs:47-49`: `RAM_END`), the board's
constants (`Frame.Ctx.virt`) and `MAX_CPUS` (`platform/mod.rs:43`).
`arm64/tests/extract.rs` checks the symbols against the ELF. -/
structure Link (c : Init.Ctx) (kr kt : UInt64 × UInt64) (re : UInt64) : Prop where
  cpus : c.MAX_CPUS.toNat = 4
  frame : c.frame = Frame.Ctx.virt c.ov
  kstart : kr.1.toNat = 0x40080000
  kend : kr.2.toNat = 0x44171000
  tstart : kt.1.toNat = 0x40080000
  tend : kt.2.toNat = 0x400ab000
  ram : re = (Frame.Ctx.virt c.ov).RAM_END

theorem link_frame_ok {c : Init.Ctx} {kr kt : UInt64 × UInt64} {re : UInt64} (hl : Link c kr kt re) :
    Frame.CtxOk c.frame := by
  rw [hl.frame]
  exact Frame.virt_ok c.ov

theorem bind_ret {α β : Type} (x : Rust.Out (α × β)) : Rust.bind x (fun t => .ok (t.1, t.2)) = x := by
  cases x with
  | ok a => rfl
  | panic => rfl
  | ub => rfl

theorem noMem_inHeap : ∀ x, NoMem x → InHeap x := fun _ h => h.elim

/-- **pt-os's Rust boot path returns and does what `rel_boot` needs.**
For every device input and every state it starts from, the code of
`boot_primary` before its call of `kernel_main` returns (no panic, no
undefined behaviour, both overflow modes), given that the calls it makes
into untranslated code do (`Calls`). So `boot_primary` is `kernel_main`
run on a state `st1` that does not depend on `kernel_main`, and:

* from `st` to `st1` the code logs no TTBR0 write (it logs `msr
  tpidr_el1` of `PERCPU[0]`, and what the untranslated calls log), writes
  memory only in the heap region (the heap's `init`), and accesses devices
  only below RAM (the PL011 at `0x0900_0000`, the GIC at `0x0800_0000`
  and `0x0801_0000`);
* the frame allocator's state is what one call of `frame::init` with
  `kernel_region()`, `kernel_text()` and `ram_end()` leaves (it writes the
  whole `Pool`, so whatever it held before does not matter). -/
theorem boot_primary_spec {c : Init.Ctx} {kr kt : UInt64 × UInt64} {re : UInt64} (hl : Link c kr kt re)
    {pcb : UInt8 → S → Rust.Out (Unit × S)} {hi pbi : S → Rust.Out (Unit × S)} {iit : UInt64 → S → Rust.Out (Unit × S)}
    (hpcb : ∀ b, Calls NoMem (pcb b)) (hhi : Calls InHeap hi) (hpbi : Calls NoMem pbi) (hiit : ∀ p, Calls NoMem (iit p))
    (be : UInt64) (st : S) :
    ∃ st1, (∀ km, Init.boot_primary c pcb hi pbi iit km kr kt re be st = km st1) ∧ Kept InHeap st st1 ∧
      ∃ fs fs', Frame.init c.frame kr kt re fs = .ok ((), fs') ∧ st1.POOL = fs'.POOL := by
  have hc : 0 < c.MAX_CPUS.toNat := by rw [hl.cpus]; decide
  obtain ⟨r1, e1, k1, _⟩ := init_this_cpu_total hc (calm_upd (calm_refl NoMem st)
    (st' := { st with BOOT_EL := Rust.u64ToU8 be }) rfl rfl rfl rfl)
  obtain ⟨r2, e2, k2⟩ := early_init_total (c := c) (b := Rust.u64ToU8 be) k1
  obtain ⟨r3, e3, k3⟩ := hpcb (Rust.u64ToU8 be) r2.2
  obtain ⟨r4, e4, k4⟩ := hhi r3.2
  have hk : kr.2.toNat < 2 ^ 48 := by rw [hl.kend]; decide
  have ht : kt.2.toNat < 2 ^ 48 := by rw [hl.tend]; decide
  obtain ⟨fs', e5, hm5⟩ := frame_init_ok (link_frame_ok hl) (re := re) hk ht { POOL := r4.2.POOL, mem := r4.2.mem }
  obtain ⟨r6, e6, k6⟩ := hpbi { r4.2 with POOL := fs'.POOL, mem := fs'.mem }
  obtain ⟨r7, e7, k7⟩ := irq_init_global_total (c := c) k6
  obtain ⟨r8, e8, k8⟩ := irq_init_cpu_total (c := c) (n := 0) k7
  obtain ⟨r10, e10, k10⟩ := hiit (c.PERCPU (0 : UInt64).toNat) r8.2
  have kA : Kept InHeap st r4.2 := kept_trans (calm_mono (calm_trans k2 k3) noMem_inHeap).1 k4.1
  have kB : Kept InHeap r4.2 { r4.2 with POOL := fs'.POOL, mem := fs'.mem } :=
    ⟨⟨[], (List.append_nil _).symm, True.intro⟩, fun x _ => by show fs'.mem x = r4.2.mem x; rw [hm5], ⟨[], (List.append_nil _).symm, True.intro⟩⟩
  have kC := calm_mono (calm_upd (calm_trans k8 k10)
    (st' := { r10.2 with PerCpu_online := Rust.Field.set r10.2.PerCpu_online (c.PERCPU (0 : UInt64).toNat) true }) rfl rfl rfl rfl)
    noMem_inHeap
  refine ⟨{ r10.2 with PerCpu_online := Rust.Field.set r10.2.PerCpu_online (c.PERCPU (0 : UInt64).toNat) true }, fun km => ?_,
    kept_trans (kept_trans kA kB) kC.1, ⟨_, fs', e5, kC.2⟩⟩
  unfold Init.boot_primary
  rw [e1, Rust.bind_ok, e2, Rust.bind_ok, e3, Rust.bind_ok, e4, Rust.bind_ok, e5, Rust.bind_ok, e6, Rust.bind_ok, e7,
    Rust.bind_ok, e8, Rust.bind_ok, Rust.index_ok _ hc, Rust.bind_ok, e10, Rust.bind_ok, Rust.bind_ok]
  exact bind_ret _

end PtOs.InitRust

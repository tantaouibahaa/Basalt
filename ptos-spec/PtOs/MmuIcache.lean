/-!
# `sync_icache` is a no-op of the model that returns

`sync_icache` (`src/arch/mmu.rs:253-266`) cleans the data cache line by
line over `start..start + len` (`dc cvau`) and then invalidates the
instruction caches (`ic ialluis`). The model has no caches
(`ptos-spec/ASSUMPTIONS.md`, hardware assumption 3), so these
instructions, like the barriers, do nothing in it (`Rust.Arm.Insn.exec`).
`sync_icache_ok` proves that the loop terminates and nothing panics when
`start + len` is at least `2^17` (the largest line `CTR_EL0` can give)
below `2^64`, and that the call only appends such instructions to the log.
(Above that bound `start + len` or `a += line` overflow: a panic in
debug builds, and in release builds a loop that may not end.)
-/

import PtOs.MmuAsid

namespace PtOs.Mmu

/-- Instructions without effect on the model's state. -/
def NoEffect (l : List Rust.Arm.Insn) : Prop := ∀ s, Rust.Arm.run l s = s

theorem noEffect_append {l1 l2 : List Rust.Arm.Insn} (h1 : NoEffect l1) (h2 : NoEffect l2) : NoEffect (l1 ++ l2) := by
  intro s
  rw [Rust.Arm.run_append, h1, h2]

theorem noEffect_nil : NoEffect [] := fun _ => rfl

/-- What the loop body may do, for a `loopDec` that returns `brk`. -/
def StepOk {σ ρ : Type} (m : σ → Nat) (P Q : σ → Prop) (s : σ) (c : Rust.Ctl σ ρ) : Prop :=
  match c with
  | .next s' => P s' ∧ m s' < m s
  | .brk s' => Q s'
  | .ret _ => False

theorem loopN_brk {σ ρ : Type} (m : σ → Nat) (P Q : σ → Prop) (body : σ → Rust.Out (Rust.Ctl σ ρ))
    (hstep : ∀ s, P s → ∃ c, body s = .ok c ∧ StepOk m P Q s c) :
    ∀ (n : Nat) (s : σ), m s < n → P s → ∃ s', Rust.loopN m n s body = .ok (.brk s') ∧ Q s' := by
  intro n
  induction n with
  | zero =>
    intro s hm _
    exact absurd hm (by omega)
  | succ n ih =>
    intro s hm hP
    obtain ⟨c, hc, hcs⟩ := hstep s hP
    unfold Rust.loopN
    rw [hc, Rust.bind_ok]
    cases c with
    | next s' =>
      obtain ⟨hP', hlt⟩ := hcs
      show ∃ s'', (if m s' < m s then Rust.loopN m n s' body else .ub) = .ok (.brk s'') ∧ Q s''
      rw [if_pos hlt]
      exact ih s' (by omega) hP'
    | brk s' => exact ⟨s', rfl, hcs⟩
    | ret r => exact hcs.elim

/-- A `loop` with measure `m` whose body keeps `P`, decreases `m` and
leaves with `brk` into `Q`, followed by `k`. -/
theorem loopDec_bind {σ ρ β : Type} (m : σ → Nat) (P Q : σ → Prop) {body : σ → Rust.Out (Rust.Ctl σ ρ)} {s : σ}
    {k : Rust.Ctl σ ρ → Rust.Out β} {R : β → Prop}
    (hstep : ∀ s, P s → ∃ c, body s = .ok c ∧ StepOk m P Q s c) (hP : P s)
    (hk : ∀ s', Q s' → ∃ b, k (.brk s') = .ok b ∧ R b) :
    ∃ b, Rust.bind (Rust.loopDec m s body) k = .ok b ∧ R b := by
  obtain ⟨s', hl, hQ⟩ := loopN_brk m P Q body hstep (m s + 1) s (by omega) hP
  have hl' : Rust.loopDec m s body = .ok (.brk s') := hl
  rw [hl', Rust.bind_ok]
  exact hk s' hQ

theorem ok_bind_and {α β : Type} {x : Rust.Out α} {a : α} {f : α → Rust.Out β} {R : β → Prop} (hx : x = .ok a)
    (hf : ∃ b, f a = .ok b ∧ R b) : ∃ b, Rust.bind x f = .ok b ∧ R b := by
  rw [hx, Rust.bind_ok]
  exact hf

theorem ite_pos_and {β : Type} {c : Bool} {x y : Rust.Out β} {R : β → Prop} (hc : c = true)
    (hx : ∃ b, x = .ok b ∧ R b) : ∃ b, (if c = true then x else y) = .ok b ∧ R b := by
  rw [if_pos hc]
  exact hx

theorem ite_neg_and {β : Type} {c : Bool} {x y : Rust.Out β} {R : β → Prop} (hc : ¬c = true)
    (hy : ∃ b, y = .ok b ∧ R b) : ∃ b, (if c = true then x else y) = .ok b ∧ R b := by
  rw [if_neg hc]
  exact hy

/-- The loop's measure as the translation writes it (`mmu.rs:259`, the
unit's `LoopHint`). -/
def icacheM (ov : Rust.Overflow) (start len a : UInt64) : Nat :=
  Rust.measureOf (Rust.bind (Rust.add ov start len) (fun t_2 =>
    Rust.bind (Rust.add ov start len) (fun t_3 =>
    Rust.bind (Rust.sub ov t_2 (Rust.min a t_3)) (fun t_4 =>
    .ok t_4))))

theorem icacheM_val (ov : Rust.Overflow) {start len : UInt64} (a : UInt64) (hS : start.toNat + len.toNat < UInt64.size) :
    icacheM ov start len a = (start + len).toNat - (Rust.min a (start + len)).toNat := by
  unfold icacheM
  have hm := (Frame.min_spec a (start + len)).2
  rw [Rust.add_ok ov hS, Rust.bind_ok, Rust.bind_ok, Rust.sub_ok ov hm, Rust.bind_ok]
  show (start + len - Rust.min a (start + len)).toNat = _
  exact Frame.u64_sub hm

theorem min_toNat (a b : UInt64) : (Rust.min a b).toNat = if a.toNat ≤ b.toNat then a.toNat else b.toNat := by
  unfold Rust.min
  by_cases h : a.toNat ≤ b.toNat
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- `4 << ((CTR_EL0 >> 16) & 0xf)` (`mmu.rs:257`): the line size. -/
theorem line_toNat (x : UInt64) : ((4 : UInt64) <<< ((x >>> (16 : UInt64)) &&& (15 : UInt64))).toNat =
    4 * 2 ^ ((x >>> (16 : UInt64)) &&& (15 : UInt64)).toNat ∧ ((x >>> (16 : UInt64)) &&& (15 : UInt64)).toNat < 16 := by
  have hk : ((x >>> (16 : UInt64)) &&& (15 : UInt64)).toNat < 16 := by
    show (x >>> (16 : UInt64)).toNat &&& 15 < 16
    have e : (15 : Nat) = 2 ^ 4 - 1 := rfl
    rw [e, PtOs.MmuBits.land_mod]
    exact Nat.mod_lt _ (by decide)
  refine ⟨?_, hk⟩
  have e4 : (4 : UInt64).toNat = 4 := by rfl
  have hk64 : ((x >>> (16 : UInt64)) &&& (15 : UInt64)).toNat < 64 := by omega
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk64, Nat.shiftLeft_eq, e4, Nat.mul_comm]
  apply Nat.mod_eq_of_lt
  have hp : 2 ^ ((x >>> (16 : UInt64)) &&& (15 : UInt64)).toNat < 2 ^ 16 := Nat.pow_lt_pow_right hk
  show _ < 2 ^ 64
  omega

/-- `sync_icache` returns, having appended to the log only instructions
that do nothing in the model, if `start + len + 2^17 < 2^64`. -/
theorem sync_icache_ok (c : Ctx) (start len : UInt64) (st : St) (hb : start.toNat + len.toNat + 2 ^ 17 < 2 ^ 64) :
    ∃ b, sync_icache c start len st = .ok b ∧ ∃ ins, b = ((), { st with asm := st.asm ++ ins }) ∧ NoEffect ins := by
  obtain ⟨hline, hk⟩ := line_toNat c.CTR_EL0
  have e16 : (2 : Nat) ^ 16 = 65536 := rfl
  have e17 : (2 : Nat) ^ 17 = 131072 := rfl
  have esz : UInt64.size = 2 ^ 64 := rfl
  have hk64 : ((c.CTR_EL0 >>> (16 : UInt64)) &&& (15 : UInt64)).toNat < 64 := by omega
  have hp : 2 ^ ((c.CTR_EL0 >>> (16 : UInt64)) &&& (15 : UInt64)).toNat ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega)
  have e15 : (2 : Nat) ^ 15 = 32768 := rfl
  have hp1 : 1 ≤ 2 ^ ((c.CTR_EL0 >>> (16 : UInt64)) &&& (15 : UInt64)).toNat := Nat.one_le_two_pow _
  have hS : start.toNat + len.toNat < UInt64.size := by
    show _ < 2 ^ 64
    omega
  have hSv : (start + len).toNat = start.toNat + len.toNat := Frame.u64_add hS
  unfold sync_icache
  have hshl : Rust.shl c.ov (4 : UInt64) ((c.CTR_EL0 >>> (16 : UInt64)) &&& (15 : UInt64)) =
      .ok ((4 : UInt64) <<< ((c.CTR_EL0 >>> (16 : UInt64)) &&& (15 : UInt64))) := if_pos hk64
  refine ok_bind_and hshl ?_
  have h1 : (1 : UInt64).toNat ≤ ((4 : UInt64) <<< ((c.CTR_EL0 >>> (16 : UInt64)) &&& (15 : UInt64))).toNat := by
    rw [hline]
    show 1 ≤ _
    omega
  refine ok_bind_and (Rust.sub_ok c.ov h1) ?_
  refine loopDec_bind _ (fun (x : UInt64 × St) => ∃ l, x.2 = { st with asm := st.asm ++ l } ∧ NoEffect l)
    (fun (x : UInt64 × St) => ∃ l, x.2 = { st with asm := st.asm ++ l } ∧ NoEffect l) (fun x hx => ?_)
    ⟨[], by show st = { st with asm := st.asm ++ [] }; rw [List.append_nil], noEffect_nil⟩ (fun x hx => ?_)
  · obtain ⟨l, hx2, hl⟩ := hx
    refine ok_bind_and (Rust.add_ok c.ov hS) ?_
    by_cases ha : x.1 < start + len
    · refine ite_pos_and (decide_eq_true ha) ?_
      have ha' : x.1.toNat < start.toNat + len.toNat := by
        have := (show x.1.toNat < (start + len).toNat from ha)
        omega
      have hadd : x.1.toNat + ((4 : UInt64) <<< ((c.CTR_EL0 >>> (16 : UInt64)) &&& (15 : UInt64))).toNat < UInt64.size := by
        rw [hline]
        show _ < 2 ^ 64
        omega
      refine ok_bind_and (Rust.add_ok c.ov hadd) ⟨_, rfl, ⟨l ++ [Rust.Arm.Insn.dcCvau x.1], ?_, noEffect_append hl (fun _ => rfl)⟩, ?_⟩
      · show { x.2 with asm := x.2.asm ++ [Rust.Arm.Insn.dcCvau x.1] } = _
        rw [hx2]
        show { st with asm := (st.asm ++ l) ++ [Rust.Arm.Insn.dcCvau x.1] } = _
        rw [List.append_assoc]
      · show icacheM c.ov start len (x.1 + (4 : UInt64) <<< ((c.CTR_EL0 >>> (16 : UInt64)) &&& (15 : UInt64))) <
          icacheM c.ov start len x.1
        rw [icacheM_val c.ov _ hS, icacheM_val c.ov _ hS, min_toNat, min_toNat]
        have hA := Frame.u64_add hadd
        have hx1 : x.1.toNat ≤ (start + len).toNat := by omega
        rw [if_pos hx1]
        by_cases e1 : (x.1 + (4 : UInt64) <<< ((c.CTR_EL0 >>> (16 : UInt64)) &&& (15 : UInt64))).toNat ≤ (start + len).toNat
        · rw [if_pos e1]
          omega
        · rw [if_neg e1]
          omega
    · exact ite_neg_and (fun e => ha (of_decide_eq_true e)) ⟨_, rfl, l, hx2, hl⟩
  · obtain ⟨l, hx2, hl⟩ := hx
    refine ⟨_, rfl, l ++ [Rust.Arm.Insn.dsbIsh, Rust.Arm.Insn.icIalluis, Rust.Arm.Insn.dsbIsh, Rust.Arm.Insn.isb], ?_,
      noEffect_append hl (fun _ => rfl)⟩
    show ((), { x.2 with asm := x.2.asm ++ _ }) = _
    rw [hx2]
    show ((), { st with asm := (st.asm ++ l) ++ _ }) = _
    rw [List.append_assoc]

end PtOs.Mmu

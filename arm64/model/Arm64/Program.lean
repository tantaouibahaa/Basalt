/-!
# Programs in memory and multi-step execution

* `codeAt mem addr ws`: the little-endian words `ws` are at `addr`,
  `addr + 4`, … in (physical) memory;
* `run n s`: `n` steps of the model's `step`, stopping at the first
  exception (whose result is returned as is);
* Hoare triples over `run` (`Triple P n Q`: from any state satisfying
  `P`, `n` steps complete without an exception in a state satisfying `Q`),
  with sequencing, consequence and the one-step rule.

`run` is structural in `n`, so on a concrete state `decide` evaluates it.
-/

import Arm64.Exec

namespace Arm64

/-- The instruction words `ws` are stored little-endian from `addr` on. -/
def codeAt (mem : BitVec 64 → BitVec 8) (addr : BitVec 64) : List (BitVec 32) → Prop
  | [] => True
  | w :: ws => readLE mem addr 4 = w.toNat ∧ codeAt mem (addr + 4) ws

/-- `n` steps of `step`; an exception ends the run. -/
def run : Nat → State → StepResult
  | 0, s => .normal s
  | n + 1, s =>
    match step s with
    | .normal s' => run n s'
    | .exception e s' => .exception e s'

theorem run_zero (s : State) : run 0 s = .normal s := rfl

theorem run_succ_of_step {s s' : State} (n : Nat) (h : step s = .normal s') : run (n + 1) s = run n s' := by
  show (match step s with
    | .normal s' => run n s'
    | .exception e s' => .exception e s') = run n s'
  rw [h]

theorem run_add (m n : Nat) (s : State) :
    run (m + n) s = match run m s with
      | .normal s' => run n s'
      | .exception e s' => .exception e s' := by
  induction m generalizing s with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    rw [Nat.succ_add]
    show (match step s with
      | .normal s' => run (m + n) s'
      | .exception e s' => .exception e s') = (match (match step s with
        | .normal s' => run m s'
        | .exception e s' => .exception e s') with
        | .normal s' => run n s'
        | .exception e s' => .exception e s')
    cases step s with
    | normal s1 => exact ih s1
    | exception e s1 => rfl

/-! ## Hoare triples -/

/-- From every state satisfying `P`, `n` steps run without an exception
and end in a state satisfying `Q`. -/
def Triple (P : State → Prop) (n : Nat) (Q : State → Prop) : Prop :=
  ∀ s, P s → ∃ s', run n s = .normal s' ∧ Q s'

theorem Triple.step {P Q : State → Prop} (h : ∀ s, P s → ∃ s', step s = .normal s' ∧ Q s') : Triple P 1 Q := by
  intro s hs
  obtain ⟨s', h1, h2⟩ := h s hs
  exact ⟨s', (run_succ_of_step 0 h1).trans rfl, h2⟩

theorem Triple.seq {P Q R : State → Prop} {m n : Nat} (h1 : Triple P m Q) (h2 : Triple Q n R) : Triple P (m + n) R := by
  intro s hs
  obtain ⟨s1, r1, q1⟩ := h1 s hs
  obtain ⟨s2, r2, q2⟩ := h2 s1 q1
  refine ⟨s2, ?_, q2⟩
  rw [run_add, r1]
  exact r2

theorem Triple.conseq {P P' Q Q' : State → Prop} {n : Nat} (hp : ∀ s, P' s → P s) (hq : ∀ s, Q s → Q' s)
    (h : Triple P n Q) : Triple P' n Q' := by
  intro s hs
  obtain ⟨s', r, q⟩ := h s (hp s hs)
  exact ⟨s', r, hq s' q⟩

end Arm64

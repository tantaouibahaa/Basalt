/-!
# The system call layer and the process lifecycle

`SyscallDispatch.lean` proves that every run of `dispatch` that returns is a
run of accepted `Steps` keeping `Mmu.Rel` (`dispatch_done`), from `Pre` and
with the calling process's object referenced twice besides (`hself`) and
the process table's keys distinct (`hkeys`). To show that those hold in
every reachable state of pt-os (`PtOs/Lifecycle.lean`), a run of
`dispatch` must also say what it does to the process table, the strong
counts and the memory maps of the process objects. This file proves it:

* `LifeW p st st' new`: from `st` to `st'` the table's keys stay distinct,
  every object's strong count changes as its entries in the table do
  (`cnt`: one more for the new process `new`, whose object was free),
  only entries of objects without a memory map leave the table (`gone`),
  and every memory map but the caller's and the new one is unchanged or
  dropped with its object's last reference (`mm`); the caller keeps one;
  referenced objects keep their pids (`pid`), every entry was there or is
  the new process's at its pid (`tab`), and the new process is in the
  table with a memory map (`newin`).
* `FrP`: the walks of `sys_kill`, `sys_setfg` and `sys_procinfo` (they take
  references with `find`/`list` and drop them again: the counts come back).
* **`dispatch_life`** (end of the file): every run of `dispatch` that
  returns, from `Pre` (which now carries the free list), is a run of
  accepted `Steps` to a state where the calling process's invariants hold
  again (`Post`: `Mmu.Rel`, the free list, so `Mmu.RelF`; `TtbrQ`; `Objs`)
  and `LifeW` holds.
-/

import PtOs.SyscallDispatch


namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-! ## What a system call does to the process objects -/

/-- What a run of a system call of object `p` does to the process table,
the strong counts and the memory maps (`new`: the object of the process it
made, whose thread holds one reference). -/
structure LifeW (p : UInt64) (st st' : Mm.St) (new : Option UInt64) : Prop where
  keys : KeysNodup st.TABLE → KeysNodup st'.TABLE
  cnt : ∀ a, st'.Process_strong a + occ a (Rust.mapValues st.TABLE) =
    st.Process_strong a + occ a (Rust.mapValues st'.TABLE) + (if new = .some a then 1 else 0)
  gone : ∀ a, occ a (Rust.mapValues st'.TABLE) < occ a (Rust.mapValues st.TABLE) → st.Process_mm a = .none
  fresh : ∀ a, new = .some a → st.Process_strong a = 0
  mm : ∀ a, a ≠ p → new ≠ .some a → st'.Process_mm a = st.Process_mm a ∨
    (st'.Process_mm a = .none ∧ st'.Process_strong a = 0)
  self : (∃ m, st.Process_mm p = .some m) → ∃ m, st'.Process_mm p = .some m
  /-- A referenced object keeps its pid. -/
  pid : ∀ a, st.Process_strong a ≠ 0 → st'.Process_pid a = st.Process_pid a
  /-- An entry of the table was there, or is the new process's at its pid. -/
  tab : KeysNodup st.TABLE → ∀ k a, Rust.mapGet k st'.TABLE = .some a →
    Rust.mapGet k st.TABLE = .some a ∨ (new = .some a ∧ st'.Process_pid a = k)
  /-- The new process is in the table, with a memory map. -/
  newin : ∀ a, new = .some a → 1 ≤ occ a (Rust.mapValues st'.TABLE) ∧ ∃ m, st'.Process_mm a = .some m

/-- A run that leaves the table, the counts and the memory maps alone. -/
theorem lifeW_same {p : UInt64} {st st' : Mm.St} (ht : st'.TABLE = st.TABLE) (hs : st'.Process_strong = st.Process_strong)
    (hm : st'.Process_mm = st.Process_mm) (hp : st'.Process_pid = st.Process_pid) : LifeW p st st' .none := by
  refine ⟨fun h => by rw [ht]; exact h, fun a => ?_, fun a h => ?_, fun a h => by cases h, fun a _ _ => Or.inl (by rw [hm]),
    fun h => by rw [hm]; exact h, fun a _ => by rw [hp], fun _ k a e => Or.inl (by rw [← ht]; exact e),
    fun a e => by cases e⟩
  · rw [ht, hs]
    rfl
  · rw [ht] at h
    exact absurd h (Nat.lt_irrefl _)

theorem lifeW_uk {σ : Sys} {q : Nat} {p : UInt64} {st st' : Mm.St} (k : UK σ q st st') : LifeW p st st' .none :=
  lifeW_same k.table k.strong k.mm k.pid

/-! ## Taking and dropping references -/

/-- The memory maps since `st`: each unchanged, or dropped with its
object's last reference. -/
def MmF (st cur : Mm.St) : Prop :=
  ∀ a, cur.Process_mm a = st.Process_mm a ∨ (cur.Process_mm a = .none ∧ cur.Process_strong a = 0)

/-- A walk from `st`: the table unchanged, the counts `S`, the memory maps
`MmF`. -/
def FrP (st : Mm.St) (S : Rust.Field Nat) (cur : Mm.St) : Prop :=
  cur.TABLE = st.TABLE ∧ cur.Process_strong = S ∧ MmF st cur ∧ cur.Process_pid = st.Process_pid

theorem frP_refl (st : Mm.St) : FrP st st.Process_strong st := ⟨rfl, rfl, fun _ => Or.inl rfl, rfl⟩

/-- A step that leaves the table, the counts and the memory maps alone. -/
theorem frP_same {st cur cur' : Mm.St} {S : Rust.Field Nat} (h : FrP st S cur) (ht : cur'.TABLE = cur.TABLE)
    (hs : cur'.Process_strong = cur.Process_strong) (hm : cur'.Process_mm = cur.Process_mm)
    (hp : cur'.Process_pid = cur.Process_pid) : FrP st S cur' := by
  refine ⟨ht.trans h.1, hs.trans h.2.1, fun a => ?_, hp.trans h.2.2.2⟩
  rw [hm, hs]
  exact h.2.2.1 a

theorem frP_kOnly {α : Type} {σ : Sys} {st cur : Mm.St} {S : Rust.Field Nat} {f : Mm.St → Rust.Out (α × Mm.St)}
    {r : α × Mm.St} (h : FrP st S cur) (hf : KOnly σ f) (e : f cur = .ok r) : FrP st S r.2 :=
  let o := hf cur r e
  frP_same h o.table o.strong o.mm o.pid

theorem frP_kOnlyM {α β : Type} {σ : Sys} {st cur : Mm.St} {S : Rust.Field Nat} {f : Mm.St → Rust.Out (α × β × Mm.St)}
    {r : α × β × Mm.St} (h : FrP st S cur) (hf : KOnlyM σ f) (e : f cur = .ok r) : FrP st S r.2.2 :=
  let o := hf cur r e
  frP_same h o.table o.strong o.mm o.pid

/-- `find` from the start state (no reference dropped yet). -/
theorem frP_find {σ : Sys} {st cur : Mm.St} {find : UInt32 → Mm.St → Rust.Out (Option UInt64 × Mm.St)} {pid : UInt32}
    {r : Option UInt64 × Mm.St} (h : FrP st st.Process_strong cur) (hm : cur.Process_mm = st.Process_mm)
    (hf : FindOk σ find) (e : find pid cur = .ok r) :
    FrP st (fun a => st.Process_strong a + occ a (match r.1 with | .some b => [b] | .none => [])) r.2 ∧
      r.2.Process_mm = st.Process_mm := by
  obtain ⟨o, hc⟩ := hf pid cur r e
  have hmm : r.2.Process_mm = st.Process_mm := o.mm.trans hm
  refine ⟨⟨o.table.trans h.1, ?_, fun a => Or.inl (by rw [hmm]), o.pid.trans h.2.2.2⟩, hmm⟩
  funext a
  rw [hc a, h.2.1]

/-- **Dropping a reference** (`Process.dropArc`): the count goes down by
one, the table stays, and at the last reference the memory map goes. -/
theorem frP_drop {c : Mm.Ctx} {σ : Sys} {st cur : Mm.St} {S : Rust.Field Nat} {a : UInt64}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {r : Unit × Mm.St} (h : FrP st S cur)
    (hfd : ∀ x, KOnly σ (drop_FdTable x)) (e : Mm.Process.dropArc c drop_FdTable a cur = .ok r) :
    FrP st (Rust.Field.set S a (S a - 1)) r.2 := by
  unfold Mm.Process.dropArc at e
  by_cases h0 : cur.Process_strong a = 0
  · rw [if_pos h0] at e
    cases e
  rw [if_neg h0] at e
  by_cases h1 : cur.Process_strong a = 1
  · rw [if_pos h1] at e
    obtain ⟨r0, h0', e⟩ := Rust.bind_eq_ok e
    obtain ⟨r1, h1', e⟩ := Rust.bind_eq_ok e
    cases e
    -- After the memory map's drop: the field `None`, the rest as it was.
    have k0 : r0.2.TABLE = cur.TABLE ∧ r0.2.Process_strong = cur.Process_strong ∧
        r0.2.Process_mm = Rust.Field.set cur.Process_mm a .none ∧ r0.2.Process_pid = cur.Process_pid := by
      cases hm : cur.Process_mm a with
      | none =>
        rw [hm] at h0'
        cases h0'
        exact ⟨rfl, rfl, rfl, rfl⟩
      | some m =>
        rw [hm] at h0'
        obtain ⟨m3, e3⟩ := mmDrop_state h0'
        rw [e3]
        exact ⟨rfl, rfl, rfl, rfl⟩
    have o := hfd _ r0.2 r1 h1'
    have hS : S a = 1 := by rw [← h.2.1]; exact h1
    refine ⟨o.table.trans (k0.1.trans h.1), ?_, fun b => ?_, o.pid.trans (k0.2.2.2.trans h.2.2.2)⟩
    · show Rust.Field.set r1.2.Process_strong a 0 = _
      rw [o.strong, k0.2.1, h.2.1, hS]
    · show r1.2.Process_mm b = _ ∨ (r1.2.Process_mm b = .none ∧ (Rust.Field.set r1.2.Process_strong a 0) b = 0)
      rw [o.mm, k0.2.2.1]
      by_cases eb : b = a
      · rw [eb, Rust.Field.set_same, Rust.Field.set_same]
        exact Or.inr ⟨rfl, rfl⟩
      · rw [Rust.Field.set_other _ _ eb, Rust.Field.set_other _ _ eb, o.strong, k0.2.1]
        exact h.2.2.1 b
  · rw [if_neg h1] at e
    cases e
    refine ⟨h.1, ?_, fun b => ?_, h.2.2.2⟩
    · show Rust.Field.set cur.Process_strong a (cur.Process_strong a - 1) = _
      rw [h.2.1]
    · show cur.Process_mm b = _ ∨ (cur.Process_mm b = .none ∧ (Rust.Field.set cur.Process_strong a (cur.Process_strong a - 1)) b = 0)
      by_cases eb : b = a
      · rw [eb]
        refine Or.inl ?_
        rcases h.2.2.1 a with e1 | ⟨_, e2⟩
        · exact e1
        · exact absurd e2 h0
      · rw [Rust.Field.set_other _ _ eb]
        exact h.2.2.1 b

theorem frP_dropOpt {c : Mm.Ctx} {σ : Sys} {st cur : Mm.St} {S : Rust.Field Nat} {o : Option UInt64}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {r : Unit × Mm.St} (h : FrP st S cur)
    (hfd : ∀ x, KOnly σ (drop_FdTable x)) (e : Rust.dropOptM (Mm.Process.dropArc c drop_FdTable) o cur = .ok r) :
    FrP st (match o with | .some a => Rust.Field.set S a (S a - 1) | .none => S) r.2 := by
  unfold Rust.dropOptM at e
  cases o with
  | none =>
    cases e
    exact h
  | some a => exact frP_drop h hfd e

/-- Taking a reference and dropping it again leaves the counts. -/
theorem drop_after_find (S : Rust.Field Nat) (a : UInt64) :
    Rust.Field.set (fun b => S b + occ b [a]) a ((fun b => S b + occ b [a]) a - 1) = S := by
  funext b
  show (if b = a then S a + occ a [a] - 1 else S b + occ b [a]) = S b
  by_cases e : b = a
  · rw [if_pos e, e]
    show S a + ((if a = a then 1 else 0) + 0) - 1 = S a
    rw [if_pos rfl]
    omega
  · rw [if_neg e]
    show S b + ((if a = b then 1 else 0) + 0) = S b
    rw [if_neg (Ne.symm e)]
    rfl

theorem find_none (S : Rust.Field Nat) : (fun b => S b + occ b ([] : List UInt64)) = S := by
  funext b
  rfl

/-- A walk that ends with its counts and table as they were: no change of
the process objects but dropped memory maps. -/
theorem lifeW_frP {p : UInt64} {st st' : Mm.St} (h : FrP st st.Process_strong st')
    (hself : 2 ≤ st.Process_strong p) : LifeW p st st' .none := by
  refine ⟨fun k => by rw [h.1]; exact k, fun a => ?_, fun a e => ?_, fun a e => by cases e, fun a _ _ => h.2.2.1 a,
    fun ⟨m, hm⟩ => ?_, fun a _ => by rw [h.2.2.2], fun _ k a e => Or.inl (by rw [← h.1]; exact e), fun a e => by cases e⟩
  · rw [h.1, h.2.1]
    rfl
  · rw [h.1] at e
    exact absurd e (Nat.lt_irrefl _)
  · rcases h.2.2.1 p with e | ⟨_, e2⟩
    · exact ⟨m, by rw [e]; exact hm⟩
    · rw [h.2.1] at e2
      rw [e2] at hself
      exact absurd hself (by decide)

/-! ## `sys_kill`, `sys_setfg`, `sys_procinfo`: the references come back -/

/-- From a state after `find` gave `target`, KOnly steps and the drop of
`target` end where the walk started. -/
theorem frP_kill_end {c : Mm.Ctx} {σ : Sys} {st cur : Mm.St} {target : UInt64}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {r : Unit × Mm.St}
    (h : FrP st (fun a => st.Process_strong a + occ a [target]) cur) (hfd : ∀ x, KOnly σ (drop_FdTable x))
    (e : Mm.Process.dropArc c drop_FdTable target cur = .ok r) : FrP st st.Process_strong r.2 := by
  have k := frP_drop h hfd e
  rw [drop_after_find] at k
  exact k

/-- **`sys_kill`**: the table, the counts and every memory map but those
dropped with their last reference are as they were. -/
theorem sys_kill_fr {c : Mm.Ctx} {σ : Sys} {p : UInt64} {st : Mm.St}
    {find : UInt32 → Mm.St → Rust.Out (Option UInt64 × Mm.St)} {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)}
    {kill : UInt32 → Mm.St → Rust.Out (Rust.Result Unit Mm.Errno × Mm.St)}
    (hfind : FindOk σ find) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    (hProcess_parent : ∀ a, KOnly σ (Process_parent a)) (hdrop_FdTable : ∀ x, KOnly σ (drop_FdTable x))
    (hProcess_status : ∀ a, KOnly σ (Process_status a)) (hkill : ∀ a, KOnly σ (kill a)) {pid : UInt64}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_kill c find Process_pid Process_parent drop_FdTable Process_status kill p pid st = .ok r) :
    FrP st st.Process_strong r.2 := by
  unfold Mm.sys_kill at h
  refine res_cases h (fun e h => by cases h; exact frP_refl st) (fun pid1 h => ?_)
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  obtain ⟨k0, _⟩ := frP_find (frP_refl st) rfl hfind h0
  rcases okOr_cases t.1 (Mm.Errno.ESRCH c) with ⟨target, ht, e⟩ | ⟨ht, e⟩
  · rw [e] at h
    rw [ht] at k0
    obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
    have k1 := frP_kOnly (f := Process_pid p) k0 (hProcess_pid _) h1
    obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
    have k4 : FrP st (fun a => st.Process_strong a + occ a [target]) t4.2 := by
      rcases ite_ok h4 with ⟨_, h4⟩ | ⟨_, h4⟩
      · obtain ⟨t2, h2, h4⟩ := Rust.bind_eq_ok h4
        have k2 := frP_kOnly k1 (hProcess_parent _) h2
        obtain ⟨t3, h3, h4⟩ := Rust.bind_eq_ok h4
        cases h4
        have hh := frP_kOnly k2 (hProcess_pid _) h3
        exact hh
      · cases h4
        exact k1
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
      cases h
      exact frP_kill_end k4 hdrop_FdTable h5
    · obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
      have k5 := frP_kOnly k4 (hProcess_status _) h5
      rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
        cases h
        exact frP_kill_end k5 hdrop_FdTable h6
      · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
        have k6 := frP_kOnly k5 (hkill _) h6
        obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
        have k7 := mapResM_inv (P := FrP st (fun a => st.Process_strong a + occ a [target])) (fun a s r hs h => by
          cases h; exact hs) k6 h7
        obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
        cases h
        exact frP_kill_end k7 hdrop_FdTable h8
  · rw [e] at h
    cases h
    rw [ht, find_none] at k0
    exact k0

/-- No reference taken or dropped yet. -/
def FrQ (st cur : Mm.St) : Prop := FrP st st.Process_strong cur ∧ cur.Process_mm = st.Process_mm

theorem frQ_kOnly {α : Type} {σ : Sys} {st cur : Mm.St} {f : Mm.St → Rust.Out (α × Mm.St)} {r : α × Mm.St}
    (h : FrQ st cur) (hf : KOnly σ f) (e : f cur = .ok r) : FrQ st r.2 :=
  ⟨frP_kOnly h.1 hf e, ((hf _ _ e).mm).trans h.2⟩

/-- The join point of `sys_setfg`. -/
theorem sys_setfg_j_fr {c : Mm.Ctx} {σ : Sys} {st cur : Mm.St} {S : Rust.Field Nat} {p : UInt64}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {set_foreground_by : UInt32 → UInt32 → Mm.St → Rust.Out (UInt32 × Mm.St)} (k : FrP st S cur)
    (hProcess_pid : ∀ a, KOnly σ (Process_pid a)) (hset_foreground_by : ∀ a b, KOnly σ (set_foreground_by a b))
    {pgid : UInt32} {x : Bool} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_setfg.j c Process_pid set_foreground_by p pgid x cur = .ok r) : FrP st S r.2 := by
  unfold Mm.sys_setfg.j at h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact k
  · obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
    have k1 := frP_kOnly k (hProcess_pid _) h1
    obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
    cases h
    exact frP_kOnly (f := set_foreground_by pgid t1.1) k1 (hset_foreground_by _ _) h2

/-- **`sys_setfg`**: as `sys_kill`. -/
theorem sys_setfg_fr {c : Mm.Ctx} {σ : Sys} {p : UInt64} {st : Mm.St}
    {session : Mm.St → Rust.Out (UInt32 × Mm.St)} {Process_sid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} {foreground : Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} {foreground_setter : Mm.St → Rust.Out (UInt32 × Mm.St)}
    {set_foreground_by : UInt32 → UInt32 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {group_in_session : UInt32 → UInt32 → Mm.St → Rust.Out (Bool × Mm.St)}
    {find : UInt32 → Mm.St → Rust.Out (Option UInt64 × Mm.St)} {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)}
    (hsession : KOnly σ session)
    (hProcess_sid : ∀ a, KOnly σ (Process_sid a)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    (hforeground : KOnly σ foreground) (hProcess_pgid : ∀ a, KOnly σ (Process_pgid a))
    (hforeground_setter : KOnly σ foreground_setter) (hset_foreground_by : ∀ a b, KOnly σ (set_foreground_by a b))
    (hgroup_in_session : ∀ a b, KOnly σ (group_in_session a b)) (hfind : FindOk σ find)
    (hProcess_parent : ∀ a, KOnly σ (Process_parent a)) (hdrop_FdTable : ∀ x, KOnly σ (drop_FdTable x))
    {pgid : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_setfg c session Process_sid Process_pid foreground Process_pgid foreground_setter set_foreground_by
      group_in_session find Process_parent drop_FdTable p pgid st = .ok r) : FrP st st.Process_strong r.2 := by
  -- Before `find`: the opaque functions only, which keep the memory maps.
  have q0 : FrQ st st := ⟨frP_refl st, rfl⟩
  unfold Mm.sys_setfg at h
  refine res_cases h (fun e h => by cases h; exact frP_refl st) (fun pgid1 h => ?_)
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := frQ_kOnly q0 hsession h0
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 : FrQ st t2.2 := by
    rcases ite_ok h2 with ⟨_, h2⟩ | ⟨_, h2⟩
    · cases h2
      exact k0
    · obtain ⟨t1, h1, h2⟩ := Rust.bind_eq_ok h2
      cases h2
      have hh := frQ_kOnly k0 (hProcess_sid _) h1
      exact hh
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact k2.1
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := frQ_kOnly k2 (hProcess_pid _) h3
  obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
  have k4 := frQ_kOnly k3 hforeground h4
  obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
  have k7 : FrQ st t7.2 := by
    rcases ite_ok h7 with ⟨_, h7⟩ | ⟨_, h7⟩
    · cases h7
      exact k4
    · obtain ⟨t6, h6, h7⟩ := Rust.bind_eq_ok h7
      cases h7
      rcases ite_ok h6 with ⟨_, h6⟩ | ⟨_, h6⟩
      · obtain ⟨t5, h5, h6⟩ := Rust.bind_eq_ok h6
        cases h6
        have hh := frQ_kOnly k4 (hProcess_pgid _) h5
        exact hh
      · cases h6
        exact k4
  obtain ⟨t10, h10, h⟩ := Rust.bind_eq_ok h
  have k10 : FrQ st t10.2 := by
    rcases ite_ok h10 with ⟨_, h10⟩ | ⟨_, h10⟩
    · cases h10
      exact k7
    · obtain ⟨t8, h8, h10⟩ := Rust.bind_eq_ok h10
      have k8 := frQ_kOnly k7 hforeground_setter h8
      obtain ⟨t9, h9, h10⟩ := Rust.bind_eq_ok h10
      cases h10
      have hh := frQ_kOnly k8 (hProcess_pid _) h9
      exact hh
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact k10.1
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact sys_setfg_j_fr k10.1 hProcess_pid hset_foreground_by h
  obtain ⟨t13, h13, h⟩ := Rust.bind_eq_ok h
  have k13 := frQ_kOnly k10 (hProcess_pgid _) h13
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact sys_setfg_j_fr k13.1 hProcess_pid hset_foreground_by h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t14, h14, h⟩ := Rust.bind_eq_ok h
    have k14 := frQ_kOnly k13 (hProcess_sid _) h14
    obtain ⟨t15, h15, h⟩ := Rust.bind_eq_ok h
    have k15 := frQ_kOnly k14 (hgroup_in_session _ _) h15
    exact sys_setfg_j_fr k15.1 hProcess_pid hset_foreground_by h
  obtain ⟨t16, h16, h⟩ := Rust.bind_eq_ok h
  obtain ⟨k16, _⟩ := frP_find k13.1 k13.2 hfind h16
  obtain ⟨t24, h24, h⟩ := Rust.bind_eq_ok h
  have r24 : FrP st st.Process_strong t24.2 := by
    unfold Rust.isSomeAndM at h24
    cases ho : t16.1 with
    | none =>
      rw [ho] at h24 k16
      cases h24
      rw [find_none] at k16
      exact k16
    | some a =>
      rw [ho] at h24 k16
      obtain ⟨u, hu, h24⟩ := Rust.bind_eq_ok h24
      obtain ⟨u1, hu1, h24⟩ := Rust.bind_eq_ok h24
      cases h24
      have ku : FrP st (fun b => st.Process_strong b + occ b [a]) u.2 := by
        obtain ⟨u17, hu17, hu⟩ := Rust.bind_eq_ok hu
        have ka := frP_kOnly k16 (hProcess_parent _) hu17
        obtain ⟨u18, hu18, hu⟩ := Rust.bind_eq_ok hu
        have kb := frP_kOnly ka (hProcess_pid _) hu18
        obtain ⟨u20, hu20, hu⟩ := Rust.bind_eq_ok hu
        have kc : FrP st (fun b => st.Process_strong b + occ b [a]) u20.2 := by
          rcases ite_ok hu20 with ⟨_, hu20⟩ | ⟨_, hu20⟩
          · obtain ⟨u19, hu19, hu20⟩ := Rust.bind_eq_ok hu20
            cases hu20
            exact frP_kOnly (f := Process_pgid a) kb (hProcess_pgid _) hu19
          · cases hu20
            exact kb
        obtain ⟨u23, hu23, hu⟩ := Rust.bind_eq_ok hu
        cases hu
        rcases ite_ok hu23 with ⟨_, hu23⟩ | ⟨_, hu23⟩
        · obtain ⟨u21, hu21, hu23⟩ := Rust.bind_eq_ok hu23
          have kd := frP_kOnly kc (hProcess_sid _) hu21
          obtain ⟨u22, hu22, hu23⟩ := Rust.bind_eq_ok hu23
          cases hu23
          exact frP_kOnly (f := Process_sid p) kd (hProcess_sid _) hu22
        · cases hu23
          exact kc
      exact frP_kill_end ku hdrop_FdTable hu1
  exact sys_setfg_j_fr r24 hProcess_pid hset_foreground_by h

theorem drop_one (S : Rust.Field Nat) (a : UInt64) (l : List UInt64) :
    Rust.Field.set (fun b => S b + occ b (a :: l)) a ((fun b => S b + occ b (a :: l)) a - 1) = (fun b => S b + occ b l) := by
  funext b
  show (if b = a then S a + occ a (a :: l) - 1 else S b + occ b (a :: l)) = S b + occ b l
  by_cases e : b = a
  · rw [if_pos e, e]
    show S a + ((if a = a then 1 else 0) + occ a l) - 1 = S a + occ a l
    rw [if_pos rfl]
    omega
  · rw [if_neg e]
    show S b + ((if a = b then 1 else 0) + occ b l) = S b + occ b l
    rw [if_neg (Ne.symm e)]
    omega

/-- Dropping the references a list holds. -/
theorem frP_dropList {c : Mm.Ctx} {σ : Sys} {st : Mm.St} {S : Rust.Field Nat}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} (hfd : ∀ x, KOnly σ (drop_FdTable x)) :
    ∀ (l : List UInt64) (cur : Mm.St) (r : Unit × Mm.St), FrP st (fun b => S b + occ b l) cur →
      Rust.dropListM (Mm.Process.dropArc c drop_FdTable) l cur = .ok r → FrP st S r.2
  | [], cur, r, h, e => by
    cases e
    exact h
  | a :: l, cur, r, h, e => by
    obtain ⟨u, hu, e⟩ := Rust.bind_eq_ok e
    have k := frP_drop h hfd hu
    rw [drop_one] at k
    exact frP_dropList hfd l u.2 r k e

/-- **`sys_procinfo`**: as `sys_kill`; between `list` and the drops it is a
`UK` run. -/
theorem sys_procinfo_fr {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {list : Mm.St → Rust.Out (List UInt64 × Mm.St)} {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} {Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_state : UInt64 → Mm.St → Rust.Out (UInt8 × Mm.St)} {Process_cpu : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {Process_cpus_ran : UInt64 → Mm.St → Rust.Out (UInt8 × Mm.St)}
    {Process_syscall : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_cpu_time : UInt64 → Mm.St → Rust.Out (Nat × Mm.St)}
    {Process_open_fds : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {Process_name : UInt64 → Mm.St → Rust.Out (List UInt8 × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} (E : Pre c σ s q p st)
    (hlist : ListOk σ list)
    (hProcess_pid : ∀ a, KOnly σ (Process_pid a)) (hProcess_parent : ∀ a, KOnly σ (Process_parent a))
    (hProcess_pgid : ∀ a, KOnly σ (Process_pgid a)) (hProcess_state : ∀ a, KOnly σ (Process_state a))
    (hProcess_cpu : ∀ a, KOnly σ (Process_cpu a)) (hProcess_cpus_ran : ∀ a, KOnly σ (Process_cpus_ran a))
    (hProcess_syscall : ∀ a, KOnly σ (Process_syscall a)) (hProcess_cpu_time : ∀ a, KOnly σ (Process_cpu_time a))
    (hProcess_open_fds : ∀ a, KOnly σ (Process_open_fds a)) (hProcess_name : ∀ a, KOnly σ (Process_name a))
    (hdrop_FdTable : ∀ x, KOnly σ (drop_FdTable x)) {buf max : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_procinfo c list Process_pid Process_parent Process_pgid Process_state Process_cpu Process_cpus_ran
      Process_syscall Process_cpu_time Process_open_fds Process_name drop_FdTable p buf max st = .ok r) :
    FrP st st.Process_strong r.2 := by
  unfold Mm.sys_procinfo at h
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  obtain ⟨o0, hc0⟩ := hlist st t h0
  have kw : UKW σ q st t.2 :=
    ukw_step (ukw_refl σ q st) o0.asids o0.pool o0.asm o0.stack o0.bufs o0.mm (fun x hx hne => absurd (o0.mem x hx) hne)
  have E' := pre_uk E kw
  have f0 : FrP st (fun b => st.Process_strong b + occ b t.1) t.2 :=
    ⟨o0.table, by funext b; exact hc0 b, fun b => Or.inl (by rw [o0.mm]), o0.pid⟩
  -- The drops at the end, from any `UK` state since `t.2`.
  have fin : ∀ cur r, UK σ q t.2 cur → Rust.dropListM (Mm.Process.dropArc c drop_FdTable) t.1 cur = .ok r →
      FrP st st.Process_strong r.2 := fun cur r k hd =>
    frP_dropList hdrop_FdTable t.1 cur r (frP_same f0 k.table k.strong k.mm k.pid) hd
  obtain ⟨t1, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 : UK σ q t.2 t2.2 := by
    rw [check_uk h2]
    exact uk_refl σ q t.2
  refine res_cases h (fun e h => ?_) (fun x h => ?_)
  · obtain ⟨u, hu, h⟩ := Rust.bind_eq_ok h
    cases h
    exact fin _ _ k2 hu
  obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨tl, htl, h⟩ := Rust.bind_eq_ok h
  have hl := forList_inv (I := fun x : List UInt8 × Mm.St => UK σ q t.2 x.2)
    (J := fun x : Rust.Result UInt64 Mm.Errno × Mm.St => FrP st st.Process_strong x.2) (fun a s r' hs h => ?_) _ _ tl k2 htl
  · refine loopThen_ok (P := fun x : Rust.Result UInt64 Mm.Errno × Mm.St => FrP st st.Process_strong x.2) h hl
      (fun s1 r' hs1 h => ?_) (fun x r' hx h => by cases h; exact hx)
    obtain ⟨t19, h19, h⟩ := Rust.bind_eq_ok h
    obtain ⟨k19, _, _⟩ := uk_placeBytes E' hs1 h19
    obtain ⟨t20, h20, h⟩ := Rust.bind_eq_ok h
    have k20 := copy_out_uk E' k19 h20
    refine res_cases h (fun e h => ?_) (fun _ h => ?_)
    · obtain ⟨u, hu, h⟩ := Rust.bind_eq_ok h
      cases h
      exact fin _ _ k20 hu
    · obtain ⟨u, hu, h⟩ := Rust.bind_eq_ok h
      cases h
      exact fin _ _ k20 hu
  · obtain ⟨u4, h4, h⟩ := Rust.bind_eq_ok h
    have k4 := uk_kOnly hs (hProcess_pid _) h4
    obtain ⟨g4, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u5, h5, h⟩ := Rust.bind_eq_ok h
    have k5 := uk_kOnly (uk_grow k4) (hProcess_parent _) h5
    obtain ⟨g5, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u6, h6, h⟩ := Rust.bind_eq_ok h
    have k6 := uk_kOnly (uk_grow k5) (hProcess_pgid _) h6
    obtain ⟨g6, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u7, h7, h⟩ := Rust.bind_eq_ok h
    have k7 := uk_kOnly (uk_grow k6) (hProcess_state _) h7
    obtain ⟨g7, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u8, h8, h⟩ := Rust.bind_eq_ok h
    have k8 := uk_kOnly (uk_grow k7) (hProcess_cpu _) h8
    obtain ⟨g8, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u9, h9, h⟩ := Rust.bind_eq_ok h
    have k9 := uk_kOnly (uk_grow k8) (hProcess_cpus_ran _) h9
    obtain ⟨g9, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u10, h10, h⟩ := Rust.bind_eq_ok h
    have k10 := uk_kOnly (uk_grow k9) (hProcess_syscall _) h10
    obtain ⟨g10, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u11, h11, h⟩ := Rust.bind_eq_ok h
    have k11 := uk_kOnly (uk_grow k10) (hProcess_cpu_time _) h11
    obtain ⟨g11, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u13, h13, h⟩ := Rust.bind_eq_ok h
    have k13 : UK σ q t.2 u13.2 := by
      unfold Mm.Process.with_mm at h13
      obtain ⟨w, hw, h13⟩ := Rust.bind_eq_ok h13
      cases h13
      exact mapOptM_inv (P := UK σ q t.2) (fun m s r hs h => by
        obtain ⟨g, _, h⟩ := Rust.bind_eq_ok h
        cases h
        exact uk_grow hs) (uk_grow k11) hw
    obtain ⟨g13, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u14, h14, h⟩ := Rust.bind_eq_ok h
    have k14 := uk_kOnly (uk_grow k13) (hProcess_open_fds _) h14
    obtain ⟨g14, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u15, h15, h⟩ := Rust.bind_eq_ok h
    obtain ⟨k15, kb15, hw15⟩ := uk_stackBuf E' (uk_grow (g := g14) k14) (by decide) h15
    obtain ⟨u16, h16, h⟩ := Rust.bind_eq_ok h
    have k16 := uk_kOnly k15 (hProcess_name _) h16
    obtain ⟨u17, h17, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u18, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨m1, hm1, h⟩ := Rust.bind_eq_ok h
    have k17 := uk_copyFromList k16 (subslice_kernelBuf kb15 hw15 h17) hm1
    obtain ⟨g17, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_grow k17

/-! ## `wait_child`: at most one zombie leaves the table -/

/-- `Rust.waitUntil` with an invariant `I` before each call of the closure
and `F` after the call that ends the wait. -/
theorem waitUntil_inv2 {S σ' : Type} {I F : S → σ' → Prop} {block : σ' → Rust.Out (Unit × σ')}
    {f : S → σ' → Rust.Out (Bool × S × σ')} (hb : ∀ x s r, I x s → block s = .ok r → I x r.2)
    (hf : ∀ x s r, I x s → f x s = .ok r → (r.1 = false → I r.2.1 r.2.2) ∧ (r.1 = true → F r.2.1 r.2.2)) (n : Nat) :
    ∀ (x : S) (s : σ') (r : S × σ'), I x s → Rust.waitUntil block f n x s = .ok r → F r.1 r.2 := by
  induction n with
  | zero =>
    intro x s r hI h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    have hI' := hf x s t hI ht
    rcases ite_ok h with ⟨e, h⟩ | ⟨_, h⟩
    · cases h
      exact hI'.2 e
    · cases h
  | succ n ih =>
    intro x s r hI h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    have hI' := hf x s t hI ht
    rcases ite_ok h with ⟨e, h⟩ | ⟨e, h⟩
    · cases h
      exact hI'.2 e
    · obtain ⟨b, hbk, h⟩ := Rust.bind_eq_ok h
      have e' : t.1 = false := by
        cases e2 : t.1 with
        | false => rfl
        | true => exact absurd e2 e
      exact ih t.2.1 b.2 r (hb t.2.1 t.2.2 b (hI'.1 e') hbk) h

theorem waitUntilI_inv2 {S σ' : Type} {I F : S → σ' → Prop} {intr : σ' → Rust.Out (Bool × σ')}
    {block : σ' → Rust.Out (Unit × σ')} {f : S → σ' → Rust.Out (Bool × S × σ')}
    (hi : ∀ x s r, I x s → intr s = .ok r → I x r.2) (hb : ∀ x s r, I x s → block s = .ok r → I x r.2)
    (hIF : ∀ x s, I x s → F x s)
    (hf : ∀ x s r, I x s → f x s = .ok r → (r.1 = false → I r.2.1 r.2.2) ∧ (r.1 = true → F r.2.1 r.2.2)) (n : Nat) :
    ∀ (x : S) (s : σ') (r : (Rust.Result Unit Unit × S) × σ'), I x s →
      Rust.waitUntilI intr block f n x s = .ok r → F r.1.2 r.2 := by
  have nf : ∀ (b : Bool), ¬b = true → b = false := fun b e => by
    cases b with
    | false => rfl
    | true => exact absurd rfl e
  induction n with
  | zero =>
    intro x s r hI h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    have hI' := hf x s t hI ht
    rcases ite_ok h with ⟨e, h⟩ | ⟨e, h⟩
    · cases h
      exact hI'.2 e
    · obtain ⟨i, hik, h⟩ := Rust.bind_eq_ok h
      have hI2 := hi t.2.1 t.2.2 i (hI'.1 (nf _ e)) hik
      rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · cases h
        exact hIF _ _ hI2
      · cases h
  | succ n ih =>
    intro x s r hI h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    have hI' := hf x s t hI ht
    rcases ite_ok h with ⟨e, h⟩ | ⟨e, h⟩
    · cases h
      exact hI'.2 e
    · obtain ⟨i, hik, h⟩ := Rust.bind_eq_ok h
      have hI2 := hi t.2.1 t.2.2 i (hI'.1 (nf _ e)) hik
      rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · cases h
        exact hIF _ _ hI2
      · obtain ⟨b, hbk, h⟩ := Rust.bind_eq_ok h
        exact ih t.2.1 b.2 r (hb t.2.1 i.2 b hI2 hbk) h

theorem mapRemove_absent (k : UInt32) :
    ∀ (l : List (UInt32 × UInt64)), Rust.mapGet k l = .none → (Rust.mapRemove k l).2 = l
  | [], _ => rfl
  | ⟨k', v⟩ :: l, h => by
    by_cases e : decide (k' = k) = true
    · have : Rust.mapGet k ((k', v) :: l) = .some v := if_pos e
      rw [this] at h
      cases h
    · have h' : Rust.mapGet k l = .none := by
        have : Rust.mapGet k ((k', v) :: l) = Rust.mapGet k l := if_neg e
        rw [← this]
        exact h
      show (if decide (k' = k) = true then ((Option.some v, l) : Option UInt64 × List (UInt32 × UInt64))
        else ((Rust.mapRemove k l).1, (k', v) :: (Rust.mapRemove k l).2)).2 = (k', v) :: l
      rw [if_neg e, mapRemove_absent k l h']

/-- Before the wait's closure takes an entry out of the table: `reaped` is
`None` and the table, the counts and the memory maps are as at the start. -/
def WPre (st : Mm.St) (x : Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Option UInt64) (cur : Mm.St) : Prop :=
  x.2 = .none ∧ cur.TABLE = st.TABLE ∧ cur.Process_strong = st.Process_strong ∧ cur.Process_mm = st.Process_mm ∧
    cur.Process_pid = st.Process_pid

/-- After it: as before, or the entry at one pid taken out, its object
(without a memory map) now `reaped`. -/
def WPost (st : Mm.St) (x : Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Option UInt64) (cur : Mm.St) : Prop :=
  WPre st x cur ∨ ∃ (pid : UInt32) (z : UInt64), x.2 = .some z ∧ (Rust.mapRemove pid st.TABLE).1 = .some z ∧
    cur.TABLE = (Rust.mapRemove pid st.TABLE).2 ∧ cur.Process_strong = st.Process_strong ∧
    cur.Process_mm = st.Process_mm ∧ st.Process_mm z = .none ∧ cur.Process_pid = st.Process_pid

/-- The loop of the closure: nothing changed, and a child found has the
entry at its pid without a memory map. -/
def WLoop (st : Mm.St) (x : Bool × Option (UInt32 × UInt32) × Mm.St) : Prop :=
  x.2.2.TABLE = st.TABLE ∧ x.2.2.Process_strong = st.Process_strong ∧ x.2.2.Process_mm = st.Process_mm ∧
    (∀ (kv : UInt32 × UInt32), x.2.1 = .some kv → ∀ a, Rust.mapGet kv.1 st.TABLE = .some a → st.Process_mm a = .none) ∧
    x.2.2.Process_pid = st.Process_pid

theorem wait_closure_life {c : Mm.Ctx} {σ : Sys} {st : Mm.St}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {parent : UInt32} {target : Option UInt32}
    {nohang : Bool} (hkeys : KeysNodup st.TABLE) (hProcess_parent : ∀ a, KOnly σ (Process_parent a))
    (hProcess_status : StatusOk σ Process_status) :
    ∀ x s0 r0, WPre st x s0 →
      (fun (s : ((Rust.Result (Option (UInt32 × UInt32)) Mm.Errno) × (Option UInt64))) (st_1 : Mm.St) =>
          let any := false
          let found := Option.none
          Rust.bind (@Rust.forList (Bool × (Option (UInt32 × UInt32)) × Mm.St) (Bool × ((Rust.Result (Option (UInt32 × UInt32)) Mm.Errno) × (Option UInt64)) × Mm.St) (UInt32 × UInt64) st_1.TABLE (any, found, st_1) (fun x s_1 =>
          let any_1 := s_1.1
          let found_1 := s_1.2.1
          let st_2 := s_1.2.2
          Rust.bind (Process_parent x.2 st_2) (fun t =>
          let st_3 := t.2
          Rust.bind (if (decide (t.1 = parent)) = true then
          Rust.bind (Rust.isNoneOrM (fun x_1 st_4 =>
            .ok (decide (x_1 = x.1), st_4)) target st_3) (fun t_1 =>
          let st_5 := t_1.2
          .ok (t_1.1, st_5))
          else .ok (false, st_3)) (fun t_2 =>
          let st_6 := t_2.2
          (if t_2.1 = true then
            let any_2 := true
            Rust.bind (Process_status x.2 st_6) (fun t_3 =>
            let st_7 := t_3.2
            (match t_3.1 with
            | .some s_2 =>
              let found_2 := Option.some (x.1, s_2)
              .ok (Rust.Ctl.brk (any_2, found_2, st_7))
            | _ =>
              .ok (Rust.Ctl.next (any_2, found_1, st_7))))
          else
            .ok (Rust.Ctl.next (any_1, found_1, st_6))))))) (fun t_4 =>
          Rust.loopThen t_4 (fun s_3 =>
          let any_3 := s_3.1
          let found_3 := s_3.2.1
          let st_8 := s_3.2.2
          (match found_3 with
          | .some (pid, s_4) =>
            let m := Rust.mapRemove pid st_8.TABLE
            let st_9 := { st_8 with TABLE := m.2 }
            Rust.bind (Rust.dropOptM (Mm.Process.dropArc c drop_FdTable) s.2 st_9) (fun r =>
            let st_10 := r.2
            let reaped_1 := m.1
            let out_1 := Rust.Result.ok (Option.some (pid, s_4))
            .ok (true, (out_1, reaped_1), st_10))
          | .none =>
            (if (any_3 && nohang) = true then
              let out_2 := Rust.Result.ok Option.none
              .ok (true, (out_2, s.2), st_8)
            else
              .ok (!any_3, (s.1, s.2), st_8)))) (fun r => .ok r))) x s0 = .ok r0 →
      (r0.1 = false → WPre st r0.2.1 r0.2.2) ∧ (r0.1 = true → WPost st r0.2.1 r0.2.2) := by
  intro x s0 r0 hI hf
  obtain ⟨hx2, ht0, hs0, hm0, hp0⟩ := hI
  obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok hf
  have hc : CtlOk (WLoop st) (fun _ => False) t4 := by
    refine forList_inv2 (Q := fun (e : UInt32 × UInt64) => Rust.mapGet e.1 st.TABLE = .some e.2)
      (fun a s1 r1 ha hL hb => ?_) s0.TABLE (by rw [ht0]; exact allGet_self _ hkeys) _ _
      ⟨ht0, hs0, hm0, fun kv hkv => by cases hkv, hp0⟩ h4
    obtain ⟨t, ht, hb⟩ := Rust.bind_eq_ok hb
    have o1 := hProcess_parent _ _ _ ht
    obtain ⟨t2, ht2, hb⟩ := Rust.bind_eq_ok hb
    have e2 : t2.2 = t.2 := by
      rcases ite_ok ht2 with ⟨_, h2⟩ | ⟨_, h2⟩
      · obtain ⟨t1, h1, h2⟩ := Rust.bind_eq_ok h2
        cases h2
        exact isNoneOrM_st h1
      · cases h2
        rfl
    have L2 : t2.2.TABLE = st.TABLE ∧ t2.2.Process_strong = st.Process_strong ∧ t2.2.Process_mm = st.Process_mm ∧
        t2.2.Process_pid = st.Process_pid := by
      rw [e2, o1.table, o1.strong, o1.mm, o1.pid]
      exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.2⟩
    rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
    · obtain ⟨t3, ht3, hb⟩ := Rust.bind_eq_ok hb
      obtain ⟨o3, hst⟩ := hProcess_status _ _ _ ht3
      have L3 : t3.2.TABLE = st.TABLE ∧ t3.2.Process_strong = st.Process_strong ∧ t3.2.Process_mm = st.Process_mm ∧
          t3.2.Process_pid = st.Process_pid := by
        rw [o3.table, o3.strong, o3.mm, o3.pid]
        exact L2
      cases hs : t3.1 with
      | some v =>
        rw [hs] at hb
        cases hb
        refine ⟨L3.1, L3.2.1, L3.2.2.1, fun kv hkv b hb => ?_, L3.2.2.2⟩
        cases hkv
        have hm : t2.2.Process_mm a.2 = .none := hst (by rw [hs]; rfl)
        rw [L2.2.2.1] at hm
        have e : Rust.mapGet a.1 st.TABLE = .some a.2 := ha
        rw [e] at hb
        cases hb
        exact hm
      | none =>
        rw [hs] at hb
        cases hb
        exact ⟨L3.1, L3.2.1, L3.2.2.1, hL.2.2.2.1, L3.2.2.2⟩
    · cases hb
      exact ⟨L2.1, L2.2.1, L2.2.2.1, hL.2.2.2.1, L2.2.2.2⟩
  refine loopThen_ok (P := fun (r : Bool × (Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Option UInt64) × Mm.St) =>
    (r.1 = false → WPre st r.2.1 r.2.2) ∧ (r.1 = true → WPost st r.2.1 r.2.2)) h hc (fun s3 r hL hk => ?_)
    (fun _ _ hj _ => absurd hj id)
  cases hf3 : s3.2.1 with
  | some kv =>
    obtain ⟨pid, s4⟩ := kv
    rw [hf3] at hk
    obtain ⟨rd, hd, hk⟩ := Rust.bind_eq_ok hk
    cases hk
    rw [hx2] at hd
    unfold Rust.dropOptM at hd
    cases hd
    refine ⟨fun e => by cases e, fun _ => ?_⟩
    rw [hL.1]
    cases eg : (Rust.mapRemove pid st.TABLE).1 with
    | none =>
      have e2 : (Rust.mapRemove pid st.TABLE).2 = st.TABLE :=
        mapRemove_absent pid st.TABLE (by rw [← mapRemove_fst_w]; exact eg)
      rw [e2]
      exact Or.inl ⟨rfl, rfl, hL.2.1, hL.2.2.1, hL.2.2.2.2⟩
    | some z =>
      have hz : st.Process_mm z = .none := hL.2.2.2.1 (pid, s4) hf3 z (by rw [← mapRemove_fst_w]; exact eg)
      exact Or.inr ⟨pid, z, rfl, eg, rfl, hL.2.1, hL.2.2.1, hz, hL.2.2.2.2⟩
  | none =>
    rw [hf3] at hk
    rcases ite_ok hk with ⟨_, hk⟩ | ⟨_, hk⟩
    · cases hk
      exact ⟨fun e => by cases e, fun _ => Or.inl ⟨hx2, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.2⟩⟩
    · cases hk
      exact ⟨fun _ => ⟨hx2, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.2⟩, fun _ => Or.inl ⟨hx2, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.2⟩⟩

/-- Dropping a reference to an object without a memory map. -/
theorem dropArc_nomm {c : Mm.Ctx} {σ : Sys} {cur : Mm.St} {a : UInt64}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {r : Unit × Mm.St} (hfd : ∀ x, KOnly σ (drop_FdTable x))
    (hm : cur.Process_mm a = .none) (e : Mm.Process.dropArc c drop_FdTable a cur = .ok r) :
    r.2.TABLE = cur.TABLE ∧ r.2.Process_strong = Rust.Field.set cur.Process_strong a (cur.Process_strong a - 1) ∧
      r.2.Process_mm = cur.Process_mm ∧ cur.Process_strong a ≠ 0 ∧ r.2.Process_pid = cur.Process_pid := by
  unfold Mm.Process.dropArc at e
  by_cases h0 : cur.Process_strong a = 0
  · rw [if_pos h0] at e
    cases e
  rw [if_neg h0] at e
  by_cases h1 : cur.Process_strong a = 1
  · rw [if_pos h1] at e
    obtain ⟨r0, h0', e⟩ := Rust.bind_eq_ok e
    obtain ⟨r1, h1', e⟩ := Rust.bind_eq_ok e
    cases e
    rw [hm] at h0'
    cases h0'
    have eq : { cur with Process_mm := Rust.Field.set cur.Process_mm a .none } = cur := by
      rw [← hm, field_set_self]
    rw [eq] at h1'
    have o := hfd _ _ r1 h1'
    refine ⟨o.table, ?_, o.mm, h0, o.pid⟩
    show Rust.Field.set r1.2.Process_strong a 0 = _
    rw [o.strong, h1]
  · rw [if_neg h1] at e
    cases e
    exact ⟨rfl, rfl, rfl, h0, rfl⟩

/-- What `wait_child` leaves: the table, the counts and the memory maps as
they were, or one entry taken out, whose object has no memory map and one
reference fewer. -/
def WRes (st st' : Mm.St) : Prop :=
  (st'.TABLE = st.TABLE ∧ st'.Process_strong = st.Process_strong ∧ st'.Process_mm = st.Process_mm ∧
    st'.Process_pid = st.Process_pid) ∨
    ∃ (pid : UInt32) (z : UInt64), (Rust.mapRemove pid st.TABLE).1 = .some z ∧ st'.TABLE = (Rust.mapRemove pid st.TABLE).2 ∧
      st'.Process_strong = Rust.Field.set st.Process_strong z (st.Process_strong z - 1) ∧ st.Process_strong z ≠ 0 ∧
      st'.Process_mm = st.Process_mm ∧ st.Process_mm z = .none ∧ st'.Process_pid = st.Process_pid

theorem wres_drop {c : Mm.Ctx} {σ : Sys} {st cur : Mm.St}
    {x : Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Option UInt64}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {r : Unit × Mm.St} (hfd : ∀ x, KOnly σ (drop_FdTable x))
    (hW : WPost st x cur) (e : Rust.dropOptM (Mm.Process.dropArc c drop_FdTable) x.2 cur = .ok r) : WRes st r.2 := by
  rcases hW with ⟨hx, ht, hs, hm, hp⟩ | ⟨pid, z, hx, hz, ht, hs, hm, hmz, hp⟩
  · rw [hx] at e
    cases e
    exact Or.inl ⟨ht, hs, hm, hp⟩
  · rw [hx] at e
    have hmz' : cur.Process_mm z = .none := by rw [hm]; exact hmz
    obtain ⟨t1, s1, m1, n1, p1⟩ := dropArc_nomm hfd hmz' e
    rw [hs] at s1 n1
    exact Or.inr ⟨pid, z, hz, t1.trans ht, s1, n1, m1.trans hm, hmz, p1.trans hp⟩

/-- **`wait_child`**: at most one entry leaves the table, a zombie's (no
memory map), and its object loses that reference. -/
theorem wait_child_life {c : Mm.Ctx} {σ : Sys} {st : Mm.St}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {EXITED_block : Mm.St → Rust.Out (Unit × Mm.St)}
    {EXITED_interrupted : Mm.St → Rust.Out (Bool × Mm.St)} (hkeys : KeysNodup st.TABLE)
    (hProcess_parent : ∀ a, KOnly σ (Process_parent a)) (hProcess_status : StatusOk σ Process_status)
    (hdrop_FdTable : ∀ x, KOnly σ (drop_FdTable x)) (hEXITED_block : KOnly σ EXITED_block)
    (hEXITED_interrupted : KOnly σ EXITED_interrupted) {parent : UInt32} {target : Option UInt32}
    {interruptible nohang : Bool} {r : Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Mm.St}
    (h : Mm.wait_child c Process_parent Process_status drop_FdTable EXITED_block EXITED_interrupted parent target
      interruptible nohang st = .ok r) : WRes st r.2 := by
  have hI0 : WPre st (Rust.Result.err (Mm.Errno.ECHILD c), Option.none) st := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hb : ∀ x s r, WPre st x s → EXITED_block s = .ok r → WPre st x r.2 := by
    intro x s r hI e
    have o := hEXITED_block s r e
    exact ⟨hI.1, o.table.trans hI.2.1, o.strong.trans hI.2.2.1, o.mm.trans hI.2.2.2.1, o.pid.trans hI.2.2.2.2⟩
  have hi : ∀ x s r, WPre st x s → EXITED_interrupted s = .ok r → WPre st x r.2 := by
    intro x s r hI e
    have o := hEXITED_interrupted s r e
    exact ⟨hI.1, o.table.trans hI.2.1, o.strong.trans hI.2.2.1, o.mm.trans hI.2.2.2.1, o.pid.trans hI.2.2.2.2⟩
  unfold Mm.wait_child at h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨w, hw, h⟩ := Rust.bind_eq_ok h
    have hW := waitUntilI_inv2 (I := WPre st) (F := WPost st) hi hb (fun x s hI => Or.inl hI) (wait_closure_life (c := c) (drop_FdTable := drop_FdTable)
      (parent := parent) (target := target) (nohang := nohang) hkeys hProcess_parent hProcess_status) st.waits _ st w hI0 hw
    refine res_cases h (fun e h => ?_) (fun x h => ?_)
    · obtain ⟨rd, hd, h⟩ := Rust.bind_eq_ok h
      cases h
      exact wres_drop hdrop_FdTable hW hd
    · obtain ⟨rd, hd, h⟩ := Rust.bind_eq_ok h
      cases h
      exact wres_drop hdrop_FdTable hW hd
  · obtain ⟨w, hw, h⟩ := Rust.bind_eq_ok h
    have hW := waitUntil_inv2 (I := WPre st) (F := WPost st) hb (wait_closure_life (c := c) (drop_FdTable := drop_FdTable)
      (parent := parent) (target := target) (nohang := nohang) hkeys hProcess_parent hProcess_status) st.waits _ st w hI0 hw
    obtain ⟨rd, hd, h⟩ := Rust.bind_eq_ok h
    cases h
    exact wres_drop hdrop_FdTable hW hd

theorem wres_pre {st t st' : Mm.St} (ht : t.TABLE = st.TABLE) (hs : t.Process_strong = st.Process_strong)
    (hm : t.Process_mm = st.Process_mm) (hp : t.Process_pid = st.Process_pid) (h : WRes t st') : WRes st st' := by
  rcases h with ⟨a, b, d, e⟩ | ⟨pid, z, h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl ⟨a.trans ht, b.trans hs, d.trans hm, e.trans hp⟩
  · rw [ht] at h1 h2
    rw [hs] at h3 h4
    rw [hm] at h5 h6
    exact Or.inr ⟨pid, z, h1, h2, h3, h4, h5, h6, h7.trans hp⟩

theorem wres_post {st t st' : Mm.St} (h : WRes st t) (ht : st'.TABLE = t.TABLE) (hs : st'.Process_strong = t.Process_strong)
    (hm : st'.Process_mm = t.Process_mm) (hp : st'.Process_pid = t.Process_pid) : WRes st st' := by
  rcases h with ⟨a, b, d, e⟩ | ⟨pid, z, h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl ⟨ht.trans a, hs.trans b, hm.trans d, hp.trans e⟩
  · exact Or.inr ⟨pid, z, h1, ht.trans h2, hs.trans h3, h4, hm.trans h5, h6, hp.trans h7⟩

theorem wres_refl (st : Mm.St) : WRes st st := Or.inl ⟨rfl, rfl, rfl, rfl⟩

/-- **`sys_wait`**: `wait_child`'s, and the rest touches no process object. -/
theorem sys_wait_life {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {EXITED_block : Mm.St → Rust.Out (Unit × Mm.St)}
    {EXITED_interrupted : Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} (E : Pre c σ s q p st) (hkeys : KeysNodup st.TABLE)
    (hProcess_parent : ∀ a, KOnly σ (Process_parent a)) (hProcess_status : StatusOk σ Process_status)
    (hdrop_FdTable : ∀ x, KOnly σ (drop_FdTable x)) (hEXITED_block : KOnly σ EXITED_block)
    (hEXITED_interrupted : KOnly σ EXITED_interrupted) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {pid status flags : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_wait c Process_parent Process_status drop_FdTable EXITED_block EXITED_interrupted Process_pid p pid status
      flags st = .ok r) : WRes st r.2 := by
  -- The join point after the `check`, from a state with `st`'s table, counts and maps.
  have j1 : ∀ (cur : Mm.St) (target : Option UInt32) (r : Rust.Result UInt64 Mm.Errno × Mm.St),
      UKW σ q st cur → cur.TABLE = st.TABLE → cur.Process_strong = st.Process_strong → cur.Process_pid = st.Process_pid →
      Mm.sys_wait.j_1 c Process_parent Process_status drop_FdTable EXITED_block EXITED_interrupted Process_pid p status flags
        target cur = .ok r → WRes st r.2 := by
    intro cur target r k ht hs hp h
    unfold Mm.sys_wait.j_1 at h
    obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
    have o0 := hProcess_pid _ _ _ h0
    have k0 := ukw_kOnly k (hProcess_pid _) h0
    have hk0 : KeysNodup t.2.TABLE := by rw [o0.table, ht]; exact hkeys
    obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
    have w1 := wres_pre (o0.table.trans ht) (o0.strong.trans hs) (o0.mm.trans k.mm) (o0.pid.trans hp)
      (wait_child_life hk0 hProcess_parent hProcess_status hdrop_FdTable hEXITED_block hEXITED_interrupted h1)
    have k1 := wait_child_uk k0 hk0 hProcess_parent hProcess_status hdrop_FdTable hEXITED_block hEXITED_interrupted h1
    refine res_cases h (fun e h => by cases h; exact w1) (fun x h => ?_)
    rcases opt_ok h with ⟨y, _, hy⟩ | ⟨_, hy⟩
    · rcases ite_ok hy with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
        have E1 := pre_uk E k1
        obtain ⟨u2, _, _⟩ := uk_placeBytes E1 (uk_refl σ q t1.2) h2
        obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
        have u3 := copy_out_uk E1 u2 h3
        refine res_cases h (fun e h => ?_) (fun _ h => ?_)
        · cases h
          exact wres_post w1 u3.table u3.strong u3.mm u3.pid
        · cases h
          exact wres_post w1 u3.table u3.strong u3.mm u3.pid
      · cases h
        exact w1
    · cases hy
      exact w1
  unfold Mm.sys_wait at h
  have jj : ∀ (x : Option UInt32) (r : Rust.Result UInt64 Mm.Errno × Mm.St),
      Mm.sys_wait.j c Process_parent Process_status drop_FdTable EXITED_block EXITED_interrupted Process_pid p status flags x
        st = .ok r → WRes st r.2 := by
    intro x r h
    unfold Mm.sys_wait.j at h
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
      have e4 := check_uk h4
      refine res_cases h (fun e h => by cases h; rw [e4]; exact wres_refl st) (fun _ h => ?_)
      exact j1 t4.2 x r (by rw [e4]; exact ukw_refl σ q st) (by rw [e4]) (by rw [e4]) (by rw [e4]) h
    · exact j1 st x r (ukw_refl σ q st) rfl rfl rfl h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact jj _ _ h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact jj _ _ h
  · cases h
    exact wres_refl st

/-- `WRes` as `LifeW`. -/
theorem occ_remove (a : UInt64) (k : UInt32) : ∀ (l : List (UInt32 × UInt64)),
    occ a (Rust.mapValues (Rust.mapRemove k l).2) + (if (Rust.mapRemove k l).1 = .some a then 1 else 0) =
      occ a (Rust.mapValues l)
  | [] => rfl
  | ⟨k', v⟩ :: l => by
    by_cases e : decide (k' = k) = true
    · have e1 : Rust.mapRemove k ((k', v) :: l) = (.some v, l) := if_pos e
      rw [e1]
      show occ a (Rust.mapValues l) + (if Option.some v = Option.some a then 1 else 0) =
        (if v = a then 1 else 0) + occ a (Rust.mapValues l)
      by_cases ev : v = a
      · rw [if_pos (by rw [ev]), if_pos ev]
        omega
      · rw [if_neg (fun h => ev (Option.some.inj h)), if_neg ev]
        omega
    · have e1 : Rust.mapRemove k ((k', v) :: l) = ((Rust.mapRemove k l).1, (k', v) :: (Rust.mapRemove k l).2) := if_neg e
      rw [e1]
      have ih := occ_remove a k l
      show (if v = a then 1 else 0) + occ a (Rust.mapValues (Rust.mapRemove k l).2) +
        (if (Rust.mapRemove k l).1 = .some a then 1 else 0) = (if v = a then 1 else 0) + occ a (Rust.mapValues l)
      omega

/-- An entry left after a removal was there (the keys distinct). -/
theorem mapGet_remove_some (j k : UInt32) (a : UInt64) :
    ∀ (l : List (UInt32 × UInt64)), KeysNodup l → Rust.mapGet j (Rust.mapRemove k l).2 = .some a → Rust.mapGet j l = .some a
  | [], _, h => by cases h
  | ⟨k', v⟩ :: l, hl, h => by
    obtain ⟨h1, h2⟩ := hl
    by_cases hk : decide (k' = k) = true
    · have e1 : Rust.mapRemove k ((k', v) :: l) = (Option.some v, l) := if_pos hk
      rw [e1] at h
      by_cases hj : decide (k' = j) = true
      · have e2 : k' = j := of_decide_eq_true hj
        rw [← e2] at h
        have h1' : Rust.mapGet k' l = .none := h1
        rw [h1'] at h
        cases h
      · show (if decide (k' = j) = true then Option.some v else Rust.mapGet j l) = .some a
        rw [if_neg hj]
        exact h
    · have e1 : Rust.mapRemove k ((k', v) :: l) = ((Rust.mapRemove k l).1, (k', v) :: (Rust.mapRemove k l).2) := if_neg hk
      rw [e1] at h
      show (if decide (k' = j) = true then Option.some v else Rust.mapGet j l) = .some a
      by_cases hj : decide (k' = j) = true
      · have h' : (if decide (k' = j) = true then Option.some v else Rust.mapGet j (Rust.mapRemove k l).2) = .some a := h
        rw [if_pos hj] at h'
        rw [if_pos hj]
        exact h'
      · have h' : (if decide (k' = j) = true then Option.some v else Rust.mapGet j (Rust.mapRemove k l).2) = .some a := h
        rw [if_neg hj] at h'
        rw [if_neg hj]
        exact mapGet_remove_some j k a l h2 h'

theorem lifeW_wres {p : UInt64} {st st' : Mm.St} (h : WRes st st') (hp : ∃ m, st.Process_mm p = .some m) :
    LifeW p st st' .none := by
  rcases h with ⟨ht, hs, hm, hpd⟩ | ⟨pid, z, hz, ht, hs, hn, hm, hmz, hpd⟩
  · exact lifeW_same ht hs hm hpd
  · have ho := fun a => occ_remove a pid st.TABLE
    rw [hz] at ho
    refine ⟨fun k => by rw [ht]; exact keysNodup_remove pid _ k, fun a => ?_, fun a e => ?_, fun a e => by cases e,
      fun a _ _ => Or.inl (by rw [hm]), fun h => by rw [hm]; exact h, fun a _ => by rw [hpd],
      fun hk k a e => Or.inl (mapGet_remove_some k pid a st.TABLE hk (by rw [← ht]; exact e)), fun a e => by cases e⟩
    · have hoa := ho a
      rw [ht, hs]
      show (if a = z then st.Process_strong z - 1 else st.Process_strong a) + occ a (Rust.mapValues st.TABLE) =
        st.Process_strong a + occ a (Rust.mapValues (Rust.mapRemove pid st.TABLE).2) + 0
      by_cases e : a = z
      · rw [if_pos e]
        rw [e, if_pos rfl] at hoa
        rw [e]
        omega
      · rw [if_neg e]
        rw [if_neg (fun h => e (Option.some.inj h).symm)] at hoa
        omega
    · rw [ht] at e
      have hoa := ho a
      by_cases ea : a = z
      · rw [ea]
        exact hmz
      · rw [if_neg (fun h => ea (Option.some.inj h).symm)] at hoa
        omega

/-! ## `sbrk`: only the caller's memory map -/

/-- What `Mm::sbrk` leaves alone besides the page-table code's state. -/
def SF (st x : Mm.St) : Prop :=
  x.TABLE = st.TABLE ∧ x.Process_strong = st.Process_strong ∧ x.Process_mm = st.Process_mm ∧
    x.stack.addr = st.stack.addr ∧ x.bufs.addr = st.bufs.addr ∧ x.Process_pid = st.Process_pid

theorem sbrk_j_sf {c : Mm.Ctx} {self : Mm.Mm} {old new ot nt : UInt64} {st0 st : Mm.St}
    {r : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St} (h0 : SF st0 st)
    (h : Mm.Mm.sbrk.j c self old new ot nt st = .ok r) : SF st0 r.2.2 := by
  unfold Mm.Mm.sbrk.j at h
  obtain ⟨t14, h14, h⟩ := Rust.bind_eq_ok h
  have c14 : CtlOk (fun x : Mm.Mm × UInt64 × Mm.St => SF st0 x.2.2)
      (fun x : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => SF st0 x.2.2) t14 := by
    refine loopDec_ok h14 h0 ?_
    intro x q hx hq
    rcases ite_ok hq with ⟨_, hq⟩ | ⟨_, hq⟩
    · obtain ⟨t4, _, hq⟩ := Rust.bind_eq_ok hq
      rcases res_ok hq with ⟨y, _, hq⟩ | ⟨e, _, hq⟩
      · obtain ⟨t9, _, hq⟩ := Rust.bind_eq_ok hq
        cases hq
        exact hx
      · obtain ⟨t8, h8, hq⟩ := Rust.bind_eq_ok hq
        have c8 : CtlOk (fun z : Mm.Mm × UInt64 × Mm.St => SF st0 z.2.2)
            (fun z : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => SF st0 z.2.2) t8 := by
          refine loopDec_ok h8 hx ?_
          intro z w hz hw
          rcases ite_ok hw with ⟨_, hw⟩ | ⟨_, hw⟩
          · obtain ⟨t5, _, hw⟩ := Rust.bind_eq_ok hw
            obtain ⟨t6, _, hw⟩ := Rust.bind_eq_ok hw
            cases hw
            exact hz
          · cases hw
            exact hz
        refine loopThen_ok (P := fun w : Rust.Ctl (Mm.Mm × UInt64 × Mm.St) (Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St) =>
          CtlOk (fun x : Mm.Mm × UInt64 × Mm.St => SF st0 x.2.2)
            (fun x : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => SF st0 x.2.2) w) hq c8 ?_ ?_
        · intro z w hz hw
          obtain ⟨t7, _, hw⟩ := Rust.bind_eq_ok hw
          cases hw
          exact hz
        · intro z w hz hw
          cases hw
          exact hz
    · cases hq
      exact hx
  refine loopThen_ok (P := fun x : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => SF st0 x.2.2) h c14 ?_ ?_
  · intro z w hz hw
    obtain ⟨t13, h13, hw⟩ := Rust.bind_eq_ok hw
    have c13 : CtlOk (fun x : Mm.Mm × UInt64 × Mm.St => SF st0 x.2.2)
        (fun x : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => SF st0 x.2.2) t13 := by
      refine loopDec_ok h13 hz ?_
      intro x q hx hq
      rcases ite_ok hq with ⟨_, hq⟩ | ⟨_, hq⟩
      · obtain ⟨t11, _, hq⟩ := Rust.bind_eq_ok hq
        obtain ⟨t12, _, hq⟩ := Rust.bind_eq_ok hq
        cases hq
        exact hx
      · cases hq
        exact hx
    refine loopThen_ok (P := fun x : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St => SF st0 x.2.2) hw c13 ?_ ?_
    · intro y v hy hv
      cases hv
      exact hy
    · intro y v hy hv
      cases hv
      exact hy
  · intro z w hz hw
    cases hw
    exact hz

/-- **`Mm::sbrk`** changes no process object and no buffer address, given
policy functions that keep them. -/
theorem sbrk_sf {c : Mm.Ctx} {σ : Sys} {mpp : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {ufa : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)} (hmpp : KOnly σ mpp) (hufa : ∀ n, KOnly σ (ufa n)) {m : Mm.Mm}
    {incr : UInt64} {st : Mm.St} {r : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St}
    (h : Mm.Mm.sbrk c mpp ufa m incr st = .ok r) : SF st r.2.2 := by
  have s0 : SF st st := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold Mm.Mm.sbrk at h
  rcases res_ok h with ⟨nw, _, h⟩ | ⟨e, _, h⟩
  · rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
      exact s0
    obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t1, _, h⟩ := Rust.bind_eq_ok h
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨t15, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t16, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t17, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t18, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t19, h19, h⟩ := Rust.bind_eq_ok h
      have o19 := hmpp _ _ h19
      have s19 : SF st t19.2 := ⟨o19.table, o19.strong, o19.mm, o19.stack, o19.bufs, o19.pid⟩
      obtain ⟨t21, h21, h⟩ := Rust.bind_eq_ok h
      have s21 : SF st t21.2 := by
        rcases ite_ok h21 with ⟨_, h21⟩ | ⟨_, h21⟩
        · cases h21
          exact s19
        · obtain ⟨t20, h20, h21⟩ := Rust.bind_eq_ok h21
          cases h21
          have o20 := hufa _ _ _ h20
          exact ⟨o20.table.trans s19.1, o20.strong.trans s19.2.1, o20.mm.trans s19.2.2.1, o20.stack.trans s19.2.2.2.1,
            o20.bufs.trans s19.2.2.2.2.1, o20.pid.trans s19.2.2.2.2.2⟩
      rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · cases h
        exact s21
      · exact sbrk_j_sf s21 h
    · exact sbrk_j_sf s0 h
  · cases h
    exact s0

/-! ## The `sbrk` arm: `Pre` again -/

theorem kernelBuf_others {σ0 σ : Sys} {p : Nat} {b : Rust.Slice} (ho : Others σ0 σ p) (hb : KernelBuf σ0 b) : KernelBuf σ b := by
  intro x h1 h2
  have hk := kernelBuf_kernel hb h1 h2
  obtain ⟨np, _, _⟩ := hb x h1 h2
  have ek : σ.owner (x / 4096) = .kernel := by
    rcases ho.chg (x / 4096) with e | e | e
    · rw [← e]
      exact hk
    · rw [hk] at e
      cases e
    · rw [hk] at e
      cases e
  refine ⟨fun hp => np ?_, fun q e => by rw [ek] at e; cases e, fun e => by rw [ek] at e; cases e⟩
  rcases hp with e | e | e | e
  · exact Or.inl (by rw [← ho.K]; exact e)
  · exact Or.inr (Or.inl (by rw [← ho.K]; exact e))
  · exact Or.inr (Or.inr (Or.inl (by rw [← ho.K]; exact e)))
  · rw [ek] at e
    cases e

theorem handle_others {σ0 σ : Sys} {p r : Nat} {P : Proc} {a : Mmu.AddressSpace} (ho : Others σ0 σ p) (hr : r ≠ p)
    (h : Mmu.Handle σ0 r P a) : Mmu.Handle σ r P a :=
  ⟨by rw [ho.procs r hr]; exact h.live, h.l1, h.asid, h.pages⟩

theorem handle_uniq {c : Mmu.Ctx} {σ : Sys} {st : Mmu.St} {s : State} {r r' : Nat} {P P' : Proc} {a : Mmu.AddressSpace}
    (hr : Mmu.Rel c σ st s) (h : Mmu.Handle σ r P a) (h' : Mmu.Handle σ r' P' a) : r = r' :=
  Mmu.handle_asid_inj hr h h' rfl

/-- After a run on `q`'s address space (`Reach`), the
calling process's new memory map written back: `Pre` again. -/
theorem pre_reach {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st st' : Mm.St} {m' : Mm.Mm}
    (E : Pre c σ s q p st) (hR : Reach c σ s st q m'.space st') (sf : SF st st') :
    ∃ σ' s', Steps σ s σ' s' ∧ Pre c σ' s' q p { st' with Process_mm := Rust.Field.set st'.Process_mm p (.some m') } := by
  obtain ⟨σ', P', l, _, hl, hs, hr, hh', ho, hfl⟩ := hR
  have httbr : (Mmu.after l s (mmuSt st')).sys.TTBR0_EL1 = s.sys.TTBR0_EL1 := noTtbr_ttbr0 _ s hl
  have hmm : ∀ a, a ≠ p → (Rust.Field.set st'.Process_mm p (.some m')) a = st.Process_mm a := fun a ha => by
    rw [Rust.Field.set_other _ _ ha, sf.2.2.1]
  have oth : ∀ a ma, a ≠ p → (Rust.Field.set st'.Process_mm p (.some m')) a = .some ma →
      ∃ r P, r ≠ q ∧ Mmu.Handle σ' r P ma.space := fun a ma ha e => by
    rw [hmm a ha] at e
    obtain ⟨r, P, hrq, hh⟩ := E.objs.other a ma ha e
    exact ⟨r, P, hrq, handle_others ho hrq hh⟩
  refine ⟨σ', _, hs, ⟨hr, fun mp hmp => ?_, fun i => ?_, ?_, ⟨oth, fun a b ma mb r P R hab ha hb h1 h2 => ?_⟩, ?_,
    hfl E.fl⟩⟩
  · have e : (Rust.Field.set st'.Process_mm p (.some m')) p = .some mp := hmp
    rw [Rust.Field.set_same] at e
    injection e with e
    subst e
    exact ⟨P', hh'⟩
  · show KernelBuf σ' ⟨st'.stack.addr i, 256⟩
    rw [sf.2.2.2.1]
    exact kernelBuf_others ho (E.stack i)
  · exact bufsK_others ho (bufsK_addr sf.2.2.2.2.1 E.bufs)
  · by_cases ea : a = p
    · subst ea
      have eb : b ≠ a := Ne.symm hab
      obtain ⟨rb, Pb, hrb, hhb⟩ := oth b mb eb hb
      have e : (Rust.Field.set st'.Process_mm a (.some m')) a = .some ma := ha
      rw [Rust.Field.set_same] at e
      injection e with e
      subst e
      exact hrb ((handle_uniq hr h2 hhb).symm.trans (handle_uniq hr h1 hh'))
    · by_cases eb : b = p
      · subst eb
        obtain ⟨ra, Pa, hra, hha⟩ := oth a ma ea ha
        have e : (Rust.Field.set st'.Process_mm b (.some m')) b = .some mb := hb
        rw [Rust.Field.set_same] at e
        injection e with e
        subst e
        exact hra ((handle_uniq hr h1 hha).symm.trans (handle_uniq hr h2 hh'))
      · have ha' : st.Process_mm a = .some ma := by rw [← hmm a ea]; exact ha
        have hb' : st.Process_mm b = .some mb := by rw [← hmm b eb]; exact hb
        obtain ⟨ra, Pa, hra, hha⟩ := E.objs.other a ma ea ha'
        obtain ⟨rb, Pb, hrb, hhb⟩ := E.objs.other b mb eb hb'
        have e1 : r = ra := handle_uniq hr h1 (handle_others ho hra hha)
        have e2 : r = rb := handle_uniq hr h2 (handle_others ho hrb hhb)
        rw [e1] at e2
        subst e2
        exact E.objs.inj a b ma mb ra Pa Pb hab ha' hb' hha hhb
  · unfold TtbrQ
    rw [httbr]
    rcases E.ttbr with hk | ⟨Q, hq, hQ⟩
    · exact Or.inl (by rw [hk, ho.K])
    · obtain ⟨Q', hq', ea, el⟩ := ho.pasid Q hq
      exact Or.inr ⟨Q', hq', by rw [hQ, ea, el]⟩

/-- **The `sbrk` arm of `dispatch`**: `Pre` again, and only the caller's
memory map changed. -/
theorem sbrk_life {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {mpp : Mm.St → Rust.Out (UInt64 × Mm.St)} {ufa : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)}
    (hmpp : ∀ x q, mpp x = .ok q → mmuSt q.2 = mmuSt x) (hufa : ∀ n x q, ufa n x = .ok q → mmuSt q.2 = mmuSt x)
    (hmppK : KOnly σ mpp) (hufaK : ∀ n, KOnly σ (ufa n))
    (E : Pre c σ s q p st) {m : Mm.Mm} (hm : st.Process_mm p = .some m) {incr : UInt64}
    {r1 : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St} (h : Mm.Mm.sbrk c mpp ufa m incr st = .ok r1) :
    ∃ σ' s', Steps σ s σ' s' ∧ Pre c σ' s' q p { r1.2.2 with Process_mm := Rust.Field.set r1.2.2.Process_mm p (Option.some r1.2.1) } ∧
      LifeW p st { r1.2.2 with Process_mm := Rust.Field.set r1.2.2.Process_mm p (Option.some r1.2.1) } .none := by
  obtain ⟨P, hh⟩ := E.mm m hm
  obtain ⟨rr, m', st'⟩ := r1
  have hR := sbrk_reach hc hmpp hufa E.rel hh h
  have sf := sbrk_sf hmppK hufaK h
  obtain ⟨σ', s', hs, E'⟩ := pre_reach E hR sf
  refine ⟨σ', s', hs, E', ⟨fun k => by show KeysNodup st'.TABLE; rw [sf.1]; exact k, fun a => ?_, fun a e => ?_,
    fun a e => by cases e, fun a ha _ => Or.inl ?_, fun _ => ⟨m', Rust.Field.set_same _ _ _⟩,
    fun a _ => by show st'.Process_pid a = _; rw [sf.2.2.2.2.2],
    fun _ k a e => Or.inl (by rw [← sf.1]; exact e), fun a e => by cases e⟩⟩
  · show st'.Process_strong a + _ = st.Process_strong a + occ a (Rust.mapValues st'.TABLE) + 0
    rw [sf.1, sf.2.1]
    rfl
  · have e' : occ a (Rust.mapValues st'.TABLE) < occ a (Rust.mapValues st.TABLE) := e
    rw [sf.1] at e'
    exact absurd e' (Nat.lt_irrefl _)
  · show (Rust.Field.set st'.Process_mm p (.some m')) a = _
    rw [Rust.Field.set_other _ _ ha, sf.2.2.1]

/-! ## The `spawn` arm: the new process -/

/-- What `dispatch` re-establishes for the calling process (`Pre` without
the run's buffer addresses, which the next run gives again). -/
structure Post (c : Mm.Ctx) (σ : Sys) (s : State) (q : Nat) (p : UInt64) (st : Mm.St) : Prop where
  rel : Mmu.Rel c.mmu σ (mmuSt st) s
  mm : MmOk σ q p st
  objs : Objs σ q p st
  ttbr : TtbrQ σ q s
  fl : FL c st

theorem Pre.post {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St} (E : Pre c σ s q p st) :
    Post c σ s q p st :=
  ⟨E.rel, E.mm, E.objs, E.ttbr, E.fl⟩

/-- The end of `spawn` from a state in `Pre`, with the address space `pn`
fresh: `Post` again, and `LifeW` with the new process (if its thread was
made). -/
theorem spawn_post {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {cur st' : Mm.St} {pn : Nat}
    (hb : c.mmu.BOOT_L1.toNat ≠ 0) (E : Pre c σ s q p cur) (hfresh : σ.procs pn = .none)
    (hself : 2 ≤ cur.Process_strong p) (hmmp : ∃ m, cur.Process_mm p = .some m) (h : SpEnd c σ s cur pn st') :
    ∃ σ' s' new, Steps σ s σ' s' ∧ Post c σ' s' q p st' ∧ LifeW p cur st' new := by
  obtain ⟨new, fr, hcase⟩ := h
  obtain ⟨hk, hc, hg, hfz, hm, hpd, htb, hin⟩ := fr
  have run : ∃ σ' s', Steps σ s σ' s' ∧ Mmu.Rel c.mmu σ' (mmuSt st') s' ∧ s'.sys.TTBR0_EL1 = s.sys.TTBR0_EL1 ∧
      Grow σ σ' pn ∧ (c.mmu.BOOT_L1.toNat ≠ 0 → FL c cur → FL c st') ∧
      (∀ a m, new = .some a → st'.Process_mm a = .some m → ∃ P, Mmu.Handle σ' pn P m.space) ∧
      (∀ a, new = .some a → ∃ m, st'.Process_mm a = .some m) := by
    rcases hcase with ⟨en, σ', s', hs, hr, ht, hgr, hf⟩ | ⟨a, m, en, hma, hl⟩
    · exact ⟨σ', s', hs, hr, ht, hgr, hf, fun a m e => by rw [en] at e; cases e, fun a e => by rw [en] at e; cases e⟩
    · obtain ⟨σ', s', P, hs, hr, ht, hgr, hf, hh⟩ := live_doneH hl
      refine ⟨σ', s', hs, hr, ht, hgr, hf, fun a' m' e hm' => ?_, fun a' e => ?_⟩
      · rw [en] at e
        injection e with e
        subst e
        rw [hma] at hm'
        injection hm' with e2
        subst e2
        exact ⟨P, hh⟩
      · rw [en] at e
        injection e with e
        subst e
        exact ⟨m, hma⟩
  obtain ⟨σ', s', hs, hr, ht, hgr, hf, hnew, hnm⟩ := run
  obtain ⟨mp, hmp⟩ := hmmp
  obtain ⟨Pq, hq⟩ := E.mm mp hmp
  have hqpn : q ≠ pn := fun e => by
    have := hq.live
    rw [e, hfresh] at this
    cases this
  have hnp : new ≠ .some p := fun e => by
    have := hfz p e
    rw [this] at hself
    exact absurd hself (by decide)
  -- An old object's handle (in `σ`, of a live address space) stays valid.
  have hold : ∀ r P a, Mmu.Handle σ r P a → Mmu.Handle σ' r P a := fun r P a h => by
    have hr' : r ≠ pn := fun e => by
      have := h.live
      rw [e, hfresh] at this
      cases this
    exact ⟨by rw [hgr.procs r hr']; exact h.live, h.l1, h.asid, h.pages⟩
  have hstrong : ∀ b, cur.Process_strong b ≤ st'.Process_strong b ∨ new = .some b := by
    intro b
    by_cases e : new = .some b
    · exact Or.inr e
    · have h1 := hc b
      have h2 := hg b
      rw [if_neg e] at h1
      exact Or.inl (by omega)
  have hmold : ∀ b mb, new ≠ .some b → st'.Process_mm b = .some mb → cur.Process_mm b = .some mb := by
    intro b mb hb e
    rcases hm b hb with e1 | ⟨e1, _⟩
    · rw [← e1]
      exact e
    · rw [e1] at e
      cases e
  have hpm : st'.Process_mm p = cur.Process_mm p := by
    rcases hm p hnp with e1 | ⟨_, e2⟩
    · exact e1
    · rcases hstrong p with e3 | e3
      · rw [e2] at e3
        exact absurd (Nat.le_trans hself e3) (by decide)
      · exact absurd e3 hnp
  -- Every object's memory map: an old one's handle, or the new one's (`pn`).
  have hany : ∀ b mb, st'.Process_mm b = .some mb → (∃ r P, r ≠ pn ∧ Mmu.Handle σ r P mb.space ∧ cur.Process_mm b = .some mb) ∨
      (new = .some b ∧ ∃ P, Mmu.Handle σ' pn P mb.space) := by
    intro b mb e
    by_cases eb : new = .some b
    · exact Or.inr ⟨eb, hnew b mb eb e⟩
    · have e' := hmold b mb eb e
      by_cases bp : b = p
      · subst bp
        rw [hmp] at e'
        injection e' with e2
        subst e2
        exact Or.inl ⟨q, Pq, hqpn, hq, hmp⟩
      · obtain ⟨r, P, _, hh⟩ := E.objs.other b mb bp e'
        have hr' : r ≠ pn := fun e3 => by
          have := hh.live
          rw [e3, hfresh] at this
          cases this
        exact Or.inl ⟨r, P, hr', hh, e'⟩
  refine ⟨σ', s', new, hs, ⟨hr, fun m hm' => ?_, ⟨fun a ma ha hma => ?_, fun a b ma mb r P R hab ha hb h1 h2 => ?_⟩, ?_,
    hf hb E.fl⟩, ⟨hk, hc, fun a e => ?_, hfz, fun a ha hn => hm a hn, fun _ => ⟨mp, by rw [hpm]; exact hmp⟩, hpd, htb,
      fun a e => ⟨hin a e, hnm a e⟩⟩⟩
  · rw [hpm, hmp] at hm'
    injection hm' with e
    subst e
    exact ⟨Pq, hold q Pq _ hq⟩
  · rcases hany a ma hma with ⟨r, P, _, hh, e⟩ | ⟨_, P, hh⟩
    · obtain ⟨r', P', hr', hh'⟩ := E.objs.other a ma ha e
      exact ⟨r', P', hr', hold r' P' _ hh'⟩
    · exact ⟨pn, P, Ne.symm hqpn, hh⟩
  · rcases hany a ma ha with ⟨ra, Pa, _, hha, ea⟩ | ⟨ena, Pa, hha⟩ <;>
      rcases hany b mb hb with ⟨rb, Pb, _, hhb, eb⟩ | ⟨enb, Pb, hhb⟩
    · have e1 : r = ra := handle_uniq hr h1 (hold ra Pa _ hha)
      have e2 : r = rb := handle_uniq hr h2 (hold rb Pb _ hhb)
      have e3 : rb = ra := e2.symm.trans e1
      rw [e3] at hhb
      exact E.objs.inj a b ma mb ra Pa Pb hab ea eb hha hhb
    · have e1 : r = ra := handle_uniq hr h1 (hold ra Pa _ hha)
      have e2 : r = pn := handle_uniq hr h2 hhb
      have hra : ra ≠ pn := fun e3 => by
        have := hha.live
        rw [e3, hfresh] at this
        cases this
      exact hra (e1.symm.trans e2)
    · have e1 : r = pn := handle_uniq hr h1 hha
      have e2 : r = rb := handle_uniq hr h2 (hold rb Pb _ hhb)
      have hrb : rb ≠ pn := fun e3 => by
        have := hhb.live
        rw [e3, hfresh] at this
        cases this
      exact hrb (e2.symm.trans e1)
    · rw [ena] at enb
      injection enb with e
      exact hab e
  · unfold TtbrQ
    rw [ht]
    rcases E.ttbr with hk' | ⟨Q, hQ, hQt⟩
    · exact Or.inl (by rw [hk', hgr.K])
    · have hq' : q ≠ pn := hqpn
      exact Or.inr ⟨Q, by rw [hgr.procs q hq']; exact hQ, hQt⟩
  · have := hg a
    omega

theorem sys_spawn_life {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {clone_FdTable : Mm.FdTable → Mm.St → Rust.Out (Mm.FdTable × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {FdTable_new : Mm.St → Rust.Out (Mm.FdTable × Mm.St)}
    {FdTable_get : Mm.FdTable → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {FdTable_set : Mm.FdTable → UInt64 → UInt64 → Mm.St →
      Rust.Out (Rust.Result (Option UInt64) Mm.Errno × Mm.FdTable × Mm.St)}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {group_in_session : UInt32 → UInt32 → Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_sid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {user_frames_available : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {drop_SpawnOptions : Mm.SpawnOptions → Mm.St → Rust.Out (Unit × Mm.St)}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {alloc_pid : List (UInt32 × UInt64) → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_killed : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)}
    {FdTable_clear : Mm.FdTable → Mm.St → Rust.Out (List UInt64 × Mm.FdTable × Mm.St)}
    {builder_stack_size : Nat → UInt64 → Mm.St → Rust.Out (Nat × Mm.St)}
    {builder_name : Nat → List UInt8 → Mm.St → Rust.Out (Nat × Mm.St)}
    {builder_new : Mm.St → Rust.Out (Nat × Mm.St)}
    {builder_cpu : Nat → UInt64 → Mm.St → Rust.Out (Nat × Mm.St)}
    {Builder_spawn_process_main : Nat → UInt64 → Mm.TrapFrame → Mm.St → Rust.Out (Rust.Result Nat Unit × Mm.St)}
    {join_handle_thread : Nat → Mm.St → Rust.Out (Nat × Mm.St)}
    {set_session : UInt32 → Mm.St → Rust.Out (Unit × Mm.St)}
    {Output_file : Mm.Output → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {File_console : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {resolve_program : List UInt8 → List UInt8 → Mm.St → Rust.Out (Rust.Result (List UInt8 × UInt64) Mm.Errno × Mm.St)}
    {Inode_with_data : UInt64 → Mm.St → Rust.Out (Rust.Result Rust.Slice Mm.Errno × Mm.St)}
    {drop_Inode : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {u16_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt16 Mm.Errno × Mm.St)}
    {u64_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {u32_at : Rust.Slice → UInt64 → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St)}
    {path argv attr : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (hb : c.mmu.BOOT_L1.toNat ≠ 0) (E : Pre c σ s q p st) (hself : 2 ≤ st.Process_strong p)
    (hmmp : ∃ m, st.Process_mm p = .some m) (hclone_FdTable : ∀ a, KOnly σ (clone_FdTable a))
    (hdrop_FdTable : ∀ a, KOnly σ (drop_FdTable a)) (hFdTable_new : KOnly σ FdTable_new)
    (hFdTable_get : ∀ a b, KOnly σ (FdTable_get a b)) (hFdTable_set : ∀ a b d, KOnlyM σ (FdTable_set a b d))
    (hdrop_File : ∀ a, KOnly σ (drop_File a)) (hProcess_pgid : ∀ a, KOnly σ (Process_pgid a))
    (hgroup_in_session : ∀ a b, KOnly σ (group_in_session a b)) (hProcess_sid : ∀ a, KOnly σ (Process_sid a))
    (huser_frames_available : ∀ a, KOnly σ (user_frames_available a)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    (hdrop_SpawnOptions : ∀ a, KOnlyR c (drop_SpawnOptions a)) (hclone_FdTableR : ∀ a, KOnlyR c (clone_FdTable a))
    (hdrop_FdTableR : ∀ a, KOnlyR c (drop_FdTable a)) (hProcess_parent : ∀ a, KOnlyR c (Process_parent a))
    (halloc_pid : AllocOkR c alloc_pid) (hProcess_killed : ∀ a, KOnlyR c (Process_killed a))
    (hProcess_pgidR : ∀ a, KOnlyR c (Process_pgid a)) (hProcess_status : ∀ a, KOnlyR c (Process_status a))
    (hFdTable_clear : ∀ a, KOnlyRM c (FdTable_clear a)) (hdrop_FileR : ∀ a, KOnlyR c (drop_File a))
    (hbuilder_stack_size : ∀ a b, KOnlyR c (builder_stack_size a b)) (hbuilder_name : ∀ a b, KOnlyR c (builder_name a b))
    (hbuilder_new : KOnlyR c builder_new) (hbuilder_cpu : ∀ a b, KOnlyR c (builder_cpu a b))
    (hBuilder_spawn_process_main : ∀ a b d, KOnlyR c (Builder_spawn_process_main a b d))
    (hjoin_handle_thread : ∀ a, KOnlyR c (join_handle_thread a)) (hset_session : ∀ a, KOnlyR c (set_session a))
    (hFdTable_newR : KOnlyR c FdTable_new) (hOutput_file : ∀ a, KOnlyR c (Output_file a))
    (hFdTable_setR : ∀ a b d, KOnlyRM c (FdTable_set a b d)) (hFile_console : KOnlyR c File_console)
    (hresolve_program : ∀ a b, KOnlyR c (resolve_program a b)) (hInode_with_data : ∀ a, KOnlyR c (Inode_with_data a))
    (hdrop_Inode : ∀ a, KOnlyR c (drop_Inode a)) (hu16_at : PureB u16_at) (hu64_at : PureB u64_at)
    (hu32_at : PureB u32_at)
    (h : Mm.sys_spawn c clone_FdTable drop_FdTable FdTable_new FdTable_get FdTable_set drop_File Process_pgid
      group_in_session Process_sid user_frames_available Process_pid drop_SpawnOptions Process_parent alloc_pid
      Process_killed Process_status FdTable_clear builder_stack_size builder_name builder_new builder_cpu
      Builder_spawn_process_main join_handle_thread set_session Output_file File_console resolve_program Inode_with_data
      drop_Inode u16_at u64_at u32_at p path argv attr st = .ok r) :
    ∃ σ' s' new, Steps σ s σ' s' ∧ Post c σ' s' q p r.2 ∧ LifeW p st r.2 new := by
  rcases sys_spawn_split E hclone_FdTable hdrop_FdTable hFdTable_new hFdTable_get hFdTable_set hdrop_File hProcess_pgid
      hgroup_in_session hProcess_sid huser_frames_available hProcess_pid h with k | ⟨cur, img, args, opts, t, k, _, hs, e⟩
  · obtain ⟨hs, _⟩ := uk_steps E.rel k.w
    exact ⟨σ, _, .none, hs, (pre_uk E k.w).post, lifeW_uk k⟩
  · obtain ⟨hs1, _⟩ := uk_steps E.rel k.w
    obtain ⟨pn, hfresh⟩ := free_pn E.rel.good.inv
    have E1 := pre_uk E k.w
    have hend := spawn_end hc hdrop_SpawnOptions hclone_FdTableR hdrop_FdTableR
      hProcess_parent halloc_pid hProcess_killed hProcess_pgidR hProcess_status hFdTable_clear hdrop_FileR hbuilder_stack_size
      hbuilder_name hbuilder_new hbuilder_cpu hBuilder_spawn_process_main hjoin_handle_thread hset_session hFdTable_newR
      hOutput_file hFdTable_setR hFile_console hresolve_program hInode_with_data hdrop_Inode hu16_at hu64_at hu32_at E1.rel
      hfresh E1.bufs hs
    obtain ⟨mp, hmp⟩ := hmmp
    obtain ⟨σ', s', new, hs2, P2, L2⟩ := spawn_post hb E1 hfresh (by rw [k.strong]; exact hself)
      ⟨mp, by rw [k.mm]; exact hmp⟩ hend
    rw [e]
    refine ⟨σ', s', new, Mmu.steps_trans hs1 hs2, P2, ?_⟩
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := L2
    refine ⟨fun hk => l1 (by rw [k.table]; exact hk), fun a => ?_, fun a ha => ?_, fun a ha => ?_, fun a h1 h2 => ?_,
      fun _ => l6 ⟨mp, by rw [k.mm]; exact hmp⟩, fun a ha => ?_, fun hk k' a ha => ?_, l9⟩
    · rw [← k.table, ← k.strong]
      exact l2 a
    · rw [← k.table] at ha
      rw [← k.mm]
      exact l3 a ha
    · rw [← k.strong]
      exact l4 a ha
    · rw [← k.mm]
      exact l5 a h1 h2
    · rw [← k.pid]
      exact l7 a (by rw [k.strong]; exact ha)
    · rw [← k.table]
      exact l8 (by rw [k.table]; exact hk) k' a ha

/-! ## `dispatch` -/

theorem life_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st st' : Mm.St} (E : Pre c σ s q p st)
    (k : UK σ q st st') : ∃ σ' s' new, Steps σ s σ' s' ∧ Post c σ' s' q p st' ∧ LifeW p st st' new :=
  ⟨σ, _, .none, (uk_steps E.rel k.w).1, (pre_uk E k.w).post, lifeW_uk k⟩

theorem life_wait {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st st' : Mm.St} (E : Pre c σ s q p st)
    (k : UKW σ q st st') (w : WRes st st') (hmmp : ∃ m, st.Process_mm p = .some m) :
    ∃ σ' s' new, Steps σ s σ' s' ∧ Post c σ' s' q p st' ∧ LifeW p st st' new :=
  ⟨σ, _, .none, (uk_steps E.rel k).1, (pre_uk E k).post, lifeW_wres w hmmp⟩

theorem life_ran {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st st' : Mm.St} (R : Ran c σ s q p st')
    (F : FrP st st.Process_strong st') (hself : 2 ≤ st.Process_strong p) :
    ∃ σ' s' new, Steps σ s σ' s' ∧ Post c σ' s' q p st' ∧ LifeW p st st' new := by
  obtain ⟨σ', s', hs, E', _⟩ := R
  exact ⟨σ', s', .none, hs, E'.post, lifeW_frP F hself⟩

/-- **`dispatch` and the process lifecycle**: every run of `dispatch` that
returns, from `Pre` (with the free list), with the calling process's object
referenced by its thread and the table (`hself`), the table's keys distinct
(`hkeys`) and its memory map present (`hmmp`), is a run of accepted `Steps`
to a state where the calling process's invariants hold again (`Post`:
`Mmu.Rel`, the free list, `TTBR0_EL1` the kernel's or its own, every memory
map the handle of a live address space, no two the same) and the process
objects changed only as `LifeW` says (the new process of a `spawn`,
references taken and given back, a reaped zombie). The contracts are
`dispatch_done`'s, with `max_process_pages` `KOnly` too. -/
theorem dispatch_life {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {Process_fd : UInt64 → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {File_write : UInt64 → Rust.Slice → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {File_read_as : UInt64 → Rust.Slice → (Option UInt32) → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {normalize : (List UInt8) → (List UInt8) → Mm.St → Rust.Out ((Rust.Result (List UInt8) Mm.Errno) × Mm.St)}
    {lookup : (List UInt8) → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {Inode_kind : UInt64 → Mm.St → Rust.Out (Mm.Kind × Mm.St)}
    {drop_Inode : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {is_read_only : (List UInt8) → Mm.St → Rust.Out (Bool × Mm.St)}
    {«open» : (List UInt8) → UInt32 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {FdTable_insert : Mm.FdTable → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.FdTable × Mm.St)}
    {FdTable_remove : Mm.FdTable → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.FdTable × Mm.St)}
    {File_readdir_peek : UInt64 → Mm.St → Rust.Out ((Rust.Result (Option (UInt64 × Mm.Kind × (List UInt8))) Mm.Errno) × Mm.St)}
    {File_readdir_advance : UInt64 → UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {clone_FdTable : Mm.FdTable → Mm.St → Rust.Out (Mm.FdTable × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)}
    {FdTable_new : Mm.St → Rust.Out (Mm.FdTable × Mm.St)}
    {FdTable_get : Mm.FdTable → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {FdTable_set : Mm.FdTable → UInt64 → UInt64 → Mm.St → Rust.Out ((Rust.Result (Option UInt64) Mm.Errno) × Mm.FdTable × Mm.St)}
    {group_in_session : UInt32 → UInt32 → Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_sid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {user_frames_available : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {drop_SpawnOptions : Mm.SpawnOptions → Mm.St → Rust.Out (Unit × Mm.St)}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {alloc_pid : (List (UInt32 × UInt64)) → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_killed : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out ((Option UInt32) × Mm.St)}
    {FdTable_clear : Mm.FdTable → Mm.St → Rust.Out ((List UInt64) × Mm.FdTable × Mm.St)}
    {builder_stack_size : Nat → UInt64 → Mm.St → Rust.Out (Nat × Mm.St)}
    {builder_name : Nat → (List UInt8) → Mm.St → Rust.Out (Nat × Mm.St)}
    {builder_new : Mm.St → Rust.Out (Nat × Mm.St)}
    {builder_cpu : Nat → UInt64 → Mm.St → Rust.Out (Nat × Mm.St)}
    {Builder_spawn_process_main : Nat → UInt64 → Mm.TrapFrame → Mm.St → Rust.Out ((Rust.Result Nat Unit) × Mm.St)}
    {join_handle_thread : Nat → Mm.St → Rust.Out (Nat × Mm.St)}
    {set_session : UInt32 → Mm.St → Rust.Out (Unit × Mm.St)}
    {Output_file : Mm.Output → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {File_console : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {resolve_program : (List UInt8) → (List UInt8) → Mm.St → Rust.Out ((Rust.Result ((List UInt8) × UInt64) Mm.Errno) × Mm.St)}
    {Inode_with_data : UInt64 → Mm.St → Rust.Out ((Rust.Result Rust.Slice Mm.Errno) × Mm.St)}
    {u16_at : Rust.Slice → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt16 Mm.Errno) × Mm.St)}
    {u64_at : Rust.Slice → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {u32_at : Rust.Slice → UInt64 → Mm.St → Rust.Out ((Rust.Result UInt32 Mm.Errno) × Mm.St)}
    {EXITED_block : Mm.St → Rust.Out (Unit × Mm.St)}
    {EXITED_interrupted : Mm.St → Rust.Out (Bool × Mm.St)}
    {find : UInt32 → Mm.St → Rust.Out ((Option UInt64) × Mm.St)}
    {kill : UInt32 → Mm.St → Rust.Out ((Rust.Result Unit Mm.Errno) × Mm.St)}
    {checked_add : UInt64 → Nat → Mm.St → Rust.Out ((Option UInt64) × Mm.St)}
    {now : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {sleep_interruptible : Nat → Mm.St → Rust.Out ((Rust.Result Unit Unit) × Mm.St)}
    {yield_now : Mm.St → Rust.Out (Unit × Mm.St)}
    {max_process_pages : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {pipe : Mm.St → Rust.Out ((Rust.Result (UInt64 × UInt64) Mm.Errno) × Mm.St)}
    {uptime : Mm.St → Rust.Out (Nat × Mm.St)}
    {list : Mm.St → Rust.Out ((List UInt64) × Mm.St)}
    {Process_state : UInt64 → Mm.St → Rust.Out (UInt8 × Mm.St)}
    {Process_cpu : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {Process_cpus_ran : UInt64 → Mm.St → Rust.Out (UInt8 × Mm.St)}
    {Process_syscall : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_cpu_time : UInt64 → Mm.St → Rust.Out (Nat × Mm.St)}
    {Process_open_fds : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {Process_name : UInt64 → Mm.St → Rust.Out ((List UInt8) × Mm.St)}
    {current_cpu : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {session : Mm.St → Rust.Out (UInt32 × Mm.St)}
    {foreground : Mm.St → Rust.Out (UInt32 × Mm.St)}
    {foreground_setter : Mm.St → Rust.Out (UInt32 × Mm.St)}
    {set_foreground_by : UInt32 → UInt32 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {stats : Mm.St → Rust.Out (Mm.KernelStats × Mm.St)}
    {os_stats : Mm.St → Rust.Out (Mm.OsStats × Mm.St)}
    {KernelStats_cpus_online : Mm.KernelStats → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {unlink : (List UInt8) → Mm.St → Rust.Out ((Rust.Result Unit Mm.Errno) × Mm.St)}
    {mkdir : (List UInt8) → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {Inode_size : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {File_kind : UInt64 → Mm.St → Rust.Out (Mm.FileKind × Mm.St)}
    {set_raw_as : Bool → UInt32 → Mm.St → Rust.Out ((Rust.Result Unit Mm.Errno) × Mm.St)}
    {File_available : UInt64 → Mm.St → Rust.Out ((Rust.Result UInt64 Mm.Errno) × Mm.St)}
    {boot_info : Mm.St → Rust.Out (Mm.BootInfo × Mm.St)}
    (hb : c.mmu.BOOT_L1.toNat ≠ 0) (E : Pre c σ s q p st) (hself : 2 ≤ st.Process_strong p) (hkeys : KeysNodup st.TABLE)
    (hmmp : ∃ m, st.Process_mm p = .some m) (hmax_process_pagesK : KOnly σ max_process_pages)
    (hProcess_fd : ∀ a0 a1, KOnly σ (Process_fd a0 a1))
    (hFile_write : ∀ a0 a1, KOnly σ (File_write a0 a1))
    (hdrop_File : ∀ a0, KOnly σ (drop_File a0))
    (hFile_read_as : ∀ a0 a1 a2, KOnly σ (File_read_as a0 a1 a2))
    (hProcess_pgid : ∀ a0, KOnly σ (Process_pgid a0))
    (hnormalize : ∀ a0 a1, KOnly σ (normalize a0 a1))
    (hlookup : ∀ a0, KOnly σ (lookup a0))
    (hInode_kind : ∀ a0, KOnly σ (Inode_kind a0))
    (hdrop_Inode : ∀ a0, KOnly σ (drop_Inode a0))
    (his_read_only : ∀ a0, KOnly σ (is_read_only a0))
    (hopen : ∀ a0 a1, KOnly σ («open» a0 a1))
    (hFdTable_insert : ∀ a0 a1, KOnlyM σ (FdTable_insert a0 a1))
    (hFdTable_remove : ∀ a0 a1, KOnlyM σ (FdTable_remove a0 a1))
    (hFile_readdir_peek : ∀ a0, KOnly σ (File_readdir_peek a0))
    (hFile_readdir_advance : ∀ a0 a1, KOnly σ (File_readdir_advance a0 a1))
    (hclone_FdTable : ∀ a0, KOnly σ (clone_FdTable a0))
    (hdrop_FdTable : ∀ a0, KOnly σ (drop_FdTable a0))
    (hFdTable_new : KOnly σ (FdTable_new))
    (hFdTable_get : ∀ a0 a1, KOnly σ (FdTable_get a0 a1))
    (hFdTable_set : ∀ a0 a1 a2, KOnlyM σ (FdTable_set a0 a1 a2))
    (hgroup_in_session : ∀ a0 a1, KOnly σ (group_in_session a0 a1))
    (hProcess_sid : ∀ a0, KOnly σ (Process_sid a0))
    (huser_frames_available' : ∀ n x q, user_frames_available n x = .ok q → mmuSt q.2 = mmuSt x)
    (huser_frames_available : ∀ a0, KOnly σ (user_frames_available a0))
    (hProcess_pid : ∀ a0, KOnly σ (Process_pid a0))
    (hProcess_parent : ∀ a0, KOnly σ (Process_parent a0))
    (hProcess_status : StatusOk σ Process_status)
    (hdrop_SpawnOptions : ∀ a, KOnlyR c (drop_SpawnOptions a)) (hclone_FdTableR : ∀ a, KOnlyR c (clone_FdTable a))
    (hdrop_FdTableR : ∀ a, KOnlyR c (drop_FdTable a)) (hProcess_parentR : ∀ a, KOnlyR c (Process_parent a))
    (halloc_pid : AllocOkR c alloc_pid) (hProcess_killed : ∀ a, KOnlyR c (Process_killed a))
    (hProcess_pgidR : ∀ a, KOnlyR c (Process_pgid a)) (hProcess_statusR : ∀ a, KOnlyR c (Process_status a))
    (hFdTable_clear : ∀ a, KOnlyRM c (FdTable_clear a)) (hdrop_FileR : ∀ a, KOnlyR c (drop_File a))
    (hbuilder_stack_size : ∀ a b, KOnlyR c (builder_stack_size a b)) (hbuilder_name : ∀ a b, KOnlyR c (builder_name a b))
    (hbuilder_new : KOnlyR c builder_new) (hbuilder_cpu : ∀ a b, KOnlyR c (builder_cpu a b))
    (hBuilder_spawn_process_main : ∀ a b d, KOnlyR c (Builder_spawn_process_main a b d))
    (hjoin_handle_thread : ∀ a, KOnlyR c (join_handle_thread a)) (hset_session : ∀ a, KOnlyR c (set_session a))
    (hFdTable_newR : KOnlyR c FdTable_new) (hOutput_file : ∀ a, KOnlyR c (Output_file a))
    (hFdTable_setR : ∀ a b d, KOnlyRM c (FdTable_set a b d)) (hFile_console : KOnlyR c File_console)
    (hresolve_program : ∀ a b, KOnlyR c (resolve_program a b)) (hInode_with_data : ∀ a, KOnlyR c (Inode_with_data a))
    (hdrop_InodeR : ∀ a, KOnlyR c (drop_Inode a)) (hu16_at : PureB u16_at) (hu64_at : PureB u64_at)
    (hu32_at : PureB u32_at)
    (hEXITED_block : KOnly σ EXITED_block) (hEXITED_interrupted : KOnly σ EXITED_interrupted)
    (hfind : FindOk σ find)
    (hkill : ∀ a0, KOnly σ (kill a0))
    (hchecked_add : ∀ a0 a1, KOnly σ (checked_add a0 a1))
    (hnow : KOnly σ (now))
    (hsleep_interruptible : ∀ a0, KOnly σ (sleep_interruptible a0))
    (hyield_now : KOnly σ (yield_now))
    (hmax_process_pages : ∀ x q, max_process_pages x = .ok q → mmuSt q.2 = mmuSt x)
    (hpipe : KOnly σ (pipe))
    (huptime : KOnly σ (uptime))
    (hlist : ListOk σ list)
    (hProcess_state : ∀ a0, KOnly σ (Process_state a0))
    (hProcess_cpu : ∀ a0, KOnly σ (Process_cpu a0))
    (hProcess_cpus_ran : ∀ a0, KOnly σ (Process_cpus_ran a0))
    (hProcess_syscall : ∀ a0, KOnly σ (Process_syscall a0))
    (hProcess_cpu_time : ∀ a0, KOnly σ (Process_cpu_time a0))
    (hProcess_open_fds : ∀ a0, KOnly σ (Process_open_fds a0))
    (hProcess_name : ∀ a0, KOnly σ (Process_name a0))
    (hcurrent_cpu : KOnly σ (current_cpu))
    (hsession : KOnly σ (session))
    (hforeground : KOnly σ (foreground))
    (hforeground_setter : KOnly σ (foreground_setter))
    (hset_foreground_by : ∀ a0 a1, KOnly σ (set_foreground_by a0 a1))
    (hstats : KOnly σ (stats))
    (hos_stats : KOnly σ (os_stats))
    (hKernelStats_cpus_online : ∀ a0, KOnly σ (KernelStats_cpus_online a0))
    (hunlink : ∀ a0, KOnly σ (unlink a0))
    (hmkdir : ∀ a0, KOnly σ (mkdir a0))
    (hInode_size : ∀ a0, KOnly σ (Inode_size a0))
    (hFile_kind : ∀ a0, KOnly σ (File_kind a0))
    (hset_raw_as : ∀ a0 a1, KOnly σ (set_raw_as a0 a1))
    (hFile_available : ∀ a0, KOnly σ (File_available a0))
    (hboot_info : KOnly σ (boot_info))
    {f : UInt64} {r : Mm.Action × Mm.St}
    (h : Mm.dispatch c Process_fd File_write drop_File File_read_as Process_pgid normalize lookup Inode_kind drop_Inode is_read_only «open» FdTable_insert FdTable_remove File_readdir_peek File_readdir_advance clone_FdTable drop_FdTable FdTable_new FdTable_get FdTable_set group_in_session Process_sid user_frames_available Process_pid drop_SpawnOptions Process_parent alloc_pid Process_killed Process_status FdTable_clear builder_stack_size builder_name builder_new builder_cpu Builder_spawn_process_main join_handle_thread set_session Output_file File_console resolve_program Inode_with_data u16_at u64_at u32_at EXITED_block EXITED_interrupted find kill checked_add now sleep_interruptible yield_now max_process_pages pipe uptime list Process_state Process_cpu Process_cpus_ran Process_syscall Process_cpu_time Process_open_fds Process_name current_cpu session foreground foreground_setter set_foreground_by stats os_stats KernelStats_cpus_online unlink mkdir Inode_size File_kind set_raw_as File_available boot_info p f st = .ok r) :
    ∃ σ' s' new, Steps σ s σ' s' ∧ Post c σ' s' q p r.2 ∧ LifeW p st r.2 new := by
  unfold Mm.dispatch at h
  obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact life_uk E (uk_refl σ q st)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_write_uk E (hProcess_fd := hProcess_fd) (hFile_write := hFile_write) (hdrop_File := hdrop_File) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_read_uk E (hProcess_fd := hProcess_fd) (hFile_read_as := hFile_read_as) (hProcess_pgid := hProcess_pgid) (hdrop_File := hdrop_File) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_open_uk E (hnormalize := hnormalize) (hlookup := hlookup) (hInode_kind := hInode_kind) (hdrop_Inode := hdrop_Inode) (his_read_only := his_read_only) (hopen := hopen) (hFdTable_insert := hFdTable_insert) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_close_uk E (hFdTable_remove := hFdTable_remove) (hdrop_File := hdrop_File) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_readdir_uk E (hProcess_fd := hProcess_fd) (hFile_readdir_peek := hFile_readdir_peek) (hdrop_File := hdrop_File) (hFile_readdir_advance := hFile_readdir_advance) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact sys_spawn_life hc hb E hself hmmp (hclone_FdTable := hclone_FdTable) (hdrop_FdTable := hdrop_FdTable) (hFdTable_new := hFdTable_new) (hFdTable_get := hFdTable_get) (hFdTable_set := hFdTable_set) (hdrop_File := hdrop_File) (hProcess_pgid := hProcess_pgid) (hgroup_in_session := hgroup_in_session) (hProcess_sid := hProcess_sid) (huser_frames_available := huser_frames_available) (hProcess_pid := hProcess_pid) (hdrop_SpawnOptions := hdrop_SpawnOptions) (hclone_FdTableR := hclone_FdTableR) (hdrop_FdTableR := hdrop_FdTableR) (hProcess_parent := hProcess_parentR) (halloc_pid := halloc_pid) (hProcess_killed := hProcess_killed) (hProcess_pgidR := hProcess_pgidR) (hProcess_status := hProcess_statusR) (hFdTable_clear := hFdTable_clear) (hdrop_FileR := hdrop_FileR) (hbuilder_stack_size := hbuilder_stack_size) (hbuilder_name := hbuilder_name) (hbuilder_new := hbuilder_new) (hbuilder_cpu := hbuilder_cpu) (hBuilder_spawn_process_main := hBuilder_spawn_process_main) (hjoin_handle_thread := hjoin_handle_thread) (hset_session := hset_session) (hFdTable_newR := hFdTable_newR) (hOutput_file := hOutput_file) (hFdTable_setR := hFdTable_setR) (hFile_console := hFile_console) (hresolve_program := hresolve_program) (hInode_with_data := hInode_with_data) (hdrop_Inode := hdrop_InodeR) (hu16_at := hu16_at) (hu64_at := hu64_at) (hu32_at := hu32_at) ht
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_wait E (sys_wait_uk E hkeys hProcess_parent hProcess_status hdrop_FdTable hEXITED_block hEXITED_interrupted hProcess_pid ht)
      (sys_wait_life E hkeys hProcess_parent hProcess_status hdrop_FdTable hEXITED_block hEXITED_interrupted hProcess_pid ht) hmmp
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_ran (sys_kill_ran hc E hself hfind hProcess_pid hProcess_parent hdrop_FdTable (fun a => kOnly_of_statusOk hProcess_status a) hkill ht)
      (sys_kill_fr hfind hProcess_pid hProcess_parent hdrop_FdTable (fun a => kOnly_of_statusOk hProcess_status a) hkill ht) hself
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (uk_kOnly (f := Process_pid p) (uk_refl σ q st) (hProcess_pid p) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_sleep_uk E (hchecked_add := hchecked_add) (hnow := hnow) (hsleep_interruptible := hsleep_interruptible) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (uk_kOnly (f := yield_now) (uk_refl σ q st) (hyield_now) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t2, ht2, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    rw [mapResM_inv (P := fun x => x = t.2) (fun a s r hs hr => by cases hr; exact hs) rfl ht2]
    cases hm : st.Process_mm p with
    | none =>
      rw [hm] at ht
      cases ht
      exact life_uk E (uk_refl σ q st)
    | some m =>
      rw [hm] at ht
      obtain ⟨_, _, ht⟩ := Rust.bind_eq_ok ht
      obtain ⟨r1, hr1, ht⟩ := Rust.bind_eq_ok ht
      cases ht
      obtain ⟨σ', s', hs, E', L⟩ := sbrk_life hc hmax_process_pages huser_frames_available' hmax_process_pagesK huser_frames_available E hm hr1
      exact ⟨σ', s', .none, hs, E'.post, L⟩
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_pipe_uk E (hpipe := hpipe) (hFdTable_insert := hFdTable_insert) (hFdTable_remove := hFdTable_remove) (hdrop_File := hdrop_File) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_dup2_uk E (hFdTable_get := hFdTable_get) (hdrop_File := hdrop_File) (hFdTable_set := hFdTable_set) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (uk_kOnly (f := uptime) (uk_refl σ q st) (huptime) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_ran (sys_procinfo_ran hc E hself (hlist := hlist) (hProcess_pid := hProcess_pid) (hProcess_parent := hProcess_parent) (hProcess_pgid := hProcess_pgid) (hProcess_state := hProcess_state) (hProcess_cpu := hProcess_cpu) (hProcess_cpus_ran := hProcess_cpus_ran) (hProcess_syscall := hProcess_syscall) (hProcess_cpu_time := hProcess_cpu_time) (hProcess_open_fds := hProcess_open_fds) (hProcess_name := hProcess_name) (hdrop_FdTable := hdrop_FdTable) ht)
      (sys_procinfo_fr E (hlist := hlist) (hProcess_pid := hProcess_pid) (hProcess_parent := hProcess_parent) (hProcess_pgid := hProcess_pgid) (hProcess_state := hProcess_state) (hProcess_cpu := hProcess_cpu) (hProcess_cpus_ran := hProcess_cpus_ran) (hProcess_syscall := hProcess_syscall) (hProcess_cpu_time := hProcess_cpu_time) (hProcess_open_fds := hProcess_open_fds) (hProcess_name := hProcess_name) (hdrop_FdTable := hdrop_FdTable) ht) hself
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (uk_kOnly (f := current_cpu) (uk_refl σ q st) (hcurrent_cpu) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_ran (sys_setfg_ran hc E hself (hsession := hsession) (hProcess_sid := hProcess_sid) (hProcess_pid := hProcess_pid) (hforeground := hforeground) (hProcess_pgid := hProcess_pgid) (hforeground_setter := hforeground_setter) (hset_foreground_by := hset_foreground_by) (hgroup_in_session := hgroup_in_session) (hfind := hfind) (hProcess_parent := hProcess_parent) (hdrop_FdTable := hdrop_FdTable) ht)
      (sys_setfg_fr (hsession := hsession) (hProcess_sid := hProcess_sid) (hProcess_pid := hProcess_pid) (hforeground := hforeground) (hProcess_pgid := hProcess_pgid) (hforeground_setter := hforeground_setter) (hset_foreground_by := hset_foreground_by) (hgroup_in_session := hgroup_in_session) (hfind := hfind) (hProcess_parent := hProcess_parent) (hdrop_FdTable := hdrop_FdTable) ht) hself
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_sysinfo_uk E (hstats := hstats) (hos_stats := hos_stats) (huptime := huptime) (hKernelStats_cpus_online := hKernelStats_cpus_online) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    have k1 := writable_path_arg_uk E (uk_refl σ q st) hnormalize hlookup hInode_kind hdrop_Inode his_read_only ht
    obtain ⟨t2, ht2, h⟩ := Rust.bind_eq_ok h
    have k2 := andThenM_inv (P := UK σ q st) (fun a s r hs hr => by
      obtain ⟨u, hu, hr⟩ := Rust.bind_eq_ok hr
      have k := uk_kOnly (f := unlink a) hs (hunlink a) hu
      cases hr
      exact k) k1 ht2
    obtain ⟨t3, ht3, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (mapResM_inv (P := UK σ q st) (fun a s r hs hr => by cases hr; exact hs) k2 ht3)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    have k1 := writable_path_arg_uk E (uk_refl σ q st) hnormalize hlookup hInode_kind hdrop_Inode his_read_only ht
    obtain ⟨t2, ht2, h⟩ := Rust.bind_eq_ok h
    have k2 := andThenM_inv (P := UK σ q st) (fun a s r hs hr => by
      obtain ⟨u, hu, hr⟩ := Rust.bind_eq_ok hr
      have k := uk_kOnly (f := mkdir a) hs (hmkdir a) hu
      cases hr
      exact k) k1 ht2
    obtain ⟨t3, ht3, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (mapResM_inv (P := UK σ q st) (fun a s r hs hr => by
      obtain ⟨u, hu, hr⟩ := Rust.bind_eq_ok hr
      cases hu
      obtain ⟨u2, hu2, hr⟩ := Rust.bind_eq_ok hr
      have k := uk_kOnly (f := drop_Inode a) hs (hdrop_Inode a) hu2
      cases hr
      exact k) k2 ht3)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_chdir_uk E (hnormalize := hnormalize) (hlookup := hlookup) (hInode_kind := hInode_kind) (hdrop_Inode := hdrop_Inode) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_getcwd_uk E  ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_stat_uk E (hnormalize := hnormalize) (hlookup := hlookup) (hInode_kind := hInode_kind) (hdrop_Inode := hdrop_Inode) (hInode_size := hInode_size) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_ioctl_uk E (hProcess_fd := hProcess_fd) (hdrop_File := hdrop_File) (hFile_kind := hFile_kind) (hset_raw_as := hset_raw_as) (hProcess_pgid := hProcess_pgid) (hFile_available := hFile_available) ht)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    rw [dispatch_j_st h]
    exact life_uk E (sys_hwinfo_uk E (hboot_info := hboot_info) ht)
  rw [dispatch_j_st h]
  exact life_uk E (uk_refl σ q st)


end PtOs.MmRust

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
  dropped with its object's last reference (`mm`); the caller keeps one.
* `FrP`: the walks of `sys_kill`, `sys_setfg` and `sys_procinfo` (they take
  references with `find`/`list` and drop them again: the counts come back).
* **`dispatch_life`** (end of the file): every run of `dispatch` that
  returns, from `Pre` (which now carries the free list), is a run of
  accepted `Steps` to a state where `Pre` holds again for the calling
  process (so `Mmu.RelF`: the free list is intact) and `LifeW` holds.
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

/-- A run that leaves the table, the counts and the memory maps alone. -/
theorem lifeW_same {p : UInt64} {st st' : Mm.St} (ht : st'.TABLE = st.TABLE) (hs : st'.Process_strong = st.Process_strong)
    (hm : st'.Process_mm = st.Process_mm) : LifeW p st st' .none := by
  refine ⟨fun h => by rw [ht]; exact h, fun a => ?_, fun a h => ?_, fun a h => by cases h, fun a _ _ => Or.inl (by rw [hm]),
    fun h => by rw [hm]; exact h⟩
  · rw [ht, hs]
    rfl
  · rw [ht] at h
    exact absurd h (Nat.lt_irrefl _)

theorem lifeW_uk {σ : Sys} {q : Nat} {p : UInt64} {st st' : Mm.St} (k : UK σ q st st') : LifeW p st st' .none :=
  lifeW_same k.table k.strong k.mm

/-! ## Taking and dropping references -/

/-- The memory maps since `st`: each unchanged, or dropped with its
object's last reference. -/
def MmF (st cur : Mm.St) : Prop :=
  ∀ a, cur.Process_mm a = st.Process_mm a ∨ (cur.Process_mm a = .none ∧ cur.Process_strong a = 0)

/-- A walk from `st`: the table unchanged, the counts `S`, the memory maps
`MmF`. -/
def FrP (st : Mm.St) (S : Rust.Field Nat) (cur : Mm.St) : Prop :=
  cur.TABLE = st.TABLE ∧ cur.Process_strong = S ∧ MmF st cur

theorem frP_refl (st : Mm.St) : FrP st st.Process_strong st := ⟨rfl, rfl, fun _ => Or.inl rfl⟩

/-- A step that leaves the table, the counts and the memory maps alone. -/
theorem frP_same {st cur cur' : Mm.St} {S : Rust.Field Nat} (h : FrP st S cur) (ht : cur'.TABLE = cur.TABLE)
    (hs : cur'.Process_strong = cur.Process_strong) (hm : cur'.Process_mm = cur.Process_mm) : FrP st S cur' := by
  refine ⟨ht.trans h.1, hs.trans h.2.1, fun a => ?_⟩
  rw [hm, hs]
  exact h.2.2 a

theorem frP_kOnly {α : Type} {σ : Sys} {st cur : Mm.St} {S : Rust.Field Nat} {f : Mm.St → Rust.Out (α × Mm.St)}
    {r : α × Mm.St} (h : FrP st S cur) (hf : KOnly σ f) (e : f cur = .ok r) : FrP st S r.2 :=
  let o := hf cur r e
  frP_same h o.table o.strong o.mm

theorem frP_kOnlyM {α β : Type} {σ : Sys} {st cur : Mm.St} {S : Rust.Field Nat} {f : Mm.St → Rust.Out (α × β × Mm.St)}
    {r : α × β × Mm.St} (h : FrP st S cur) (hf : KOnlyM σ f) (e : f cur = .ok r) : FrP st S r.2.2 :=
  let o := hf cur r e
  frP_same h o.table o.strong o.mm

/-- `find` from the start state (no reference dropped yet). -/
theorem frP_find {σ : Sys} {st cur : Mm.St} {find : UInt32 → Mm.St → Rust.Out (Option UInt64 × Mm.St)} {pid : UInt32}
    {r : Option UInt64 × Mm.St} (h : FrP st st.Process_strong cur) (hm : cur.Process_mm = st.Process_mm)
    (hf : FindOk σ find) (e : find pid cur = .ok r) :
    FrP st (fun a => st.Process_strong a + occ a (match r.1 with | .some b => [b] | .none => [])) r.2 ∧
      r.2.Process_mm = st.Process_mm := by
  obtain ⟨o, hc⟩ := hf pid cur r e
  have hmm : r.2.Process_mm = st.Process_mm := o.mm.trans hm
  refine ⟨⟨o.table.trans h.1, ?_, fun a => Or.inl (by rw [hmm])⟩, hmm⟩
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
        r0.2.Process_mm = Rust.Field.set cur.Process_mm a .none := by
      cases hm : cur.Process_mm a with
      | none =>
        rw [hm] at h0'
        cases h0'
        exact ⟨rfl, rfl, rfl⟩
      | some m =>
        rw [hm] at h0'
        obtain ⟨m3, e3⟩ := mmDrop_state h0'
        rw [e3]
        exact ⟨rfl, rfl, rfl⟩
    have o := hfd _ r0.2 r1 h1'
    have hS : S a = 1 := by rw [← h.2.1]; exact h1
    refine ⟨o.table.trans (k0.1.trans h.1), ?_, fun b => ?_⟩
    · show Rust.Field.set r1.2.Process_strong a 0 = _
      rw [o.strong, k0.2.1, h.2.1, hS]
    · show r1.2.Process_mm b = _ ∨ (r1.2.Process_mm b = .none ∧ (Rust.Field.set r1.2.Process_strong a 0) b = 0)
      rw [o.mm, k0.2.2]
      by_cases eb : b = a
      · rw [eb, Rust.Field.set_same, Rust.Field.set_same]
        exact Or.inr ⟨rfl, rfl⟩
      · rw [Rust.Field.set_other _ _ eb, Rust.Field.set_other _ _ eb, o.strong, k0.2.1]
        exact h.2.2 b
  · rw [if_neg h1] at e
    cases e
    refine ⟨h.1, ?_, fun b => ?_⟩
    · show Rust.Field.set cur.Process_strong a (cur.Process_strong a - 1) = _
      rw [h.2.1]
    · show cur.Process_mm b = _ ∨ (cur.Process_mm b = .none ∧ (Rust.Field.set cur.Process_strong a (cur.Process_strong a - 1)) b = 0)
      by_cases eb : b = a
      · rw [eb]
        refine Or.inl ?_
        rcases h.2.2 a with e1 | ⟨_, e2⟩
        · exact e1
        · exact absurd e2 h0
      · rw [Rust.Field.set_other _ _ eb]
        exact h.2.2 b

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
  refine ⟨fun k => by rw [h.1]; exact k, fun a => ?_, fun a e => ?_, fun a e => by cases e, fun a _ _ => h.2.2 a,
    fun ⟨m, hm⟩ => ?_⟩
  · rw [h.1, h.2.1]
    rfl
  · rw [h.1] at e
    exact absurd e (Nat.lt_irrefl _)
  · rcases h.2.2 p with e | ⟨_, e2⟩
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
    ⟨o0.table, by funext b; exact hc0 b, fun b => Or.inl (by rw [o0.mm])⟩
  -- The drops at the end, from any `UK` state since `t.2`.
  have fin : ∀ cur r, UK σ q t.2 cur → Rust.dropListM (Mm.Process.dropArc c drop_FdTable) t.1 cur = .ok r →
      FrP st st.Process_strong r.2 := fun cur r k hd =>
    frP_dropList hdrop_FdTable t.1 cur r (frP_same f0 k.table k.strong k.mm) hd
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

end PtOs.MmRust

/-!
# The system call layer, translated from Rust: `sys_kill`, `sys_setfg`, `sys_procinfo`
-/

import PtOs.SyscallInfo
import PtOs.ProcDrop

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-! ## Runs that keep the calling process's references -/

/-- From `st` to `cur`: `UK`, and the calling process's object has at least
`n` references. -/
def Track (σ : Sys) (q : Nat) (p : UInt64) (n : Nat) (st cur : Mm.St) : Prop :=
  UKW σ q st cur ∧ n ≤ cur.Process_strong p

theorem track_kOnly {α : Type} {σ : Sys} {q : Nat} {p : UInt64} {n : Nat} {st cur : Mm.St}
    {f : Mm.St → Rust.Out (α × Mm.St)} {r : α × Mm.St} (k : Track σ q p n st cur) (hf : KOnly σ f) (h : f cur = .ok r) :
    Track σ q p n st r.2 := by
  have o := hf cur r h
  refine ⟨ukw_kOnly k.1 hf h, ?_⟩
  rw [o.strong]
  exact k.2

/-- `find` from a tracked state: `UK`, the counts up by one at the object it
returns. -/
theorem uk_find {σ : Sys} {q : Nat} {st cur : Mm.St} {find : Mm.St → Rust.Out (Option UInt64 × Mm.St)}
    {r : Option UInt64 × Mm.St} (k : UKW σ q st cur)
    (hf : ∀ st r, find st = .ok r → OK σ st { r.2 with Process_strong := st.Process_strong } ∧
      ∀ a, r.2.Process_strong a = st.Process_strong a + occ a (match r.1 with | .some b => [b] | .none => []))
    (h : find cur = .ok r) :
    UKW σ q st r.2 ∧ ∀ a, r.2.Process_strong a = cur.Process_strong a + occ a (match r.1 with | .some b => [b] | .none => []) := by
  obtain ⟨o, hc⟩ := hf cur r h
  exact ⟨ukw_step k o.asids o.pool o.asm o.stack o.bufs o.mm (fun x hx hne => absurd (o.mem x hx) hne), hc⟩

/-- A `Ran` from a state `UK` reached. -/
theorem ran_after_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur cur' : Mm.St}
    (E : Pre c σ s q p st) (k : UKW σ q st cur) (h : Ran c σ { s with mem := armMem cur.mem } q p cur') :
    Ran c σ s q p cur' := by
  obtain ⟨σ', s', hs, E', hsub⟩ := h
  exact ⟨σ', s', Mmu.steps_trans (uk_steps E.rel k).1 hs, E', hsub⟩

/-- Dropping a reference to a process from a `UK` state. -/
theorem ran_dropArc {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {q : Nat} {p a : UInt64}
    {st cur : Mm.St} {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {r : Unit × Mm.St}
    (E : Pre c σ s q p st) (k : UKW σ q st cur) (hfd : ∀ x, KOnly σ (drop_FdTable x)) (hp : a = p → 2 ≤ cur.Process_strong p)
    (h : Mm.Process.dropArc c drop_FdTable a cur = .ok r) :
    Ran c σ s q p r.2 ∧ r.2.Process_strong p = (if a = p then cur.Process_strong p - 1 else cur.Process_strong p) :=
  let d := dropArc_ran hc (pre_uk E k) hfd hp h
  ⟨ran_after_uk E k d.1, d.2.1⟩

/-- **`sys_kill`** (`syscall.rs:410-420`): the process table; the reference
`find` gave is dropped (`Process.dropArc`): not the calling process's last
(its thread and the table hold two more), another process's last only if
that process's memory map is gone or its address space is not loaded. -/
theorem sys_kill_ran {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {find : UInt32 → Mm.St → Rust.Out (Option UInt64 × Mm.St)} {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)}
    {kill : UInt32 → Mm.St → Rust.Out (Rust.Result Unit Mm.Errno × Mm.St)} (E : Pre c σ s q p st)
    (hself : 2 ≤ st.Process_strong p) (hfind : FindOk σ find) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    (hProcess_parent : ∀ a, KOnly σ (Process_parent a)) (hdrop_FdTable : ∀ x, KOnly σ (drop_FdTable x))
    (hProcess_status : ∀ a, KOnly σ (Process_status a)) (hkill : ∀ a, KOnly σ (kill a)) {pid : UInt64}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_kill c find Process_pid Process_parent drop_FdTable Process_status kill p pid st = .ok r) :
    Ran c σ s q p r.2 := by
  unfold Mm.sys_kill at h
  refine res_cases h (fun e h => by cases h; exact ran_refl E) (fun pid1 h => ?_)
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  obtain ⟨k0, hc0⟩ := uk_find (ukw_refl σ q st) (hfind pid1) h0
  rcases okOr_cases t.1 (Mm.Errno.ESRCH c) with ⟨target, ht, e⟩ | ⟨_, e⟩
  · rw [e] at h
    -- The count of `p` after `find`: one more if `find` gave `p`.
    have n0 : Track σ q p (if target = p then 3 else 2) st t.2 := by
      refine ⟨k0, ?_⟩
      rw [hc0 p, ht]
      show _ ≤ st.Process_strong p + ((if target = p then 1 else 0) + 0)
      by_cases e2 : target = p
      · rw [if_pos e2, if_pos e2]
        omega
      · rw [if_neg e2, if_neg e2]
        omega
    have hp : ∀ cur, Track σ q p (if target = p then 3 else 2) st cur → target = p → 2 ≤ cur.Process_strong p := by
      intro cur k e2
      have := k.2
      rw [if_pos e2] at this
      omega
    obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
    have k1 := track_kOnly n0 (hProcess_pid _) h1
    obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
    have k4 : Track σ q p (if target = p then 3 else 2) st t4.2 := by
      rcases ite_ok h4 with ⟨_, h4⟩ | ⟨_, h4⟩
      · obtain ⟨t2, h2, h4⟩ := Rust.bind_eq_ok h4
        have k2 := track_kOnly k1 (hProcess_parent _) h2
        obtain ⟨t3, h3, h4⟩ := Rust.bind_eq_ok h4
        have k3 := track_kOnly k2 (hProcess_pid _) h3
        cases h4
        exact k3
      · cases h4
        exact k1
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
      cases h
      exact (ran_dropArc hc E k4.1 hdrop_FdTable (hp _ k4) h5).1
    · obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
      have k5 := track_kOnly k4 (hProcess_status _) h5
      rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
        cases h
        exact (ran_dropArc hc E k5.1 hdrop_FdTable (hp _ k5) h6).1
      · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
        have k6 := track_kOnly k5 (hkill _) h6
        obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
        have k7 := mapResM_inv (P := Track σ q p (if target = p then 3 else 2) st) (fun a s r hs h => by cases h; exact hs) k6 h7
        obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
        cases h
        exact (ran_dropArc hc E k7.1 hdrop_FdTable (hp _ k7) h8).1
  · rw [e] at h
    cases h
    exact ran_after_uk E k0 (ran_refl (pre_uk E k0))

/-- A `Track`ed run is `Ran`. -/
theorem ran_of_track {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {n : Nat} {st cur : Mm.St}
    (E : Pre c σ s q p st) (k : Track σ q p n st cur) : Ran c σ s q p cur :=
  ran_after_uk E k.1 (ran_refl (pre_uk E k.1))

/-- An opaque function after a `Ran` run. -/
theorem ran_kOnly {α : Type} {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {cur : Mm.St}
    {f : Mm.St → Rust.Out (α × Mm.St)} {r : α × Mm.St} (R : Ran c σ s q p cur) (hf : KOnly σ f) (h : f cur = .ok r) :
    Ran c σ s q p r.2 :=
  ran_uk R (fun _ _ hsub _ => ukw_kOnly (ukw_refl _ q cur) (kOnly_sub hsub hf) h)

/-- The join point of `sys_setfg`, after a `Ran` run. -/
theorem sys_setfg_j_ran {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {cur : Mm.St}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {set_foreground_by : UInt32 → UInt32 → Mm.St → Rust.Out (UInt32 × Mm.St)} (R : Ran c σ s q p cur)
    (hProcess_pid : ∀ a, KOnly σ (Process_pid a)) (hset_foreground_by : ∀ a b, KOnly σ (set_foreground_by a b))
    {pgid : UInt32} {x : Bool} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_setfg.j c Process_pid set_foreground_by p pgid x cur = .ok r) : Ran c σ s q p r.2 := by
  unfold Mm.sys_setfg.j at h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact R
  · obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
    have R1 := ran_kOnly R (hProcess_pid _) h1
    obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
    cases h
    exact ran_kOnly (f := set_foreground_by pgid t1.1) R1 (hset_foreground_by _ _) h2

/-- **`sys_setfg`** (`syscall.rs:423-449`): the process table and the
console's foreground only. -/
theorem sys_setfg_ran {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {session : Mm.St → Rust.Out (UInt32 × Mm.St)} {Process_sid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} {foreground : Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} {foreground_setter : Mm.St → Rust.Out (UInt32 × Mm.St)}
    {set_foreground_by : UInt32 → UInt32 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {group_in_session : UInt32 → UInt32 → Mm.St → Rust.Out (Bool × Mm.St)}
    {find : UInt32 → Mm.St → Rust.Out (Option UInt64 × Mm.St)} {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} (E : Pre c σ s q p st) (hself : 2 ≤ st.Process_strong p)
    (hsession : KOnly σ session)
    (hProcess_sid : ∀ a, KOnly σ (Process_sid a)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    (hforeground : KOnly σ foreground) (hProcess_pgid : ∀ a, KOnly σ (Process_pgid a))
    (hforeground_setter : KOnly σ foreground_setter) (hset_foreground_by : ∀ a b, KOnly σ (set_foreground_by a b))
    (hgroup_in_session : ∀ a b, KOnly σ (group_in_session a b)) (hfind : FindOk σ find)
    (hProcess_parent : ∀ a, KOnly σ (Process_parent a)) (hdrop_FdTable : ∀ x, KOnly σ (drop_FdTable x))
    {pgid : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_setfg c session Process_sid Process_pid foreground Process_pgid foreground_setter set_foreground_by
      group_in_session find Process_parent drop_FdTable p pgid st = .ok r) : Ran c σ s q p r.2 := by
  unfold Mm.sys_setfg at h
  refine res_cases h (fun e h => by cases h; exact ran_refl E) (fun pgid1 h => ?_)
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := track_kOnly ⟨ukw_refl σ q st, hself⟩ hsession h0
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 : Track σ q p 2 st t2.2 := by
    rcases ite_ok h2 with ⟨_, h2⟩ | ⟨_, h2⟩
    · cases h2
      exact k0
    · obtain ⟨t1, h1, h2⟩ := Rust.bind_eq_ok h2
      cases h2
      exact track_kOnly (f := Process_sid p) k0 (hProcess_sid _) h1
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact ran_of_track E k2
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := track_kOnly k2 (hProcess_pid _) h3
  obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
  have k4 := track_kOnly k3 hforeground h4
  obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
  have k7 : Track σ q p 2 st t7.2 := by
    rcases ite_ok h7 with ⟨_, h7⟩ | ⟨_, h7⟩
    · cases h7
      exact k4
    · obtain ⟨t6, h6, h7⟩ := Rust.bind_eq_ok h7
      cases h7
      rcases ite_ok h6 with ⟨_, h6⟩ | ⟨_, h6⟩
      · obtain ⟨t5, h5, h6⟩ := Rust.bind_eq_ok h6
        cases h6
        exact track_kOnly (f := Process_pgid p) k4 (hProcess_pgid _) h5
      · cases h6
        exact k4
  obtain ⟨t10, h10, h⟩ := Rust.bind_eq_ok h
  have k10 : Track σ q p 2 st t10.2 := by
    rcases ite_ok h10 with ⟨_, h10⟩ | ⟨_, h10⟩
    · cases h10
      exact k7
    · obtain ⟨t8, h8, h10⟩ := Rust.bind_eq_ok h10
      have k8 := track_kOnly k7 hforeground_setter h8
      obtain ⟨t9, h9, h10⟩ := Rust.bind_eq_ok h10
      cases h10
      exact track_kOnly (f := Process_pid p) k8 (hProcess_pid _) h9
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact ran_of_track E k10
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact sys_setfg_j_ran (ran_of_track E k10) hProcess_pid hset_foreground_by h
  obtain ⟨t13, h13, h⟩ := Rust.bind_eq_ok h
  have k13 := track_kOnly k10 (hProcess_pgid _) h13
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact sys_setfg_j_ran (ran_of_track E k13) hProcess_pid hset_foreground_by h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t14, h14, h⟩ := Rust.bind_eq_ok h
    have k14 := track_kOnly k13 (hProcess_sid _) h14
    obtain ⟨t15, h15, h⟩ := Rust.bind_eq_ok h
    have k15 := track_kOnly k14 (hgroup_in_session _ _) h15
    exact sys_setfg_j_ran (ran_of_track E k15) hProcess_pid hset_foreground_by h
  obtain ⟨t16, h16, h⟩ := Rust.bind_eq_ok h
  obtain ⟨k16, hc16⟩ := uk_find k13.1 (hfind _) h16
  obtain ⟨t24, h24, h⟩ := Rust.bind_eq_ok h
  have r24 : Ran c σ s q p t24.2 := by
    unfold Rust.isSomeAndM at h24
    cases ho : t16.1 with
    | none =>
      rw [ho] at h24
      cases h24
      exact ran_after_uk E k16 (ran_refl (pre_uk E k16))
    | some a =>
      rw [ho] at h24
      obtain ⟨u, hu, h24⟩ := Rust.bind_eq_ok h24
      obtain ⟨u1, hu1, h24⟩ := Rust.bind_eq_ok h24
      cases h24
      have n0 : Track σ q p (if a = p then 3 else 2) st t16.2 := by
        refine ⟨k16, ?_⟩
        rw [hc16 p, ho]
        have := k13.2
        show _ ≤ t13.2.Process_strong p + ((if a = p then 1 else 0) + 0)
        by_cases e2 : a = p
        · rw [if_pos e2, if_pos e2]
          omega
        · rw [if_neg e2, if_neg e2]
          omega
      have ku : Track σ q p (if a = p then 3 else 2) st u.2 := by
        obtain ⟨u17, hu17, hu⟩ := Rust.bind_eq_ok hu
        have ka := track_kOnly n0 (hProcess_parent _) hu17
        obtain ⟨u18, hu18, hu⟩ := Rust.bind_eq_ok hu
        have kb := track_kOnly ka (hProcess_pid _) hu18
        obtain ⟨u20, hu20, hu⟩ := Rust.bind_eq_ok hu
        have kc : Track σ q p (if a = p then 3 else 2) st u20.2 := by
          rcases ite_ok hu20 with ⟨_, hu20⟩ | ⟨_, hu20⟩
          · obtain ⟨u19, hu19, hu20⟩ := Rust.bind_eq_ok hu20
            cases hu20
            exact track_kOnly (f := Process_pgid a) kb (hProcess_pgid _) hu19
          · cases hu20
            exact kb
        obtain ⟨u23, hu23, hu⟩ := Rust.bind_eq_ok hu
        cases hu
        rcases ite_ok hu23 with ⟨_, hu23⟩ | ⟨_, hu23⟩
        · obtain ⟨u21, hu21, hu23⟩ := Rust.bind_eq_ok hu23
          have kd := track_kOnly kc (hProcess_sid _) hu21
          obtain ⟨u22, hu22, hu23⟩ := Rust.bind_eq_ok hu23
          cases hu23
          exact track_kOnly (f := Process_sid p) kd (hProcess_sid _) hu22
        · cases hu23
          exact kc
      have hp : a = p → 2 ≤ u.2.Process_strong p := by
        intro e2
        have := ku.2
        rw [if_pos e2] at this
        omega
      exact (ran_dropArc hc E ku.1 hdrop_FdTable hp hu1).1
  exact sys_setfg_j_ran r24 hProcess_pid hset_foreground_by h

theorem mapOptM_inv {α β : Type} {P : Mm.St → Prop} {f : α → Mm.St → Rust.Out (β × Mm.St)} {o : Option α}
    {s : Mm.St} {r : Option β × Mm.St} (hf : ∀ a s r, P s → f a s = .ok r → P r.2) (hs : P s)
    (h : Rust.mapOptM f o s = .ok r) : P r.2 := by
  unfold Rust.mapOptM at h
  cases o with
  | none =>
    cases h
    exact hs
  | some a =>
    obtain ⟨u, hu, h⟩ := Rust.bind_eq_ok h
    cases h
    exact hf a s u hs hu

/-- `Process::with_mm` (`process.rs:211-213`) keeps `UK` if its closure
does. -/
theorem with_mm_uk {R : Type} {c : Mm.Ctx} {σ : Sys} {q : Nat} {st cur : Mm.St} {self : UInt64}
    {f : Mm.Mm → Mm.St → Rust.Out (R × Mm.St)} {r : Option R × Mm.St} (k : UK σ q st cur)
    (hf : ∀ m s r, UK σ q st s → f m s = .ok r → UK σ q st r.2) (h : @Mm.Process.with_mm R c self f cur = .ok r) :
    UK σ q st r.2 := by
  unfold Mm.Process.with_mm at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  cases h
  exact mapOptM_inv hf k ht

/-- `copy_out` changes no strong count (only memory, `copy_to_user_spec`). -/
theorem copy_out_strong {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} {va : UInt64}
    {data : Rust.Slice} {r : Rust.Result Unit Mm.Errno × Mm.St} (E : Pre c σ s q p st) (k : UK σ q st cur)
    (h : Mm.copy_out c p va data cur = .ok r) : r.2.Process_strong = cur.Process_strong := by
  unfold Mm.copy_out at h
  rcases okOr_cases (cur.Process_mm p) (Mm.Errno.EFAULT c) with ⟨m, hm, e⟩ | ⟨hm, e⟩
  · rw [e] at h
    obtain ⟨P, hh⟩ := pre_mm E k.w m hm
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    cases h
    obtain ⟨est, _⟩ := copy_to_user_spec (pre_rel E k.w) hh ht
    exact congrArg Mm.St.Process_strong est
  · rw [e] at h
    cases h
    rfl

/-- Composing `Ran` runs. -/
theorem ran_ran {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {cur cur' : Mm.St} (R : Ran c σ s q p cur)
    (h : ∀ σ' s', Sub σ' σ q → Pre c σ' s' q p cur → Ran c σ' s' q p cur') : Ran c σ s q p cur' := by
  obtain ⟨σ1, s1, hs1, E1, hsub1⟩ := R
  obtain ⟨σ2, s2, hs2, E2, hsub2⟩ := h σ1 s1 hsub1 E1
  exact ⟨σ2, s2, Mmu.steps_trans hs1 hs2, E2, sub_trans hsub2 hsub1⟩

/-- Dropping a list of references: the calling process's object keeps two
besides those the list holds. -/
theorem ran_dropList {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {q : Nat} {p : UInt64}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} (hfd : ∀ x, KOnly σ (drop_FdTable x)) :
    ∀ (l : List UInt64) (cur : Mm.St) (r : Unit × Mm.St), Ran c σ s q p cur → 2 + occ p l ≤ cur.Process_strong p →
      Rust.dropListM (Mm.Process.dropArc c drop_FdTable) l cur = .ok r → Ran c σ s q p r.2
  | [], cur, r, R, _, h => by
    cases h
    exact R
  | a :: l, cur, r, R, hn, h => by
    obtain ⟨u, hu, h⟩ := Rust.bind_eq_ok h
    have hp : a = p → 2 ≤ cur.Process_strong p := fun _ => by
      have : occ p (a :: l) = (if a = p then 1 else 0) + occ p l := rfl
      omega
    obtain ⟨σ1, s1, hs1, E1, hsub1⟩ := R
    obtain ⟨R', e1⟩ := dropArc_ran hc E1 (fun x => kOnly_sub hsub1 (hfd x)) hp hu
    obtain ⟨σ2, s2, hs2, E2, hsub2⟩ := R'
    have R1 : Ran c σ s q p u.2 ∧ u.2.Process_strong p = (if a = p then cur.Process_strong p - 1 else cur.Process_strong p) :=
      ⟨⟨σ2, s2, Mmu.steps_trans hs1 hs2, E2, sub_trans hsub2 hsub1⟩, e1.1⟩
    refine ran_dropList hc hfd l u.2 r R1.1 ?_ h
    rw [R1.2]
    have : occ p (a :: l) = (if a = p then 1 else 0) + occ p l := rfl
    by_cases e : a = p
    · rw [if_pos e]
      rw [if_pos e] at this
      omega
    · rw [if_neg e]
      rw [if_neg e] at this
      omega

/-- `UK` and the strong counts those of `t`. -/
def TrackE (σ : Sys) (q : Nat) (st t cur : Mm.St) : Prop := UKW σ q st cur ∧ cur.Process_strong = t.Process_strong

theorem trackE_kOnly {α : Type} {σ : Sys} {q : Nat} {st t cur : Mm.St} {f : Mm.St → Rust.Out (α × Mm.St)}
    {r : α × Mm.St} (k : TrackE σ q st t cur) (hf : KOnly σ f) (h : f cur = .ok r) : TrackE σ q st t r.2 :=
  ⟨ukw_kOnly k.1 hf h, (hf cur r h).strong.trans k.2⟩

theorem trackE_grow {σ : Sys} {q : Nat} {st t cur : Mm.St} {g : Rust.Heap} (k : TrackE σ q st t cur) :
    TrackE σ q st t { cur with heap := g } :=
  ⟨ukw_grow k.1, k.2⟩

/-- **`sys_procinfo`** (`syscall.rs:493-517`): the process table, the
processes' memory maps read (`Mm::mapped_pages`), a vector and stack
arrays, and its `copy_out`; then the references `list` gave are dropped
(`Process.dropArc`, `ran_dropList`). -/
theorem sys_procinfo_ran {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {list : Mm.St → Rust.Out (List UInt64 × Mm.St)} {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} {Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_state : UInt64 → Mm.St → Rust.Out (UInt8 × Mm.St)} {Process_cpu : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {Process_cpus_ran : UInt64 → Mm.St → Rust.Out (UInt8 × Mm.St)}
    {Process_syscall : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_cpu_time : UInt64 → Mm.St → Rust.Out (Nat × Mm.St)}
    {Process_open_fds : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {Process_name : UInt64 → Mm.St → Rust.Out (List UInt8 × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} (E : Pre c σ s q p st) (hself : 2 ≤ st.Process_strong p)
    (hlist : ListOk σ list)
    (hProcess_pid : ∀ a, KOnly σ (Process_pid a)) (hProcess_parent : ∀ a, KOnly σ (Process_parent a))
    (hProcess_pgid : ∀ a, KOnly σ (Process_pgid a)) (hProcess_state : ∀ a, KOnly σ (Process_state a))
    (hProcess_cpu : ∀ a, KOnly σ (Process_cpu a)) (hProcess_cpus_ran : ∀ a, KOnly σ (Process_cpus_ran a))
    (hProcess_syscall : ∀ a, KOnly σ (Process_syscall a)) (hProcess_cpu_time : ∀ a, KOnly σ (Process_cpu_time a))
    (hProcess_open_fds : ∀ a, KOnly σ (Process_open_fds a)) (hProcess_name : ∀ a, KOnly σ (Process_name a))
    (hdrop_FdTable : ∀ x, KOnly σ (drop_FdTable x)) {buf max : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_procinfo c list Process_pid Process_parent Process_pgid Process_state Process_cpu Process_cpus_ran
      Process_syscall Process_cpu_time Process_open_fds Process_name drop_FdTable p buf max st = .ok r) :
    Ran c σ s q p r.2 := by
  unfold Mm.sys_procinfo at h
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  obtain ⟨o0, hc0⟩ := hlist st t h0
  have k0 : TrackE σ q st t.2 t.2 :=
    ⟨ukw_step (ukw_refl σ q st) o0.asids o0.pool o0.asm o0.stack o0.bufs o0.mm (fun x hx hne => absurd (o0.mem x hx) hne), rfl⟩
  have hn : 2 + occ p t.1 ≤ t.2.Process_strong p := by
    rw [hc0 p]
    omega
  -- The drops at the end, from any tracked state.
  have fin : ∀ cur r, TrackE σ q st t.2 cur → Rust.dropListM (Mm.Process.dropArc c drop_FdTable) t.1 cur = .ok r →
      Ran c σ s q p r.2 := by
    intro cur r k hd
    refine ran_dropList hc hdrop_FdTable t.1 cur r (ran_after_uk E k.1 (ran_refl (pre_uk E k.1))) ?_ hd
    rw [k.2]
    exact hn
  obtain ⟨t1, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 : TrackE σ q st t.2 t2.2 := by
    rw [check_uk h2]
    exact k0
  refine res_cases h (fun e h => ?_) (fun x h => ?_)
  · obtain ⟨u, hu, h⟩ := Rust.bind_eq_ok h
    cases h
    exact fin _ _ k2 hu
  obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨tl, htl, h⟩ := Rust.bind_eq_ok h
  have hl := forList_inv (I := fun x : List UInt8 × Mm.St => TrackE σ q st t.2 x.2)
    (J := fun x : Rust.Result UInt64 Mm.Errno × Mm.St => Ran c σ s q p x.2) (fun a s r' hs h => ?_) _ _ tl k2 htl
  · refine loopThen_ok (P := fun x : Rust.Result UInt64 Mm.Errno × Mm.St => Ran c σ s q p x.2) h hl (fun s1 r' hs1 h => ?_)
      (fun x r' hx h => by cases h; exact hx)
    obtain ⟨t19, h19, h⟩ := Rust.bind_eq_ok h
    obtain ⟨k19, _, _⟩ := ukw_placeBytes E hs1.1 h19
    have k19' : TrackE σ q st t.2 { s1.2 with mem := t19.2.1, bufs := t19.2.2 } := ⟨k19, hs1.2⟩
    obtain ⟨t20, h20, h⟩ := Rust.bind_eq_ok h
    have k20 : TrackE σ q st t.2 t20.2 :=
      let u := ukw_copyOut E k19 h20
      ⟨u.1, u.2.trans k19'.2⟩
    refine res_cases h (fun e h => ?_) (fun _ h => ?_)
    · obtain ⟨u, hu, h⟩ := Rust.bind_eq_ok h
      cases h
      exact fin _ _ k20 hu
    · obtain ⟨u, hu, h⟩ := Rust.bind_eq_ok h
      cases h
      exact fin _ _ k20 hu
  · obtain ⟨u4, h4, h⟩ := Rust.bind_eq_ok h
    have k4 := trackE_kOnly hs (hProcess_pid _) h4
    obtain ⟨g4, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u5, h5, h⟩ := Rust.bind_eq_ok h
    have k5 := trackE_kOnly (trackE_grow k4) (hProcess_parent _) h5
    obtain ⟨g5, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u6, h6, h⟩ := Rust.bind_eq_ok h
    have k6 := trackE_kOnly (trackE_grow k5) (hProcess_pgid _) h6
    obtain ⟨g6, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u7, h7, h⟩ := Rust.bind_eq_ok h
    have k7 := trackE_kOnly (trackE_grow k6) (hProcess_state _) h7
    obtain ⟨g7, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u8, h8, h⟩ := Rust.bind_eq_ok h
    have k8 := trackE_kOnly (trackE_grow k7) (hProcess_cpu _) h8
    obtain ⟨g8, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u9, h9, h⟩ := Rust.bind_eq_ok h
    have k9 := trackE_kOnly (trackE_grow k8) (hProcess_cpus_ran _) h9
    obtain ⟨g9, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u10, h10, h⟩ := Rust.bind_eq_ok h
    have k10 := trackE_kOnly (trackE_grow k9) (hProcess_syscall _) h10
    obtain ⟨g10, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u11, h11, h⟩ := Rust.bind_eq_ok h
    have k11 := trackE_kOnly (trackE_grow k10) (hProcess_cpu_time _) h11
    obtain ⟨g11, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u13, h13, h⟩ := Rust.bind_eq_ok h
    have k13 : TrackE σ q st t.2 u13.2 := by
      unfold Mm.Process.with_mm at h13
      obtain ⟨w, hw, h13⟩ := Rust.bind_eq_ok h13
      cases h13
      exact mapOptM_inv (P := TrackE σ q st t.2) (fun m s r hs h => by
        obtain ⟨g, _, h⟩ := Rust.bind_eq_ok h
        cases h
        exact hs) (trackE_grow k11) hw
    obtain ⟨g13, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u14, h14, h⟩ := Rust.bind_eq_ok h
    have k14 := trackE_kOnly (trackE_grow k13) (hProcess_open_fds _) h14
    obtain ⟨g14, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u15, h15, h⟩ := Rust.bind_eq_ok h
    have k14' := trackE_grow (g := g14) k14
    obtain ⟨k15, kb15, hw15⟩ := ukw_stackBuf E k14'.1 (by decide) h15
    have k15' : TrackE σ q st t.2 { u14.2 with heap := g14, mem := u15.2.1, stack := u15.2.2 } := ⟨k15, k14'.2⟩
    obtain ⟨u16, h16, h⟩ := Rust.bind_eq_ok h
    have k16 := trackE_kOnly k15' (hProcess_name _) h16
    obtain ⟨u17, h17, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u18, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨m1, hm1, h⟩ := Rust.bind_eq_ok h
    have k17 : TrackE σ q st t.2 { u16.2 with mem := m1 } :=
      ⟨ukw_copyFromList k16.1 (subslice_kernelBuf kb15 hw15 h17) hm1, k16.2⟩
    obtain ⟨g17, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact trackE_grow k17

end PtOs.MmRust

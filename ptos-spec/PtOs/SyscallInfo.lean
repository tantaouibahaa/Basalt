/-!
# The system call layer, translated from Rust: pipes, fds, processes, info

`UK` (`SyscallRust.lean`) for `sys_pipe`, `sys_dup2`, `sys_kill`,
`sys_sleep`, `sys_setfg`, `sys_procinfo`, `sys_sysinfo`, `sys_hwinfo` and
`sys_wait`: each reaches user memory only through `check`/`copy_out` of the
calling process's own memory map, writes kernel buffers (stack arrays, heap
vectors) only, and otherwise calls opaque functions (`KOnly`, `KOnlyM`).
-/

import PtOs.SyscallRust

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-- A collection grows: only the heap changes. -/
theorem uk_grow {σ : Sys} {q : Nat} {st cur : Mm.St} {g : Rust.Heap} (k : UK σ q st cur) :
    UK σ q st { cur with heap := g } :=
  uk_same k rfl rfl rfl rfl rfl rfl rfl

theorem uk_check {σ : Sys} {q : Nat} {st cur : Mm.St} {c : Mm.Ctx} {p va len : UInt64} {write : Bool}
    {r : Rust.Result Unit Mm.Errno × Mm.St} (k : UK σ q st cur) (h : Mm.check c p va len write cur = .ok r) :
    UK σ q st r.2 := by
  rw [check_uk h]
  exact k

/-- **`sys_sleep`** (`syscall.rs:451-454`): the clock and the scheduler only. -/
theorem sys_sleep_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {checked_add : UInt64 → Nat → Mm.St → Rust.Out (Option UInt64 × Mm.St)} {now : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {sleep_interruptible : Nat → Mm.St → Rust.Out (Rust.Result Unit Unit × Mm.St)} (E : Pre c σ s q p st)
    (hchecked_add : ∀ a b, KOnly σ (checked_add a b)) (hnow : KOnly σ now)
    (hsleep_interruptible : ∀ a, KOnly σ (sleep_interruptible a)) {ns : UInt64}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St} (h : Mm.sys_sleep c checked_add now sleep_interruptible ns st = .ok r) :
    UK σ q st r.2 := by
  have _ := E
  unfold Mm.sys_sleep at h
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := uk_kOnly (uk_refl σ q st) hnow h0
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_kOnly k0 (hchecked_add _ _) h1
  refine res_cases h (fun e h => by cases h; exact k1) (fun x h => ?_)
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_kOnly k1 (hsleep_interruptible _) h2
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := mapResM_inv (P := UK σ q st) (fun a s r hs h => by cases h; exact hs) k2 h3
  cases h
  exact k3

/-- **`sys_dup2`** (`syscall.rs:479-491`): the fd table and the files'
drops only. -/
theorem sys_dup2_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {FdTable_get : Mm.FdTable → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {FdTable_set : Mm.FdTable → UInt64 → UInt64 → Mm.St →
      Rust.Out (Rust.Result (Option UInt64) Mm.Errno × Mm.FdTable × Mm.St)} (E : Pre c σ s q p st)
    (hFdTable_get : ∀ a b, KOnly σ (FdTable_get a b)) (hdrop_File : ∀ a, KOnly σ (drop_File a))
    (hFdTable_set : ∀ a b d, KOnlyM σ (FdTable_set a b d)) {old new : UInt64}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St} (h : Mm.sys_dup2 c FdTable_get drop_File FdTable_set p old new st = .ok r) :
    UK σ q st r.2 := by
  have _ := E
  unfold Mm.sys_dup2 at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  refine res_cases h (fun e h => by cases h; exact uk_refl σ q st) (fun x h => ?_)
  obtain ⟨t1, _, h⟩ := Rust.bind_eq_ok h
  refine res_cases h (fun e h => by cases h; exact uk_refl σ q st) (fun x1 h => ?_)
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := uk_kOnly (uk_refl σ q st) (hFdTable_get _ _) h3
  refine res_cases h (fun e h => by cases h; exact k3) (fun f h => ?_)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_kOnly (f := drop_File f) k3 (hdrop_File f) h4
  · obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
    have k4 := uk_files (p := p) k3 (hFdTable_set _ _ _) h4
    refine res_cases h (fun e h => by cases h; exact k4) (fun rep h => ?_)
    obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
    cases h
    exact dropOptM_inv (P := UK σ q st) (fun a => kOnly_uk (q := q) (st := st) (hdrop_File a)) k4 h5

/-- **`sys_pipe`** (`syscall.rs:456-477`): a pipe, the fd table, a stack
array of the two fds and its `copy_out`. -/
theorem sys_pipe_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {pipe : Mm.St → Rust.Out (Rust.Result (UInt64 × UInt64) Mm.Errno × Mm.St)}
    {FdTable_insert : Mm.FdTable → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.FdTable × Mm.St)}
    {FdTable_remove : Mm.FdTable → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.FdTable × Mm.St)}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)} (E : Pre c σ s q p st) (hpipe : KOnly σ pipe)
    (hFdTable_insert : ∀ a b, KOnlyM σ (FdTable_insert a b)) (hFdTable_remove : ∀ a b, KOnlyM σ (FdTable_remove a b))
    (hdrop_File : ∀ a, KOnly σ (drop_File a)) {fds : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_pipe c pipe FdTable_insert FdTable_remove drop_File p fds st = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_pipe at h
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := uk_check (uk_refl σ q st) h0
  refine res_cases h (fun e h => by cases h; exact k0) (fun x h => ?_)
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_kOnly k0 hpipe h1
  refine res_cases h (fun e h => by cases h; exact k1) (fun x1 h => ?_)
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_files (p := p) k1 (hFdTable_insert _ _) h2
  refine res_cases h (fun e h => ?_) (fun rfd h => ?_)
  · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_kOnly (f := drop_File x1.2) k2 (hdrop_File _) h3
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := uk_files (p := p) k2 (hFdTable_insert _ _) h3
  refine res_cases h (fun e h => ?_) (fun wfd h => ?_)
  · obtain ⟨t9, h9, h⟩ := Rust.bind_eq_ok h
    have k9 := uk_files (p := p) k3 (hFdTable_remove _ _) h9
    obtain ⟨t10, h10, h⟩ := Rust.bind_eq_ok h
    cases h
    exact dropResM_inv (P := UK σ q st) (fun a => kOnly_uk (q := q) (st := st) (hdrop_File a)) k9 h10
  obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
  obtain ⟨k5, kb5, hw5⟩ := uk_stackBuf E k3 (by decide) h5
  obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
  obtain ⟨m, hm, h⟩ := Rust.bind_eq_ok h
  have k6 := uk_copyFromList k5 (subslice_kernelBuf kb5 hw5 h6) hm
  obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
  obtain ⟨m1, hm1, h⟩ := Rust.bind_eq_ok h
  have k7 := uk_copyFromList k6 (subslice_kernelBuf kb5 hw5 h7) hm1
  obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
  have k8 := copy_out_uk E k7 h8
  refine res_cases h (fun e h => by cases h; exact k8) (fun _ h => by cases h; exact k8)

/-- **`sys_kill`** (`syscall.rs:410-420`): the process table only. -/
theorem sys_kill_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {find : UInt32 → Mm.St → Rust.Out (Option UInt64 × Mm.St)} {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} {drop_Process : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)}
    {kill : UInt32 → Mm.St → Rust.Out (Rust.Result Unit Mm.Errno × Mm.St)} (E : Pre c σ s q p st)
    (hfind : ∀ a, KOnly σ (find a)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    (hProcess_parent : ∀ a, KOnly σ (Process_parent a)) (hdrop_Process : ∀ a, KOnly σ (drop_Process a))
    (hProcess_status : ∀ a, KOnly σ (Process_status a)) (hkill : ∀ a, KOnly σ (kill a)) {pid : UInt64}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_kill c find Process_pid Process_parent drop_Process Process_status kill p pid st = .ok r) :
    UK σ q st r.2 := by
  have _ := E
  unfold Mm.sys_kill at h
  refine res_cases h (fun e h => by cases h; exact uk_refl σ q st) (fun pid1 h => ?_)
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := uk_kOnly (uk_refl σ q st) (hfind _) h0
  refine res_cases h (fun e h => by cases h; exact k0) (fun target h => ?_)
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_kOnly k0 (hProcess_pid _) h1
  obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
  have k4 : UK σ q st t4.2 := by
    rcases ite_ok h4 with ⟨_, h4⟩ | ⟨_, h4⟩
    · obtain ⟨t2, h2, h4⟩ := Rust.bind_eq_ok h4
      have k2 := uk_kOnly k1 (hProcess_parent _) h2
      obtain ⟨t3, h3, h4⟩ := Rust.bind_eq_ok h4
      have k3 := uk_kOnly k2 (hProcess_pid _) h3
      cases h4
      exact k3
    · cases h4
      exact k1
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_kOnly (f := drop_Process target) k4 (hdrop_Process _) h5
  · obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
    have k5 := uk_kOnly k4 (hProcess_status _) h5
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
      cases h
      exact uk_kOnly (f := drop_Process target) k5 (hdrop_Process _) h6
    · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
      have k6 := uk_kOnly k5 (hkill _) h6
      obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
      have k7 := mapResM_inv (P := UK σ q st) (fun a s r hs h => by cases h; exact hs) k6 h7
      obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
      cases h
      exact uk_kOnly (f := drop_Process target) k7 (hdrop_Process _) h8

/-- The join point of `sys_setfg`. -/
theorem sys_setfg_j_uk {c : Mm.Ctx} {σ : Sys} {q : Nat} {p : UInt64} {st cur : Mm.St}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {set_foreground_by : UInt32 → UInt32 → Mm.St → Rust.Out (UInt32 × Mm.St)} (k : UK σ q st cur)
    (hProcess_pid : ∀ a, KOnly σ (Process_pid a)) (hset_foreground_by : ∀ a b, KOnly σ (set_foreground_by a b))
    {pgid : UInt32} {x : Bool} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_setfg.j c Process_pid set_foreground_by p pgid x cur = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_setfg.j at h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact k
  · obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
    have k1 := uk_kOnly k (hProcess_pid _) h1
    obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_kOnly (f := set_foreground_by pgid t1.1) k1 (hset_foreground_by _ _) h2

/-- **`sys_setfg`** (`syscall.rs:423-449`): the process table and the
console's foreground only. -/
theorem sys_setfg_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {session : Mm.St → Rust.Out (UInt32 × Mm.St)} {Process_sid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} {foreground : Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} {foreground_setter : Mm.St → Rust.Out (UInt32 × Mm.St)}
    {set_foreground_by : UInt32 → UInt32 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {group_in_session : UInt32 → UInt32 → Mm.St → Rust.Out (Bool × Mm.St)}
    {find : UInt32 → Mm.St → Rust.Out (Option UInt64 × Mm.St)} {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {drop_Process : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)} (E : Pre c σ s q p st) (hsession : KOnly σ session)
    (hProcess_sid : ∀ a, KOnly σ (Process_sid a)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    (hforeground : KOnly σ foreground) (hProcess_pgid : ∀ a, KOnly σ (Process_pgid a))
    (hforeground_setter : KOnly σ foreground_setter) (hset_foreground_by : ∀ a b, KOnly σ (set_foreground_by a b))
    (hgroup_in_session : ∀ a b, KOnly σ (group_in_session a b)) (hfind : ∀ a, KOnly σ (find a))
    (hProcess_parent : ∀ a, KOnly σ (Process_parent a)) (hdrop_Process : ∀ a, KOnly σ (drop_Process a))
    {pgid : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_setfg c session Process_sid Process_pid foreground Process_pgid foreground_setter set_foreground_by
      group_in_session find Process_parent drop_Process p pgid st = .ok r) : UK σ q st r.2 := by
  have _ := E
  unfold Mm.sys_setfg at h
  refine res_cases h (fun e h => by cases h; exact uk_refl σ q st) (fun pgid1 h => ?_)
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := uk_kOnly (uk_refl σ q st) hsession h0
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 : UK σ q st t2.2 := by
    rcases ite_ok h2 with ⟨_, h2⟩ | ⟨_, h2⟩
    · cases h2
      exact k0
    · obtain ⟨t1, h1, h2⟩ := Rust.bind_eq_ok h2
      cases h2
      exact uk_kOnly (f := Process_sid p) k0 (hProcess_sid _) h1
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact k2
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := uk_kOnly k2 (hProcess_pid _) h3
  obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
  have k4 := uk_kOnly k3 hforeground h4
  obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
  have k7 : UK σ q st t7.2 := by
    rcases ite_ok h7 with ⟨_, h7⟩ | ⟨_, h7⟩
    · cases h7
      exact k4
    · obtain ⟨t6, h6, h7⟩ := Rust.bind_eq_ok h7
      cases h7
      rcases ite_ok h6 with ⟨_, h6⟩ | ⟨_, h6⟩
      · obtain ⟨t5, h5, h6⟩ := Rust.bind_eq_ok h6
        cases h6
        exact uk_kOnly (f := Process_pgid p) k4 (hProcess_pgid _) h5
      · cases h6
        exact k4
  obtain ⟨t10, h10, h⟩ := Rust.bind_eq_ok h
  have k10 : UK σ q st t10.2 := by
    rcases ite_ok h10 with ⟨_, h10⟩ | ⟨_, h10⟩
    · cases h10
      exact k7
    · obtain ⟨t8, h8, h10⟩ := Rust.bind_eq_ok h10
      have k8 := uk_kOnly k7 hforeground_setter h8
      obtain ⟨t9, h9, h10⟩ := Rust.bind_eq_ok h10
      cases h10
      exact uk_kOnly (f := Process_pid p) k8 (hProcess_pid _) h9
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact k10
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact sys_setfg_j_uk k10 hProcess_pid hset_foreground_by h
  obtain ⟨t13, h13, h⟩ := Rust.bind_eq_ok h
  have k13 := uk_kOnly k10 (hProcess_pgid _) h13
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact sys_setfg_j_uk k13 hProcess_pid hset_foreground_by h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t14, h14, h⟩ := Rust.bind_eq_ok h
    have k14 := uk_kOnly k13 (hProcess_sid _) h14
    obtain ⟨t15, h15, h⟩ := Rust.bind_eq_ok h
    have k15 := uk_kOnly k14 (hgroup_in_session _ _) h15
    exact sys_setfg_j_uk k15 hProcess_pid hset_foreground_by h
  obtain ⟨t16, h16, h⟩ := Rust.bind_eq_ok h
  have k16 := uk_kOnly k13 (hfind _) h16
  obtain ⟨t24, h24, h⟩ := Rust.bind_eq_ok h
  have k24 : UK σ q st t24.2 := isSomeAndM_inv (P := UK σ q st) (fun a s r hs h => by
    obtain ⟨u, hu, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u1, hu1, h⟩ := Rust.bind_eq_ok h
    cases h
    have ku : UK σ q st u.2 := by
      obtain ⟨u17, hu17, hu⟩ := Rust.bind_eq_ok hu
      have ka := uk_kOnly hs (hProcess_parent _) hu17
      obtain ⟨u18, hu18, hu⟩ := Rust.bind_eq_ok hu
      have kb := uk_kOnly ka (hProcess_pid _) hu18
      obtain ⟨u20, hu20, hu⟩ := Rust.bind_eq_ok hu
      have kc : UK σ q st u20.2 := by
        rcases ite_ok hu20 with ⟨_, hu20⟩ | ⟨_, hu20⟩
        · obtain ⟨u19, hu19, hu20⟩ := Rust.bind_eq_ok hu20
          cases hu20
          exact uk_kOnly (f := Process_pgid a) kb (hProcess_pgid _) hu19
        · cases hu20
          exact kb
      obtain ⟨u23, hu23, hu⟩ := Rust.bind_eq_ok hu
      cases hu
      rcases ite_ok hu23 with ⟨_, hu23⟩ | ⟨_, hu23⟩
      · obtain ⟨u21, hu21, hu23⟩ := Rust.bind_eq_ok hu23
        have kd := uk_kOnly kc (hProcess_sid _) hu21
        obtain ⟨u22, hu22, hu23⟩ := Rust.bind_eq_ok hu23
        cases hu23
        exact uk_kOnly (f := Process_sid p) kd (hProcess_sid _) hu22
      · cases hu23
        exact kc
    exact uk_kOnly (f := drop_Process a) ku (hdrop_Process _) hu1) k16 h24
  exact sys_setfg_j_uk k24 hProcess_pid hset_foreground_by h

/-- The join point of `sys_wait` after the `check`. -/
theorem sys_wait_j_1_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St}
    {wait_child : UInt32 → Option UInt32 → Bool → Bool → Mm.St →
      Rust.Out (Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} (E : Pre c σ s q p st) (k : UK σ q st cur)
    (hwait_child : ∀ a b d e, KOnly σ (wait_child a b d e)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {status flags : UInt64} {target : Option UInt32} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_wait.j_1 c wait_child Process_pid p status flags target cur = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_wait.j_1 at h
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := uk_kOnly k (hProcess_pid _) h0
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_kOnly k0 (hwait_child _ _ _ _) h1
  refine res_cases h (fun e h => by cases h; exact k1) (fun x h => ?_)
  rcases opt_ok h with ⟨y, _, hy⟩ | ⟨_, hy⟩
  · rcases ite_ok hy with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
      obtain ⟨k2, _, _⟩ := uk_placeBytes E k1 h2
      obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
      have k3 := copy_out_uk E k2 h3
      refine res_cases h (fun e h => by cases h; exact k3) (fun _ h => by cases h; exact k3)
    · cases h
      exact k1
  · cases hy
    exact k1

theorem sys_wait_j_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St}
    {wait_child : UInt32 → Option UInt32 → Bool → Bool → Mm.St →
      Rust.Out (Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} (E : Pre c σ s q p st) (k : UK σ q st cur)
    (hwait_child : ∀ a b d e, KOnly σ (wait_child a b d e)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {status flags : UInt64} {x : Option UInt32} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_wait.j c wait_child Process_pid p status flags x cur = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_wait.j at h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
    have k4 := uk_check k h4
    refine res_cases h (fun e h => by cases h; exact k4) (fun _ h => ?_)
    exact sys_wait_j_1_uk E k4 hwait_child hProcess_pid h
  · exact sys_wait_j_1_uk E k hwait_child hProcess_pid h

/-- **`sys_wait`** (`syscall.rs:390-408`): the process table, and the exit
code `copy_out` to the caller. -/
theorem sys_wait_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {wait_child : UInt32 → Option UInt32 → Bool → Bool → Mm.St →
      Rust.Out (Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} (E : Pre c σ s q p st)
    (hwait_child : ∀ a b d e, KOnly σ (wait_child a b d e)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {pid status flags : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_wait c wait_child Process_pid p pid status flags st = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_wait at h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact sys_wait_j_uk E (uk_refl σ q st) hwait_child hProcess_pid h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact sys_wait_j_uk E (uk_refl σ q st) hwait_child hProcess_pid h
  · cases h
    exact uk_refl σ q st

/-! ## Byte vectors built in a loop, then copied out -/

/-- A `for` loop over a list building the output vector, then what
follows: each keeps `UK`. -/
theorem uk_forList_then {β : Type} {σ : Sys} {q : Nat} {st : Mm.St} {l : List β} {s0 : List UInt8 × Mm.St}
    {body : β → List UInt8 × Mm.St → Rust.Out (Rust.Ctl (List UInt8 × Mm.St) (Rust.Result UInt64 Mm.Errno × Mm.St))}
    {k : List UInt8 × Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (hs : UK σ q st s0.2)
    (hb : ∀ (a : β) (s : List UInt8 × Mm.St) (r : Rust.Ctl (List UInt8 × Mm.St) (Rust.Result UInt64 Mm.Errno × Mm.St)),
      UK σ q st s.2 → body a s = .ok r →
      CtlOk (fun x : List UInt8 × Mm.St => UK σ q st x.2) (fun x : Rust.Result UInt64 Mm.Errno × Mm.St => UK σ q st x.2) r)
    (hk : ∀ (s : List UInt8 × Mm.St) (r : Rust.Result UInt64 Mm.Errno × Mm.St), UK σ q st s.2 → k s = .ok r → UK σ q st r.2)
    (h : Rust.bind (Rust.forList l s0 body) (fun t => Rust.loopThen t k (fun r => .ok r)) = .ok r) : UK σ q st r.2 := by
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  exact loopThen_ok (P := fun x : Rust.Result UInt64 Mm.Errno × Mm.St => UK σ q st x.2) h (forList_inv hb l s0 t hs ht) hk
    (fun (x : Rust.Result UInt64 Mm.Errno × Mm.St) (r : Rust.Result UInt64 Mm.Errno × Mm.St) hx h => by cases h; exact hx)

/-- The output vector placed in a kernel buffer and copied out. -/
theorem uk_place_out {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} {buf : UInt64}
    {l : List UInt8} {r : Rust.Result UInt64 Mm.Errno × Mm.St} (E : Pre c σ s q p st) (k : UK σ q st cur)
    (h : Rust.bind (Rust.placeBytes cur.mem cur.bufs l) (fun t =>
      Rust.bind (Mm.copy_out c p buf t.1 { cur with mem := t.2.1, bufs := t.2.2 }) (fun t1 =>
      @Rust.Result.rec Unit Mm.Errno (fun _ => Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St))
        (fun _ => .ok (Rust.Result.ok (0 : UInt64), t1.2)) (fun e => .ok (Rust.Result.err e, t1.2)) t1.1)) = .ok r) :
    UK σ q st r.2 := by
  obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
  obtain ⟨k4, _, _⟩ := uk_placeBytes E k h4
  obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
  have k5 := copy_out_uk E k4 h5
  exact res_cases h (fun e h => by cases h; exact k5) (fun _ h => by cases h; exact k5)

/-- **`sys_hwinfo`** (`syscall.rs:539-560`): the boot information, a
vector and stack arrays, and its `copy_out`. -/
theorem sys_hwinfo_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {boot_info : Mm.St → Rust.Out (Mm.BootInfo × Mm.St)} (E : Pre c σ s q p st) (hboot_info : KOnly σ boot_info)
    {buf : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St} (h : Mm.sys_hwinfo c boot_info p buf st = .ok r) :
    UK σ q st r.2 := by
  unfold Mm.sys_hwinfo at h
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := uk_kOnly (uk_refl σ q st) hboot_info h0
  obtain ⟨g, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g1, _, h⟩ := Rust.bind_eq_ok h
  have k1 : UK σ q st { t.2 with heap := g1 } := uk_grow k0
  refine uk_forList_then (s0 := (_, { t.2 with heap := g1 })) k1 (fun a s r' hs h => ?_) (fun s1 r' hs1 h => ?_) h
  · obtain ⟨g2, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_grow hs
  refine uk_forList_then hs1 (fun a s r' hs h => ?_) (fun s3 r' hs3 h => ?_) h
  · obtain ⟨g2, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_grow hs
  refine uk_forList_then hs3 (fun a s r' hs h => ?_) (fun s5 r' hs5 h => uk_place_out (l := s5.1) (cur := s5.2) E hs5 h) h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  obtain ⟨k1, kb1, hw1⟩ := uk_stackBuf E hs (by decide) h1
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨m, hm, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_copyFromList k1 (subslice_kernelBuf kb1 hw1 h2) hm
  obtain ⟨g2, _, h⟩ := Rust.bind_eq_ok h
  cases h
  exact uk_grow k2

/-- **`sys_sysinfo`** (`syscall.rs:519-537`): statistics snapshots, a
vector, and its `copy_out`. -/
theorem sys_sysinfo_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {stats : Mm.St → Rust.Out (Mm.KernelStats × Mm.St)} {os_stats : Mm.St → Rust.Out (Mm.OsStats × Mm.St)}
    {uptime : Mm.St → Rust.Out (Nat × Mm.St)}
    {KernelStats_cpus_online : Mm.KernelStats → Mm.St → Rust.Out (UInt64 × Mm.St)} (E : Pre c σ s q p st)
    (hstats : KOnly σ stats) (hos_stats : KOnly σ os_stats) (huptime : KOnly σ uptime)
    (hKernelStats_cpus_online : ∀ a, KOnly σ (KernelStats_cpus_online a)) {buf : UInt64}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_sysinfo c stats os_stats uptime KernelStats_cpus_online p buf st = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_sysinfo at h
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := uk_kOnly (uk_refl σ q st) hstats h0
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_kOnly k0 hos_stats h1
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_kOnly k1 huptime h2
  obtain ⟨g, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g1, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g2, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := uk_kOnly (uk_grow k2) (hKernelStats_cpus_online _) h3
  obtain ⟨g3, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g4, _, h⟩ := Rust.bind_eq_ok h
  have k4 : UK σ q st { t3.2 with heap := g4 } := uk_grow k3
  refine uk_forList_then (s0 := (_, { t3.2 with heap := g4 })) k4 (fun a s r' hs h => ?_)
    (fun s1 r' hs1 h => uk_place_out (l := s1.1) (cur := s1.2) E hs1 h) h
  obtain ⟨g5, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g6, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g7, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g8, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨g9, _, h⟩ := Rust.bind_eq_ok h
  cases h
  exact uk_grow hs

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

/-- **`sys_procinfo`** (`syscall.rs:493-517`): the process table, the
processes' memory maps read (`Mm::mapped_pages`), a vector and stack
arrays, and its `copy_out`. -/
theorem sys_procinfo_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {list : Mm.St → Rust.Out (List UInt64 × Mm.St)} {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} {Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_state : UInt64 → Mm.St → Rust.Out (UInt8 × Mm.St)} {Process_cpu : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {Process_cpus_ran : UInt64 → Mm.St → Rust.Out (UInt8 × Mm.St)}
    {Process_syscall : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_cpu_time : UInt64 → Mm.St → Rust.Out (Nat × Mm.St)}
    {Process_open_fds : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)}
    {Process_name : UInt64 → Mm.St → Rust.Out (List UInt8 × Mm.St)}
    {drop_Process : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)} (E : Pre c σ s q p st) (hlist : KOnly σ list)
    (hProcess_pid : ∀ a, KOnly σ (Process_pid a)) (hProcess_parent : ∀ a, KOnly σ (Process_parent a))
    (hProcess_pgid : ∀ a, KOnly σ (Process_pgid a)) (hProcess_state : ∀ a, KOnly σ (Process_state a))
    (hProcess_cpu : ∀ a, KOnly σ (Process_cpu a)) (hProcess_cpus_ran : ∀ a, KOnly σ (Process_cpus_ran a))
    (hProcess_syscall : ∀ a, KOnly σ (Process_syscall a)) (hProcess_cpu_time : ∀ a, KOnly σ (Process_cpu_time a))
    (hProcess_open_fds : ∀ a, KOnly σ (Process_open_fds a)) (hProcess_name : ∀ a, KOnly σ (Process_name a))
    (hdrop_Process : ∀ a, KOnly σ (drop_Process a)) {buf max : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_procinfo c list Process_pid Process_parent Process_pgid Process_state Process_cpu Process_cpus_ran
      Process_syscall Process_cpu_time Process_open_fds Process_name drop_Process p buf max st = .ok r) :
    UK σ q st r.2 := by
  unfold Mm.sys_procinfo at h
  have hd := fun a => kOnly_uk (q := q) (st := st) (hdrop_Process a)
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := uk_kOnly (uk_refl σ q st) hlist h0
  obtain ⟨t1, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_check k0 h2
  refine res_cases h (fun e h => ?_) (fun x h => ?_)
  · obtain ⟨u, hu, h⟩ := Rust.bind_eq_ok h
    cases h
    exact dropListM_inv (P := UK σ q st) hd _ _ _ k2 hu
  obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
  refine uk_forList_then (s0 := (_, t2.2)) k2 (fun a s r' hs h => ?_) (fun s1 r' hs1 h => ?_) h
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
    have k13 := with_mm_uk (uk_grow k11) (fun m s r hs h => by
      obtain ⟨g, _, h⟩ := Rust.bind_eq_ok h
      cases h
      exact hs) h13
    obtain ⟨g13, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u14, h14, h⟩ := Rust.bind_eq_ok h
    have k14 := uk_kOnly (uk_grow k13) (hProcess_open_fds _) h14
    obtain ⟨g14, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u15, h15, h⟩ := Rust.bind_eq_ok h
    have k14' : UK σ q st { u14.2 with heap := g14 } := uk_grow k14
    obtain ⟨k15, kb15, hw15⟩ := uk_stackBuf E k14' (by decide) h15
    obtain ⟨u16, h16, h⟩ := Rust.bind_eq_ok h
    have k16 := uk_kOnly k15 (hProcess_name _) h16
    obtain ⟨u17, h17, h⟩ := Rust.bind_eq_ok h
    obtain ⟨u18, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨m1, hm1, h⟩ := Rust.bind_eq_ok h
    have k17 := uk_copyFromList k16 (subslice_kernelBuf kb15 hw15 h17) hm1
    obtain ⟨g17, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_grow k17
  · obtain ⟨t19, h19, h⟩ := Rust.bind_eq_ok h
    obtain ⟨k19, _, _⟩ := uk_placeBytes E hs1 h19
    obtain ⟨t20, h20, h⟩ := Rust.bind_eq_ok h
    have k20 := copy_out_uk E k19 h20
    refine res_cases h (fun e h => ?_) (fun _ h => ?_)
    · obtain ⟨u, hu, h⟩ := Rust.bind_eq_ok h
      cases h
      exact dropListM_inv (P := UK σ q st) hd _ _ _ k20 hu
    · obtain ⟨u, hu, h⟩ := Rust.bind_eq_ok h
      cases h
      exact dropListM_inv (P := UK σ q st) hd _ _ _ k20 hu

end PtOs.MmRust

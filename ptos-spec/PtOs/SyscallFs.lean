/-!
# The file system calls, translated from Rust: they keep `UK`

`sys_write`, `sys_read`, `sys_open`, `sys_readdir`, `sys_chdir`,
`sys_getcwd`, `sys_stat` and `sys_ioctl` (`os/src/syscall.rs`) touch only
kernel objects (the VFS, the fd table, the console: opaque functions, `KOnly`),
kernel buffers (the stack and heap buffers) and, through `copy_in`/`copy_out`,
the calling process's own frames: each keeps `UK σ q st` (the framework of
`SyscallRust.lean`; `sys_close_uk` is there).
-/

import PtOs.SyscallRust

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-- `sys_getcwd` (`syscall.rs:571-580`): a heap byte list copied out. -/
theorem sys_getcwd_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    (E : Pre c σ s q p st) {buf len : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_getcwd c p buf len st = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_getcwd at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact uk_refl σ q st
  · obtain ⟨hp, _, h⟩ := Rust.bind_eq_ok h
    have k1 : UK σ q st { st with heap := hp } := uk_same (uk_refl σ q st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
    obtain ⟨k2, _, _⟩ := uk_placeBytes E k1 h1
    obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
    have k3 := copy_out_uk E k2 h2
    exact res_cases h (fun e h => by cases h; exact k3) (fun x h => by cases h; exact k3)

/-- `sys_chdir` (`syscall.rs:562-569`): the VFS and the working directory. -/
theorem sys_chdir_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {normalize : List UInt8 → List UInt8 → Mm.St → Rust.Out (Rust.Result (List UInt8) Mm.Errno × Mm.St)}
    {lookup : List UInt8 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {Inode_kind : UInt64 → Mm.St → Rust.Out (Mm.Kind × Mm.St)} {drop_Inode : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    (E : Pre c σ s q p st) (hnormalize : ∀ a b, KOnly σ (normalize a b)) (hlookup : ∀ a, KOnly σ (lookup a))
    (hInode_kind : ∀ a, KOnly σ (Inode_kind a)) (hdrop_Inode : ∀ a, KOnly σ (drop_Inode a)) {path : UInt64}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_chdir c normalize lookup Inode_kind drop_Inode p path st = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_chdir at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  have k1 := path_arg_uk E (uk_refl σ q st) hnormalize hlookup hInode_kind hdrop_Inode ht
  refine res_cases h (fun e h => by cases h; exact k1) (fun x h => ?_)
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_kOnly k1 (hlookup _) h1
  refine res_cases h (fun e h => by cases h; exact k2) (fun n h => ?_)
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k3 := uk_kOnly k2 (hInode_kind _) h2
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k4 := uk_kOnly (f := drop_Inode n) k3 (hdrop_Inode n) h3
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact k4
  · cases h
    exact uk_same k4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- `sys_stat` (`syscall.rs:582-590`): a 16-byte stack buffer filled from
the VFS and copied out. -/
theorem sys_stat_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {normalize : List UInt8 → List UInt8 → Mm.St → Rust.Out (Rust.Result (List UInt8) Mm.Errno × Mm.St)}
    {lookup : List UInt8 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {Inode_kind : UInt64 → Mm.St → Rust.Out (Mm.Kind × Mm.St)} {drop_Inode : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {Inode_size : UInt64 → Mm.St → Rust.Out (UInt64 × Mm.St)}
    (E : Pre c σ s q p st) (hnormalize : ∀ a b, KOnly σ (normalize a b)) (hlookup : ∀ a, KOnly σ (lookup a))
    (hInode_kind : ∀ a, KOnly σ (Inode_kind a)) (hdrop_Inode : ∀ a, KOnly σ (drop_Inode a))
    (hInode_size : ∀ a, KOnly σ (Inode_size a)) {path buf : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_stat c normalize lookup Inode_kind drop_Inode Inode_size p path buf st = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_stat at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  have k1 := path_arg_uk E (uk_refl σ q st) hnormalize hlookup hInode_kind hdrop_Inode ht
  refine res_cases h (fun e h => by cases h; exact k1) (fun x h => ?_)
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_kOnly k1 (hlookup _) h1
  refine res_cases h (fun e h => by cases h; exact k2) (fun n h => ?_)
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  obtain ⟨k3, kb, hw⟩ := uk_stackBuf E k2 (by decide) h2
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have kb3 := subslice_kernelBuf kb hw h3
  obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
  have k4 := uk_kOnly k3 (hInode_kind _) h4
  obtain ⟨m, hm, h⟩ := Rust.bind_eq_ok h
  have k5 := uk_copyFromList k4 kb3 hm
  obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
  have kb5 := subslice_kernelBuf kb hw h5
  obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
  have k6 := uk_kOnly k5 (hInode_size _) h6
  obtain ⟨m1, hm1, h⟩ := Rust.bind_eq_ok h
  have k7 := uk_copyFromList k6 kb5 hm1
  obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
  have k8 := copy_out_uk E k7 h7
  refine res_cases h (fun e h => ?_) (fun x h => ?_)
  · obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_kOnly (f := drop_Inode n) k8 (hdrop_Inode n) h8
  · obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
    cases h
    exact uk_kOnly (f := drop_Inode n) k8 (hdrop_Inode n) h8

theorem sys_ioctl_j_uk {c : Mm.Ctx} {σ : Sys} {q : Nat} {st cur : Mm.St}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)} (hdrop_File : ∀ a, KOnly σ (drop_File a))
    {file : UInt64} {x : Rust.Result UInt64 Mm.Errno} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (k : UK σ q st cur) (h : Mm.sys_ioctl.j c drop_File file x cur = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_ioctl.j at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  cases h
  exact uk_kOnly (f := drop_File file) k (hdrop_File file) ht

/-- `sys_ioctl` (`syscall.rs:592-604`): the console and the VFS only. -/
theorem sys_ioctl_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {Process_fd : UInt64 → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {File_kind : UInt64 → Mm.St → Rust.Out (Mm.FileKind × Mm.St)}
    {set_raw_as : Bool → UInt32 → Mm.St → Rust.Out (Rust.Result Unit Mm.Errno × Mm.St)}
    {Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {File_available : UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    (E : Pre c σ s q p st) (hProcess_fd : ∀ a b, KOnly σ (Process_fd a b)) (hdrop_File : ∀ a, KOnly σ (drop_File a))
    (hFile_kind : ∀ a, KOnly σ (File_kind a)) (hset_raw_as : ∀ a b, KOnly σ (set_raw_as a b))
    (hProcess_pgid : ∀ a, KOnly σ (Process_pgid a)) (hFile_available : ∀ a, KOnly σ (File_available a))
    {fd req arg : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_ioctl c Process_fd drop_File File_kind set_raw_as Process_pgid File_available p fd req arg st = .ok r) :
    UK σ q st r.2 := by
  have _ := E
  unfold Mm.sys_ioctl at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  refine res_cases h (fun e h => by cases h; exact uk_refl σ q st) (fun x h => ?_)
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_kOnly (uk_refl σ q st) (hProcess_fd _ _) h1
  refine res_cases h (fun e h => by cases h; exact k1) (fun file h => ?_)
  have hmap : ∀ {α : Type} {x : Rust.Result α Mm.Errno} {g : α → UInt64} {cur : Mm.St}
      {r : Rust.Result UInt64 Mm.Errno × Mm.St}, UK σ q st cur →
      Rust.mapResM (fun (a : α) (s : Mm.St) => .ok (g a, s)) x cur = .ok r → UK σ q st r.2 :=
    fun k h => mapResM_inv (P := UK σ q st) (fun a s r hs hr => by cases hr; exact hs) k h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
    have k2 := uk_kOnly k1 (hFile_kind _) h2
    obtain ⟨fk, st4⟩ := t2
    cases fk with
    | Console =>
      obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
      have k3 := uk_kOnly k2 (hProcess_pgid _) h3
      obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
      have k4 := uk_kOnly k3 (hset_raw_as _ _) h4
      obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
      exact sys_ioctl_j_uk hdrop_File (hmap k4 h5) h
    | Inode f0 => exact sys_ioctl_j_uk hdrop_File k2 h
    | Null => exact sys_ioctl_j_uk hdrop_File k2 h
    | PipeRead f0 => exact sys_ioctl_j_uk hdrop_File k2 h
    | PipeWrite f0 => exact sys_ioctl_j_uk hdrop_File k2 h
    | Capture f0 => exact sys_ioctl_j_uk hdrop_File k2 h
  · rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
      have k6 := uk_kOnly k1 (hFile_available _) h6
      obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
      exact sys_ioctl_j_uk hdrop_File (hmap k6 h7) h
    · rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
        exact sys_ioctl_j_uk hdrop_File (uk_kOnly k1 (hFile_kind _) h8) h
      · exact sys_ioctl_j_uk hdrop_File k1 h

/-- `sys_read` (`syscall.rs:280-287`): the file read into a heap buffer,
copied out. -/
theorem sys_read_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {Process_fd : UInt64 → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {File_read_as : UInt64 → Rust.Slice → Option UInt32 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    (E : Pre c σ s q p st) (hProcess_fd : ∀ a b, KOnly σ (Process_fd a b))
    (hFile_read_as : ∀ a b o, KOnly σ (File_read_as a b o)) (hProcess_pgid : ∀ a, KOnly σ (Process_pgid a))
    (hdrop_File : ∀ a, KOnly σ (drop_File a)) {fd buf len : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_read c Process_fd File_read_as Process_pgid drop_File p fd buf len st = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_read at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  refine res_cases h (fun e h => by cases h; exact uk_refl σ q st) (fun x h => ?_)
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_kOnly (uk_refl σ q st) (hProcess_fd _ _) h1
  refine res_cases h (fun e h => by cases h; exact k1) (fun file h => ?_)
  have hd : ∀ {cur : Mm.St} {r : Unit × Mm.St}, UK σ q st cur → drop_File file cur = .ok r → UK σ q st r.2 :=
    fun k h => uk_kOnly (f := drop_File file) k (hdrop_File file) h
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 : UK σ q st t2.2 := by
    rw [check_uk h2]
    exact k1
  refine res_cases h (fun e h => ?_) (fun x2 h => ?_)
  · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
    cases h
    exact hd k2 h3
  · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
    obtain ⟨k3, _, _⟩ := uk_heapBuf E k2 h3
    obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
    have k4 := uk_kOnly k3 (hProcess_pgid _) h4
    obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
    have k5 := uk_kOnly k4 (hFile_read_as _ _ _) h5
    refine res_cases h (fun e h => ?_) (fun n h => ?_)
    · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
      cases h
      exact hd k5 h6
    · obtain ⟨t6, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
      have k7 := copy_out_uk E k5 h7
      refine res_cases h (fun e h => ?_) (fun x4 h => ?_)
      · obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
        cases h
        exact hd k7 h8
      · obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
        cases h
        exact hd k7 h8

theorem sys_readdir_j_uk {c : Mm.Ctx} {σ : Sys} {q : Nat} {st cur : Mm.St}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)} (hdrop_File : ∀ a, KOnly σ (drop_File a))
    {file : UInt64} {x : Rust.Result UInt64 Mm.Errno} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (k : UK σ q st cur) (h : Mm.sys_readdir.j c drop_File file x cur = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_readdir.j at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  cases h
  exact uk_kOnly (f := drop_File file) k (hdrop_File file) ht

/-- `sys_readdir` (`syscall.rs:311-329`): the next entry, built on the heap
and copied out. -/
theorem sys_readdir_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {Process_fd : UInt64 → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {File_readdir_peek : UInt64 → Mm.St → Rust.Out (Rust.Result (Option (UInt64 × Mm.Kind × List UInt8)) Mm.Errno × Mm.St)}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {File_readdir_advance : UInt64 → UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    (E : Pre c σ s q p st) (hProcess_fd : ∀ a b, KOnly σ (Process_fd a b))
    (hFile_readdir_peek : ∀ a, KOnly σ (File_readdir_peek a)) (hdrop_File : ∀ a, KOnly σ (drop_File a))
    (hFile_readdir_advance : ∀ a b, KOnly σ (File_readdir_advance a b)) {fd buf len : UInt64}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_readdir c Process_fd File_readdir_peek drop_File File_readdir_advance p fd buf len st = .ok r) :
    UK σ q st r.2 := by
  unfold Mm.sys_readdir at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  refine res_cases h (fun e h => by cases h; exact uk_refl σ q st) (fun x h => ?_)
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_kOnly (uk_refl σ q st) (hProcess_fd _ _) h1
  refine res_cases h (fun e h => by cases h; exact k1) (fun file h => ?_)
  have hd : ∀ {cur : Mm.St} {r : Unit × Mm.St}, UK σ q st cur → drop_File file cur = .ok r → UK σ q st r.2 :=
    fun k h => uk_kOnly (f := drop_File file) k (hdrop_File file) h
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_kOnly k1 (hFile_readdir_peek _) h2
  refine res_cases h (fun e h => ?_) (fun o h => ?_)
  · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
    cases h
    exact hd k2 h3
  · cases o with
    | none => exact sys_readdir_j_uk hdrop_File k2 h
    | some v =>
      obtain ⟨pos, kind, name⟩ := v
      obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨hp, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨hp1, _, h⟩ := Rust.bind_eq_ok h
      have k3 : UK σ q st { t2.2 with heap := hp1 } := uk_same k2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
        cases h
        exact hd k3 h4
      · obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
        obtain ⟨k4, _, _⟩ := uk_placeBytes E k3 h4
        obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
        have k5 := copy_out_uk E k4 h5
        refine res_cases h (fun e h => ?_) (fun x4 h => ?_)
        · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
          cases h
          exact hd k5 h6
        · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
          exact sys_readdir_j_uk hdrop_File (uk_kOnly k5 (hFile_readdir_advance _ _) h6) h

/-- `sys_open` (`syscall.rs:289-303`): the VFS and the fd table. -/
theorem sys_open_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {normalize : List UInt8 → List UInt8 → Mm.St → Rust.Out (Rust.Result (List UInt8) Mm.Errno × Mm.St)}
    {lookup : List UInt8 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {Inode_kind : UInt64 → Mm.St → Rust.Out (Mm.Kind × Mm.St)} {drop_Inode : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {is_read_only : List UInt8 → Mm.St → Rust.Out (Bool × Mm.St)}
    {«open» : List UInt8 → UInt32 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {FdTable_insert : Mm.FdTable → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.FdTable × Mm.St)}
    (E : Pre c σ s q p st) (hnormalize : ∀ a b, KOnly σ (normalize a b)) (hlookup : ∀ a, KOnly σ (lookup a))
    (hInode_kind : ∀ a, KOnly σ (Inode_kind a)) (hdrop_Inode : ∀ a, KOnly σ (drop_Inode a))
    (his_read_only : ∀ a, KOnly σ (is_read_only a)) (hopen : ∀ a b, KOnly σ («open» a b))
    (hFdTable_insert : ∀ a b, KOnlyM σ (FdTable_insert a b)) {path : UInt64} {flags : UInt32}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_open c normalize lookup Inode_kind drop_Inode is_read_only «open» FdTable_insert p path flags st = .ok r) :
    UK σ q st r.2 := by
  unfold Mm.sys_open at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  have k1 := path_arg_dir_uk E (uk_refl σ q st) hnormalize hlookup hInode_kind hdrop_Inode ht
  refine res_cases h (fun e h => by cases h; exact k1) (fun x h => ?_)
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_kOnly k1 (hlookup _) h1
  have hdi := fun a => kOnly_uk (q := q) (st := st) (hdrop_Inode a)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
    cases h
    exact dropResM_inv (P := UK σ q st) hdi k2 h3
  · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
    have k3 : UK σ q st t3.2 := isOkAndM_inv (P := UK σ q st) (fun a s r hs hr => by
      obtain ⟨u, hu, hr⟩ := Rust.bind_eq_ok hr
      cases hr
      exact uk_kOnly (f := Inode_kind a) hs (hInode_kind a) hu) k2 h3
    obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
    have k5 : UK σ q st t5.2 := by
      rcases ite_ok h5 with ⟨_, h5⟩ | ⟨_, h5⟩
      · obtain ⟨t4, h4, h5⟩ := Rust.bind_eq_ok h5
        cases h5
        exact uk_kOnly k3 (his_read_only _) h4
      · cases h5
        exact k3
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
      cases h
      exact dropResM_inv (P := UK σ q st) hdi k5 h6
    · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
      have k6 := uk_kOnly k5 (hopen _ _) h6
      refine res_cases h (fun e h => ?_) (fun f h => ?_)
      · obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
        cases h
        exact dropResM_inv (P := UK σ q st) hdi k6 h7
      · obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
        have k7 := uk_files (p := p) k6 (hFdTable_insert _ _) h7
        obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
        have k8 : UK σ q st t8.2 :=
          mapResM_inv (P := UK σ q st) (fun a s r hs hr => by cases hr; exact hs) k7 h8
        obtain ⟨t9, h9, h⟩ := Rust.bind_eq_ok h
        cases h
        exact dropResM_inv (P := UK σ q st) hdi k8 h9

/-- `sys_write` (`syscall.rs:258-278`): chunks copied in to a heap buffer,
then written to the file, in a loop. -/
theorem sys_write_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {Process_fd : UInt64 → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {File_write : UInt64 → Rust.Slice → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    (E : Pre c σ s q p st) (hProcess_fd : ∀ a b, KOnly σ (Process_fd a b))
    (hFile_write : ∀ a b, KOnly σ (File_write a b)) (hdrop_File : ∀ a, KOnly σ (drop_File a))
    {fd buf len : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_write c Process_fd File_write drop_File p fd buf len st = .ok r) : UK σ q st r.2 := by
  unfold Mm.sys_write at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  refine res_cases h (fun e h => by cases h; exact uk_refl σ q st) (fun x h => ?_)
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_kOnly (uk_refl σ q st) (hProcess_fd _ _) h1
  refine res_cases h (fun e h => by cases h; exact k1) (fun file h => ?_)
  have hd : ∀ {cur : Mm.St} {r : Unit × Mm.St}, UK σ q st cur → drop_File file cur = .ok r → UK σ q st r.2 :=
    fun k h => uk_kOnly (f := drop_File file) k (hdrop_File file) h
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 : UK σ q st t2.2 := by
    rw [check_uk h2]
    exact k1
  refine res_cases h (fun e h => ?_) (fun x2 h => ?_)
  · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
    cases h
    exact hd k2 h3
  · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
    obtain ⟨k3, kb, hw⟩ := uk_heapBuf E k2 h3
    obtain ⟨t12, h12, h⟩ := Rust.bind_eq_ok h
    have hl : CtlOk (fun x : UInt64 × Mm.St => UK σ q st x.2)
        (fun x : Rust.Result UInt64 Mm.Errno × Mm.St => UK σ q st x.2) t12 := by
      refine loopDec_ok h12 k3 (fun s1 c1 hs hb => ?_)
      rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
      · obtain ⟨t5, _, hb⟩ := Rust.bind_eq_ok hb
        obtain ⟨t6, _, hb⟩ := Rust.bind_eq_ok hb
        obtain ⟨t7, h7, hb⟩ := Rust.bind_eq_ok hb
        obtain ⟨t8, h8, hb⟩ := Rust.bind_eq_ok hb
        have k8 := copy_in_uk E hs (subslice_kernelBuf kb hw h7) h8
        refine res_cases hb (fun e hb => ?_) (fun x3 hb => ?_)
        · obtain ⟨t9, h9, hb⟩ := Rust.bind_eq_ok hb
          cases hb
          exact hd k8 h9
        · obtain ⟨t9, _, hb⟩ := Rust.bind_eq_ok hb
          obtain ⟨t10, h10, hb⟩ := Rust.bind_eq_ok hb
          have k10 := uk_kOnly k8 (hFile_write _ _) h10
          refine res_cases hb (fun e hb => ?_) (fun w hb => ?_)
          · rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
            · obtain ⟨t11, h11, hb⟩ := Rust.bind_eq_ok hb
              cases hb
              exact hd k10 h11
            · cases hb
              exact k10
          · obtain ⟨t11, _, hb⟩ := Rust.bind_eq_ok hb
            rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
            · cases hb
              exact k10
            · cases hb
              exact k10
      · cases hb
        exact hs
    exact loopThen_ok (P := fun x : Rust.Result UInt64 Mm.Errno × Mm.St => UK σ q st x.2) h hl
      (fun s1 r1 hs h => by
        obtain ⟨t13, h13, h⟩ := Rust.bind_eq_ok h
        cases h
        exact hd hs h13)
      (fun x r1 hx h => by cases h; exact hx)

end PtOs.MmRust

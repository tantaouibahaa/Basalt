/-!
# The system call layer, translated from Rust: `sys_spawn`

* `sys_spawn_split` (`syscall.rs:331-388`): a run of `sys_spawn` that
  returns either returns before calling `process::spawn` keeping `UK`
  (`SyscallRust.lean`), or is a `UK` run up to a state `cur`, then one call
  of the translated `process::spawn` from `cur`, whose argument slices
  (`placeAll` of the argument strings) are kernel buffers, ending in the
  final state.
* `sys_spawn_done`: with `MmRust.spawn_done` (`SpawnRust.lean`), every run
  of `sys_spawn` that returns, from `Pre`, is `Done`.
-/

import PtOs.SpawnRust

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-- What a run of `sys_spawn` ends in (state `r2`): `UK`, or a `UK` run to
`cur`, then `spawn` from `cur` with kernel-buffer arguments (`spawn` is
`Mm.spawn` applied to its opaque functions). -/
def SpawnRes (σ : Sys) (q : Nat) (st : Mm.St)
    (spawn : Mm.Image → List Rust.Slice → Mm.SpawnOptions → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St))
    (r2 : Mm.St) : Prop :=
  UK σ q st r2 ∨ ∃ (cur : Mm.St) (img : Mm.Image) (args : List Rust.Slice) (opts : Mm.SpawnOptions)
    (t : Rust.Result UInt32 Mm.Errno × Mm.St), UK σ q st cur ∧ AllKB σ args ∧ spawn img args opts cur = .ok t ∧ r2 = t.2

/-- `UK` after an opaque function of one argument. -/
theorem ukd {α β : Type} {σ : Sys} {q : Nat} {st cur : Mm.St} {d : β → Mm.St → Rust.Out (α × Mm.St)} {a : β}
    {r : α × Mm.St} (k : UK σ q st cur) (h : d a cur = .ok r) (hd : ∀ a, KOnly σ (d a)) : UK σ q st r.2 :=
  uk_kOnly k (hd a) h

/-- `UK` after an opaque function of two arguments. -/
theorem ukd2 {α β γ : Type} {σ : Sys} {q : Nat} {st cur : Mm.St} {d : β → γ → Mm.St → Rust.Out (α × Mm.St)} {a : β}
    {b : γ} {r : α × Mm.St} (k : UK σ q st cur) (h : d a b cur = .ok r) (hd : ∀ a b, KOnly σ (d a b)) : UK σ q st r.2 :=
  uk_kOnly k (hd a b) h

/-- The closure `word` of `sys_spawn` (`syscall.rs:351`) reads a stack
array: the state is unchanged. -/
theorem word_state {ov : Rust.Overflow} {a : Rust.Slice} {i : UInt64} {cur : Mm.St} {r : UInt32 × Mm.St}
    (h : Rust.bind (Rust.mul ov (4 : UInt64) i) (fun t_9 =>
      Rust.bind (Rust.mul ov (4 : UInt64) i) (fun t_10 =>
      Rust.bind (Rust.add ov t_10 (4 : UInt64)) (fun t_11 =>
      Rust.bind (Rust.subslice a t_9 t_11) (fun t_12 =>
      Rust.bind (Rust.readLe32 cur.mem t_12) (fun t_13 =>
      .ok (t_13, cur)))))) = .ok r) : r.2 = cur := by
  obtain ⟨t1, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t2, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t4, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t5, _, h⟩ := Rust.bind_eq_ok h
  cases h
  rfl

/-- `sys_spawn` from `user_frames_available(64)` on (`syscall.rs:375-387`). -/
def spawnTail (c : Mm.Ctx) (drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St))
    (user_frames_available : UInt64 → Mm.St → Rust.Out (Bool × Mm.St))
    (Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St))
    (spawn : Mm.Image → List Rust.Slice → Mm.SpawnOptions → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St))
    (p : UInt64) (path_1 : List UInt8) (args : List (List UInt8)) (files : Mm.FdTable) (pgid : Option UInt32)
    (cur : Mm.St) : Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St) :=
  Rust.bind (user_frames_available (64 : UInt64) cur) (fun t_61 =>
      let st_79 := t_61.2
      (if (!t_61.1) = true then
        Rust.bind (drop_FdTable files st_79) (fun r_23 =>
        let st_80 := r_23.2
        .ok (Rust.Result.err (Mm.Errno.ENOMEM c), st_80))
      else
        (match (Rust.mapErr (fun (x_22 : Unit) => (Mm.Errno.ENOENT c)) (Rust.fromUtf8 path_1)) with
        | .ok x_23 =>
          let name_4 := x_23
          Rust.bind (Rust.placeAll st_79.mem st_79.bufs args) (fun t_62 =>
          let st_81 := { st_79 with mem := t_62.2.1, bufs := t_62.2.2 }
          let argv_5 := t_62.1
          Rust.bind (Process_pid p st_81) (fun t_63 =>
          let st_82 := t_63.2
          let opts_4 := ({ parent := t_63.1, cpu := Option.none, output := Mm.Output.Console, files := Option.some files, pgid := pgid, cwd := Option.some (st_82.Process_cwd p), console_session := false } : Mm.SpawnOptions)
          Rust.bind (spawn (Mm.Image.Named name_4) argv_5 opts_4 st_82) (fun t_64 =>
          let st_83 := t_64.2
          Rust.bind (Rust.mapResM (fun (x_24 : UInt32) (st_84 : Mm.St) =>
            .ok (UInt32.toUInt64 x_24, st_84)) t_64.1 st_83) (fun t_65 =>
          let st_85 := t_65.2
          .ok (t_65.1, st_85)))))
        | .err e_12 =>
          Rust.bind (drop_FdTable files st_79) (fun r_24 =>
          let st_86 := r_24.2
          .ok (Rust.Result.err e_12, st_86)))))

theorem spawn_tail {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)}
    {user_frames_available : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {spawn : Mm.Image → List Rust.Slice → Mm.SpawnOptions → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St)}
    (E : Pre c σ s q p st) (k : UK σ q st cur) (hdrop_FdTable : ∀ a, KOnly σ (drop_FdTable a))
    (huser_frames_available : ∀ a, KOnly σ (user_frames_available a)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {path_1 : List UInt8} {args : List (List UInt8)} {files : Mm.FdTable} {pgid : Option UInt32}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : spawnTail c drop_FdTable user_frames_available Process_pid spawn p path_1 args files pgid cur = .ok r) :
    SpawnRes σ q st spawn r.2 := by
  unfold spawnTail at h
  obtain ⟨u1, hu1, h⟩ := Rust.bind_eq_ok h
  have ku1 := uk_kOnly k (huser_frames_available _) hu1
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨u2, hu2, h⟩ := Rust.bind_eq_ok h
    cases h
    exact Or.inl (uk_kOnly (f := drop_FdTable files) ku1 (hdrop_FdTable files) hu2)
  · refine res_cases h (fun e h => ?_) (fun name h => ?_)
    · obtain ⟨u2, hu2, h⟩ := Rust.bind_eq_ok h
      cases h
      exact Or.inl (uk_kOnly (f := drop_FdTable files) ku1 (hdrop_FdTable files) hu2)
    · obtain ⟨u3, hu3, h⟩ := Rust.bind_eq_ok h
      obtain ⟨ku3, kb3⟩ := uk_placeAll E args u1.2 u3 ku1 hu3
      obtain ⟨u4, hu4, h⟩ := Rust.bind_eq_ok h
      have ku4 := uk_kOnly ku3 (hProcess_pid p) hu4
      obtain ⟨u5, hu5, h⟩ := Rust.bind_eq_ok h
      obtain ⟨u6, hu6, h⟩ := Rust.bind_eq_ok h
      have e6 : u6.2 = u5.2 := mapResM_inv (P := fun x => x = u5.2) (fun a s r hs h => by cases h; exact hs) rfl hu6
      cases h
      exact Or.inr ⟨_, _, _, _, u5, ku4, kb3, hu5, e6⟩

/-- `sys_spawn` from `if flags & 2 != 0` on (`syscall.rs:367-373`). -/
def spawnPg (c : Mm.Ctx) (drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St))
    (Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St))
    (group_in_session : UInt32 → UInt32 → Mm.St → Rust.Out (Bool × Mm.St))
    (Process_sid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St))
    (user_frames_available : UInt64 → Mm.St → Rust.Out (Bool × Mm.St))
    (Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St))
    (spawn : Mm.Image → List Rust.Slice → Mm.SpawnOptions → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St))
    (p : UInt64) (path_1 : List UInt8) (args : List (List UInt8)) (files : Mm.FdTable) (pgid : Option UInt32)
    (flags group : UInt32) (cur : Mm.St) : Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St) :=
  (if (decide ((flags &&& (2 : UInt32)) ≠ (0 : UInt32))) = true then
    Rust.bind (if (decide (group ≠ (0 : UInt32))) = true then
    Rust.bind (Process_pgid p cur) (fun t_30 =>
    let st_34 := t_30.2
    .ok (decide (group ≠ t_30.1), st_34))
    else .ok (false, cur)) (fun t_31 =>
    let st_35 := t_31.2
    Rust.bind (if t_31.1 = true then
    Rust.bind (Process_sid p st_35) (fun t_32 =>
    let st_36 := t_32.2
    Rust.bind (group_in_session group t_32.1 st_36) (fun t_33 =>
    let st_37 := t_33.2
    .ok (!t_33.1, st_37)))
    else .ok (false, st_35)) (fun t_34 =>
    let st_38 := t_34.2
    (if t_34.1 = true then
      Rust.bind (drop_FdTable files st_38) (fun r_12 =>
      let st_39 := r_12.2
      .ok (Rust.Result.err (Mm.Errno.EPERM c), st_39))
    else
      spawnTail c drop_FdTable user_frames_available Process_pid spawn p path_1 args files (Option.some group) st_38)))
  else
    spawnTail c drop_FdTable user_frames_available Process_pid spawn p path_1 args files pgid cur)

theorem spawn_pg {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)}
    {Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {group_in_session : UInt32 → UInt32 → Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_sid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {user_frames_available : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {spawn : Mm.Image → List Rust.Slice → Mm.SpawnOptions → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St)}
    (E : Pre c σ s q p st) (k : UK σ q st cur) (hdrop_FdTable : ∀ a, KOnly σ (drop_FdTable a))
    (hProcess_pgid : ∀ a, KOnly σ (Process_pgid a)) (hgroup_in_session : ∀ a b, KOnly σ (group_in_session a b))
    (hProcess_sid : ∀ a, KOnly σ (Process_sid a))
    (huser_frames_available : ∀ a, KOnly σ (user_frames_available a)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {path_1 : List UInt8} {args : List (List UInt8)} {files : Mm.FdTable} {pgid : Option UInt32}
    {flags group : UInt32} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : spawnPg c drop_FdTable Process_pgid group_in_session Process_sid user_frames_available Process_pid spawn p
      path_1 args files pgid flags group cur = .ok r) :
    SpawnRes σ q st spawn r.2 := by
  unfold spawnPg at h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨u1, hu1, h⟩ := Rust.bind_eq_ok h
    have ku1 : UK σ q st u1.2 := by
      rcases ite_ok hu1 with ⟨_, hu1⟩ | ⟨_, hu1⟩
      · obtain ⟨v, hv, hu1⟩ := Rust.bind_eq_ok hu1
        cases hu1
        exact uk_kOnly (f := Process_pgid p) k (hProcess_pgid p) hv
      · cases hu1
        exact k
    obtain ⟨u2, hu2, h⟩ := Rust.bind_eq_ok h
    have ku2 : UK σ q st u2.2 := by
      rcases ite_ok hu2 with ⟨_, hu2⟩ | ⟨_, hu2⟩
      · obtain ⟨v, hv, hu2⟩ := Rust.bind_eq_ok hu2
        have kv := uk_kOnly (f := Process_sid p) ku1 (hProcess_sid p) hv
        obtain ⟨w, hw, hu2⟩ := Rust.bind_eq_ok hu2
        have kw := ukd2 kv hw hgroup_in_session
        cases hu2
        exact kw
      · cases hu2
        exact ku1
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨u3, hu3, h⟩ := Rust.bind_eq_ok h
      have ku3 := ukd ku2 hu3 hdrop_FdTable
      cases h
      exact Or.inl ku3
    · exact spawn_tail E ku2 hdrop_FdTable huser_frames_available hProcess_pid h
  · exact spawn_tail E k hdrop_FdTable huser_frames_available hProcess_pid h

/-- `sys_spawn` from `p.files.lock().clone()` on (`syscall.rs:345-387`). -/
def spawnAttr (c : Mm.Ctx) (clone_FdTable : Mm.FdTable → Mm.St → Rust.Out (Mm.FdTable × Mm.St))
    (drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)) (FdTable_new : Mm.St → Rust.Out (Mm.FdTable × Mm.St))
    (FdTable_get : Mm.FdTable → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St))
    (FdTable_set : Mm.FdTable → UInt64 → UInt64 → Mm.St →
      Rust.Out (Rust.Result (Option UInt64) Mm.Errno × Mm.FdTable × Mm.St))
    (drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St))
    (Process_pgid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St))
    (group_in_session : UInt32 → UInt32 → Mm.St → Rust.Out (Bool × Mm.St))
    (Process_sid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St))
    (user_frames_available : UInt64 → Mm.St → Rust.Out (Bool × Mm.St))
    (Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St))
    (spawn : Mm.Image → List Rust.Slice → Mm.SpawnOptions → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St))
    (p : UInt64) (path_1 : List UInt8) (args : List (List UInt8)) (attr : UInt64) (cur : Mm.St) :
    Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St) :=
    Rust.bind (clone_FdTable (cur.Process_files p) cur) (fun t_67 =>
    let st_87 := t_67.2
    let files_5 := t_67.1
    let pgid_3 := Option.none
    (if (decide (attr ≠ (0 : UInt64))) = true then
      Rust.bind (Rust.stackBuf st_87.mem st_87.stack (80 : UInt64)) (fun t_68 =>
      let st_88 := { st_87 with mem := t_68.2.1, stack := t_68.2.2 }
      let a_1 := t_68.1
      Rust.bind (Mm.copy_in c p attr a_1 st_88) (fun t_69 =>
      let st_89 := t_69.2
      (match t_69.1 with
      | .ok x_25 =>
        let word_1 := (fun i_2 st_90 =>
          Rust.bind (Rust.mul c.ov (4 : UInt64) i_2) (fun t_70 =>
          Rust.bind (Rust.mul c.ov (4 : UInt64) i_2) (fun t_71 =>
          Rust.bind (Rust.add c.ov t_71 (4 : UInt64)) (fun t_72 =>
          Rust.bind (Rust.subslice a_1 t_70 t_72) (fun t_73 =>
          Rust.bind (Rust.readLe32 st_90.mem t_73) (fun t_74 =>
          .ok (t_74, st_90)))))))
        Rust.bind (word_1 (0 : UInt64) st_89) (fun t_75 =>
        let st_91 := t_75.2
        Rust.bind (word_1 (1 : UInt64) st_91) (fun t_76 =>
        let st_92 := t_76.2
        Rust.bind (word_1 (2 : UInt64) st_92) (fun t_77 =>
        let st_93 := t_77.2
        let t_78 := (t_75.1, t_76.1, UInt32.toUInt64 t_77.1)
        let flags_1 := t_78.1
        let group_1 := t_78.2.1
        let nfds_1 := t_78.2.2
        (if (decide ((flags_1 &&& (1 : UInt32)) ≠ (0 : UInt32))) = true then
          (if (decide ((8 : UInt64) < nfds_1)) = true then
            Rust.bind (drop_FdTable files_5 st_93) (fun r_25 =>
            let st_94 := r_25.2
            .ok (Rust.Result.err (Mm.Errno.EINVAL c), st_94))
          else
            let parent_1 := files_5
            Rust.bind (FdTable_new st_93) (fun t_79 =>
            let st_95 := t_79.2
            let files_6 := t_79.1
            Rust.bind (@Rust.forRange (Mm.FdTable × Mm.St) ((Rust.Result UInt64 Mm.Errno) × Mm.St) (0 : UInt64) nfds_1 (files_6, st_95) (fun i_3 s_4 =>
            let files_7 := s_4.1
            let st_96 := s_4.2
            Rust.bind (Rust.mul c.ov (2 : UInt64) i_3) (fun t_80 =>
            Rust.bind (Rust.add c.ov (4 : UInt64) t_80) (fun t_81 =>
            Rust.bind (word_1 t_81 st_96) (fun t_82 =>
            let st_97 := t_82.2
            Rust.bind (Rust.mul c.ov (2 : UInt64) i_3) (fun t_83 =>
            Rust.bind (Rust.add c.ov (5 : UInt64) t_83) (fun t_84 =>
            Rust.bind (word_1 t_84 st_97) (fun t_85 =>
            let st_98 := t_85.2
            let t_86 := (t_82.1, t_85.1)
            let child_fd_1 := t_86.1
            let parent_fd_1 := t_86.2
            Rust.bind (Mm.fd_arg c (Rust.sext32 parent_fd_1)) (fun t_87 =>
            (match t_87 with
            | .ok x_26 =>
              Rust.bind (FdTable_get parent_1 x_26 st_98) (fun t_88 =>
              let st_99 := t_88.2
              (match t_88.1 with
              | .ok x_27 =>
                let f_1 := x_27
                Rust.bind (Mm.fd_arg c (Rust.sext32 child_fd_1)) (fun t_89 =>
                (match t_89 with
                | .ok x_28 =>
                  Rust.bind (FdTable_set files_7 x_28 f_1 st_99) (fun t_90 =>
                  let st_100 := t_90.2.2
                  let files_8 := t_90.2.1
                  (match t_90.1 with
                  | .ok x_29 =>
                    Rust.bind (Rust.dropOptM drop_File x_29 st_100) (fun r_26 =>
                    let st_101 := r_26.2
                    .ok (Rust.Ctl.next (files_8, st_101)))
                  | .err e_13 =>
                    Rust.bind (drop_FdTable parent_1 st_100) (fun r_27 =>
                    let st_102 := r_27.2
                    Rust.bind (drop_FdTable files_8 st_102) (fun r_28 =>
                    let st_103 := r_28.2
                    .ok (Rust.Ctl.ret (Rust.Result.err e_13, st_103))))))
                | .err e_14 =>
                  Rust.bind (drop_File f_1 st_99) (fun r_29 =>
                  let st_104 := r_29.2
                  Rust.bind (drop_FdTable parent_1 st_104) (fun r_30 =>
                  let st_105 := r_30.2
                  Rust.bind (drop_FdTable files_7 st_105) (fun r_31 =>
                  let st_106 := r_31.2
                  .ok (Rust.Ctl.ret (Rust.Result.err e_14, st_106)))))))
              | .err e_15 =>
                Rust.bind (drop_FdTable parent_1 st_99) (fun r_32 =>
                let st_107 := r_32.2
                Rust.bind (drop_FdTable files_7 st_107) (fun r_33 =>
                let st_108 := r_33.2
                .ok (Rust.Ctl.ret (Rust.Result.err e_15, st_108))))))
            | .err e_16 =>
              Rust.bind (drop_FdTable parent_1 st_98) (fun r_34 =>
              let st_109 := r_34.2
              Rust.bind (drop_FdTable files_7 st_109) (fun r_35 =>
              let st_110 := r_35.2
              .ok (Rust.Ctl.ret (Rust.Result.err e_16, st_110)))))))))))))) (fun t_106 =>
            Rust.loopThen t_106 (fun s_5 =>
            let files_9 := s_5.1
            let st_111 := s_5.2
            Rust.bind (drop_FdTable parent_1 st_111) (fun r_36 =>
            let st_112 := r_36.2
            spawnPg c drop_FdTable Process_pgid group_in_session Process_sid user_frames_available Process_pid spawn p path_1 args files_9 pgid_3 flags_1 group_1 st_112)) (fun r => .ok r))))
        else
          spawnPg c drop_FdTable Process_pgid group_in_session Process_sid user_frames_available Process_pid spawn p path_1 args files_5 pgid_3 flags_1 group_1 st_93))))
      | .err e_21 =>
        Rust.bind (drop_FdTable files_5 st_89) (fun r_47 =>
        let st_157 := r_47.2
        .ok (Rust.Result.err e_21, st_157)))))
    else
      spawnTail c drop_FdTable user_frames_available Process_pid spawn p path_1 args files_5 pgid_3 st_87))

theorem spawn_attr {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St}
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
    {spawn : Mm.Image → List Rust.Slice → Mm.SpawnOptions → Mm.St → Rust.Out (Rust.Result UInt32 Mm.Errno × Mm.St)}
    (E : Pre c σ s q p st) (k : UK σ q st cur) (hclone_FdTable : ∀ a, KOnly σ (clone_FdTable a))
    (hdrop_FdTable : ∀ a, KOnly σ (drop_FdTable a)) (hFdTable_new : KOnly σ FdTable_new)
    (hFdTable_get : ∀ a b, KOnly σ (FdTable_get a b)) (hFdTable_set : ∀ a b d, KOnlyM σ (FdTable_set a b d))
    (hdrop_File : ∀ a, KOnly σ (drop_File a)) (hProcess_pgid : ∀ a, KOnly σ (Process_pgid a))
    (hgroup_in_session : ∀ a b, KOnly σ (group_in_session a b)) (hProcess_sid : ∀ a, KOnly σ (Process_sid a))
    (huser_frames_available : ∀ a, KOnly σ (user_frames_available a)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {path_1 : List UInt8} {args : List (List UInt8)} {attr : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : spawnAttr c clone_FdTable drop_FdTable FdTable_new FdTable_get FdTable_set drop_File Process_pgid
      group_in_session Process_sid user_frames_available Process_pid spawn p path_1 args attr cur = .ok r) :
    SpawnRes σ q st spawn r.2 := by
  unfold spawnAttr at h
  obtain ⟨t0, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := ukd k h0 hclone_FdTable
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
    obtain ⟨k1, kb1, hw1⟩ := uk_stackBuf E k0 (by decide) h1
    obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
    have k2 := copy_in_uk E k1 kb1 h2
    refine res_cases h (fun e h => ?_) (fun x h => ?_)
    · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
      have k3 := ukd k2 h3 hdrop_FdTable
      cases h
      exact Or.inl k3
    · obtain ⟨w0, hw0, h⟩ := Rust.bind_eq_ok h
      have kw0 : UK σ q st w0.2 := by
        rw [word_state hw0]
        exact k2
      obtain ⟨w1, hw1, h⟩ := Rust.bind_eq_ok h
      have kw1 : UK σ q st w1.2 := by
        rw [word_state hw1]
        exact kw0
      obtain ⟨w2, hw2, h⟩ := Rust.bind_eq_ok h
      have kw2 : UK σ q st w2.2 := by
        rw [word_state hw2]
        exact kw1
      rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
          have k3 := ukd kw2 h3 hdrop_FdTable
          cases h
          exact Or.inl k3
        · obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
          have k4 := uk_kOnly kw2 hFdTable_new h4
          obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
          have c5 := forRange_inv (I := fun (s0 : Mm.FdTable × Mm.St) => UK σ q st s0.2)
            (J := fun (r0 : Rust.Result UInt64 Mm.Errno × Mm.St) => UK σ q st r0.2)
            (fun i s0 r0 hs hb => by
              obtain ⟨b1, _, hb⟩ := Rust.bind_eq_ok hb
              obtain ⟨b2, _, hb⟩ := Rust.bind_eq_ok hb
              obtain ⟨b3, hb3, hb⟩ := Rust.bind_eq_ok hb
              have kb3 : UK σ q st b3.2 := by
                rw [word_state hb3]
                exact hs
              obtain ⟨b4, _, hb⟩ := Rust.bind_eq_ok hb
              obtain ⟨b5, _, hb⟩ := Rust.bind_eq_ok hb
              obtain ⟨b6, hb6, hb⟩ := Rust.bind_eq_ok hb
              have kb6 : UK σ q st b6.2 := by
                rw [word_state hb6]
                exact kb3
              obtain ⟨b7, _, hb⟩ := Rust.bind_eq_ok hb
              refine res_cases hb (fun e hb => ?_) (fun x6 hb => ?_)
              · obtain ⟨d1, hd1, hb⟩ := Rust.bind_eq_ok hb
                have kd1 := ukd kb6 hd1 hdrop_FdTable
                obtain ⟨d2, hd2, hb⟩ := Rust.bind_eq_ok hb
                have kd2 := ukd kd1 hd2 hdrop_FdTable
                cases hb
                exact kd2
              · obtain ⟨b8, hb8, hb⟩ := Rust.bind_eq_ok hb
                have kb8 := ukd2 kb6 hb8 hFdTable_get
                refine res_cases hb (fun e hb => ?_) (fun f hb => ?_)
                · obtain ⟨d1, hd1, hb⟩ := Rust.bind_eq_ok hb
                  have kd1 := ukd kb8 hd1 hdrop_FdTable
                  obtain ⟨d2, hd2, hb⟩ := Rust.bind_eq_ok hb
                  have kd2 := ukd kd1 hd2 hdrop_FdTable
                  cases hb
                  exact kd2
                · obtain ⟨b9, _, hb⟩ := Rust.bind_eq_ok hb
                  refine res_cases hb (fun e hb => ?_) (fun x8 hb => ?_)
                  · obtain ⟨d0, hd0, hb⟩ := Rust.bind_eq_ok hb
                    have kd0 := ukd kb8 hd0 hdrop_File
                    obtain ⟨d1, hd1, hb⟩ := Rust.bind_eq_ok hb
                    have kd1 := ukd kd0 hd1 hdrop_FdTable
                    obtain ⟨d2, hd2, hb⟩ := Rust.bind_eq_ok hb
                    have kd2 := ukd kd1 hd2 hdrop_FdTable
                    cases hb
                    exact kd2
                  · obtain ⟨b10, hb10, hb⟩ := Rust.bind_eq_ok hb
                    have kb10 := uk_kOnlyM kb8 (hFdTable_set _ _ _) hb10
                    refine res_cases hb (fun e hb => ?_) (fun x9 hb => ?_)
                    · obtain ⟨d1, hd1, hb⟩ := Rust.bind_eq_ok hb
                      have kd1 := ukd kb10 hd1 hdrop_FdTable
                      obtain ⟨d2, hd2, hb⟩ := Rust.bind_eq_ok hb
                      have kd2 := ukd kd1 hd2 hdrop_FdTable
                      cases hb
                      exact kd2
                    · obtain ⟨d1, hd1, hb⟩ := Rust.bind_eq_ok hb
                      have kd1 := dropOptM_inv (P := UK σ q st) (fun a => kOnly_uk (q := q) (st := st) (hdrop_File a)) kb10 hd1
                      cases hb
                      exact kd1) k4 h5
          refine loopThen_ok (P := fun (r0 : Rust.Result UInt64 Mm.Errno × Mm.St) => SpawnRes σ q st spawn r0.2) h c5 (fun s0 r0 hs h => ?_) (fun x r0 hx h => ?_)
          · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
            have k6 := ukd hs h6 hdrop_FdTable
            exact spawn_pg E k6 hdrop_FdTable hProcess_pgid hgroup_in_session hProcess_sid huser_frames_available
              hProcess_pid h
          · cases h
            exact Or.inl hx
      · exact spawn_pg E kw2 hdrop_FdTable hProcess_pgid hgroup_in_session hProcess_sid huser_frames_available
          hProcess_pid h
  · exact spawn_tail E k0 hdrop_FdTable huser_frames_available hProcess_pid h

/-- **`sys_spawn`** (`syscall.rs:331-388`): a run that returns either
returns before `process::spawn` keeping `UK`, or is a `UK` run to `cur`, then
one call of the opaque `spawn` from `cur` whose argument slices are kernel
buffers, ending in the final state. -/
theorem sys_spawn_split {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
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
    (E : Pre c σ s q p st) (hclone_FdTable : ∀ a, KOnly σ (clone_FdTable a))
    (hdrop_FdTable : ∀ a, KOnly σ (drop_FdTable a)) (hFdTable_new : KOnly σ FdTable_new)
    (hFdTable_get : ∀ a b, KOnly σ (FdTable_get a b)) (hFdTable_set : ∀ a b d, KOnlyM σ (FdTable_set a b d))
    (hdrop_File : ∀ a, KOnly σ (drop_File a)) (hProcess_pgid : ∀ a, KOnly σ (Process_pgid a))
    (hgroup_in_session : ∀ a b, KOnly σ (group_in_session a b)) (hProcess_sid : ∀ a, KOnly σ (Process_sid a))
    (huser_frames_available : ∀ a, KOnly σ (user_frames_available a)) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {path argv attr : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_spawn c clone_FdTable drop_FdTable FdTable_new FdTable_get FdTable_set drop_File Process_pgid
      group_in_session Process_sid user_frames_available Process_pid drop_SpawnOptions Process_parent alloc_pid
      Process_killed Process_status FdTable_clear builder_stack_size builder_name builder_new builder_cpu
      Builder_spawn_process_main join_handle_thread set_session Output_file File_console resolve_program Inode_with_data
      drop_Inode u16_at u64_at u32_at p path argv attr st = .ok r) :
    UK σ q st r.2 ∨ ∃ (cur : Mm.St) (img : Mm.Image) (args : List Rust.Slice) (opts : Mm.SpawnOptions)
      (t : Rust.Result UInt32 Mm.Errno × Mm.St), UK σ q st cur ∧ AllKB σ args ∧
        Mm.spawn c drop_SpawnOptions clone_FdTable drop_FdTable Process_parent alloc_pid Process_killed Process_pgid
      Process_status FdTable_clear drop_File builder_stack_size builder_name builder_new builder_cpu Builder_spawn_process_main
      join_handle_thread set_session FdTable_new Output_file FdTable_set File_console resolve_program Inode_with_data
      drop_Inode u16_at u64_at u32_at img args opts cur = .ok t ∧
        r.2 = t.2 := by
  show SpawnRes σ q st (Mm.spawn c drop_SpawnOptions clone_FdTable drop_FdTable Process_parent alloc_pid Process_killed Process_pgid
      Process_status FdTable_clear drop_File builder_stack_size builder_name builder_new builder_cpu Builder_spawn_process_main
      join_handle_thread set_session FdTable_new Output_file FdTable_set File_console resolve_program Inode_with_data
      drop_Inode u16_at u64_at u32_at) r.2
  unfold Mm.sys_spawn at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  have k1 := read_cstr_uk E (uk_refl σ q st) ht
  refine res_cases h (fun e h => ?_) (fun path_1 h => ?_)
  · cases h
    exact Or.inl k1
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
    have c2 := forRangeIncl_inv (I := fun (s0 : List (List UInt8) × Mm.St) => UK σ q st s0.2)
      (J := fun (r0 : Rust.Result UInt64 Mm.Errno × Mm.St) => UK σ q st r0.2)
      (fun i s0 r0 hs hb => by
        obtain ⟨b1, hb1, hb⟩ := Rust.bind_eq_ok hb
        obtain ⟨kb, kbuf, _⟩ := uk_stackBuf E hs (by decide) hb1
        obtain ⟨b2, _, hb⟩ := Rust.bind_eq_ok hb
        refine res_cases hb (fun e hb => ?_) (fun x2 hb => ?_)
        · cases hb
          exact kb
        · obtain ⟨b3, hb3, hb⟩ := Rust.bind_eq_ok hb
          have k3 := copy_in_uk E kb kbuf hb3
          refine res_cases hb (fun e hb => ?_) (fun x3 hb => ?_)
          · cases hb
            exact k3
          · obtain ⟨b4, _, hb⟩ := Rust.bind_eq_ok hb
            rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
            · cases hb
              exact k3
            · rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
              · cases hb
                exact k3
              · obtain ⟨b5, hb5, hb⟩ := Rust.bind_eq_ok hb
                have k5 := read_cstr_uk E k3 hb5
                refine res_cases hb (fun e hb => ?_) (fun x4 hb => ?_)
                · cases hb
                  exact k5
                · obtain ⟨g, _, hb⟩ := Rust.bind_eq_ok hb
                  cases hb
                  exact uk_same k5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) k1 h2
    refine loopThen_ok (P := fun (r0 : Rust.Result UInt64 Mm.Errno × Mm.St) => SpawnRes σ q st (Mm.spawn c drop_SpawnOptions clone_FdTable drop_FdTable Process_parent alloc_pid Process_killed Process_pgid
      Process_status FdTable_clear drop_File builder_stack_size builder_name builder_new builder_cpu Builder_spawn_process_main
      join_handle_thread set_session FdTable_new Output_file FdTable_set File_console resolve_program Inode_with_data
      drop_Inode u16_at u64_at u32_at) r0.2) h c2
      (fun s0 r0 hs h => ?_) (fun x r0 hx h => ?_)
    · exact spawn_attr E hs hclone_FdTable hdrop_FdTable hFdTable_new hFdTable_get hFdTable_set hdrop_File
        hProcess_pgid hgroup_in_session hProcess_sid huser_frames_available hProcess_pid h
    · cases h
      exact Or.inl hx
  · exact spawn_attr E k1 hclone_FdTable hdrop_FdTable hFdTable_new hFdTable_get hFdTable_set hdrop_File
      hProcess_pgid hgroup_in_session hProcess_sid huser_frames_available hProcess_pid h


/-- **`sys_spawn` is accepted** (`syscall.rs:331-388`): every run of
`sys_spawn` that returns, from `Pre`, is a run of accepted `Steps` keeping
`Mmu.Rel` (the new process's id is one not in use, `free_pn`). The
functions `sys_spawn` calls before `process::spawn` are `KOnly σ` (`KOnlyM σ`); those of
`process::spawn` are `KOnlyR` (`KOnlyRM`), relative to the system the state
is related to, since `spawn` makes an address space; the six called by both
have both contracts (the second named `h<Param>R`). -/
theorem sys_spawn_done {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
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
    (E : Pre c σ s q p st) (hclone_FdTable : ∀ a, KOnly σ (clone_FdTable a))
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
    Done c σ s r.2 := by
  rcases sys_spawn_split E hclone_FdTable hdrop_FdTable hFdTable_new hFdTable_get hFdTable_set hdrop_File hProcess_pgid
      hgroup_in_session hProcess_sid huser_frames_available hProcess_pid h with k | ⟨cur, img, args, opts, t, k, _, hs, e⟩
  · obtain ⟨hs, hr⟩ := uk_steps E.rel k.w
    exact ⟨_, _, hs, hr⟩
  · obtain ⟨hs1, hr1⟩ := uk_steps E.rel k.w
    obtain ⟨pn, hfresh⟩ := free_pn E.rel.good.inv
    obtain ⟨σ', s', hs2, hr2⟩ := spawn_done hc hdrop_SpawnOptions hclone_FdTableR hdrop_FdTableR
      hProcess_parent halloc_pid hProcess_killed hProcess_pgidR hProcess_status hFdTable_clear hdrop_FileR hbuilder_stack_size
      hbuilder_name hbuilder_new hbuilder_cpu hBuilder_spawn_process_main hjoin_handle_thread hset_session hFdTable_newR
      hOutput_file hFdTable_setR hFile_console hresolve_program hInode_with_data hdrop_Inode hu16_at hu64_at hu32_at hr1
      hfresh (pre_uk E k.w).bufs hs
    rw [e]
    exact ⟨σ', s', Mmu.steps_trans hs1 hs2, hr2⟩

end PtOs.MmRust

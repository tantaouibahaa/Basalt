/-!
# The system call layer, translated from Rust: `wait_child` and `sys_wait`

`process::wait_child` (`os/src/process.rs:508-544`) is translated (unit
`ptos-mm`): its closure `check` runs on the exit wait queue `EXITED`
(`Rust.waitUntil`, `Rust.waitUntilI`), looks through the process table for
an exited child and reaps it, `drop(reaped)` dropping the `Arc<Process>`.

* `dropArc_none_uk`: dropping a reference to a process object whose memory
  map is gone (`None`) keeps `UK`: at the last reference its glue drops only
  the fd table (`KOnly`), no address space.
* **`wait_child_uk`**: every run of `wait_child` that returns keeps `UK`,
  given that a process with an exit status has no memory map (`StatusOk`:
  `exit_process` takes it before it sets the status) and that the table's
  keys are distinct (`KeysNodup`, as a `BTreeMap`'s are). The object reaped
  is the table's entry at the pid of an entry whose status was seen, which
  with distinct keys is that entry: its memory map is gone, so its drop
  (even the last) destroys no address space.
* **`sys_wait_uk`**: `sys_wait` (`syscall.rs:390-408`) keeps `UK`.
-/

import PtOs.SyscallInfo
import PtOs.ProcDrop

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-! ## The process table's keys -/

/-- The keys of a map (a list of pairs) are distinct. -/
def KeysNodup : List (UInt32 × UInt64) → Prop
  | [] => True
  | e :: l => Rust.mapGet e.1 l = .none ∧ KeysNodup l

/-- Every element of a list satisfies `Q`. -/
def AllL {β : Type} (Q : β → Prop) : List β → Prop
  | [] => True
  | x :: l => Q x ∧ AllL Q l

theorem mapRemove_fst_w (k : UInt32) : ∀ (l : List (UInt32 × UInt64)), (Rust.mapRemove k l).1 = Rust.mapGet k l
  | [] => rfl
  | ⟨k', v⟩ :: l => by
    by_cases h : decide (k' = k) = true
    · have e1 : Rust.mapRemove k ((k', v) :: l) = (Option.some v, l) := if_pos h
      have e2 : Rust.mapGet k ((k', v) :: l) = Option.some v := if_pos h
      rw [e1, e2]
    · have e1 : Rust.mapRemove k ((k', v) :: l) = ((Rust.mapRemove k l).1, (k', v) :: (Rust.mapRemove k l).2) := if_neg h
      have e2 : Rust.mapGet k ((k', v) :: l) = Rust.mapGet k l := if_neg h
      rw [e1, e2]
      exact mapRemove_fst_w k l

theorem mapGet_remove_none (j k : UInt32) : ∀ (l : List (UInt32 × UInt64)), Rust.mapGet j l = .none →
    Rust.mapGet j (Rust.mapRemove k l).2 = .none
  | [], _ => rfl
  | ⟨k', v⟩ :: l, h => by
    by_cases hj : decide (k' = j) = true
    · have e : Rust.mapGet j ((k', v) :: l) = Option.some v := if_pos hj
      rw [e] at h
      cases h
    have ej : Rust.mapGet j ((k', v) :: l) = Rust.mapGet j l := if_neg hj
    rw [ej] at h
    by_cases hk : decide (k' = k) = true
    · have e1 : Rust.mapRemove k ((k', v) :: l) = (Option.some v, l) := if_pos hk
      rw [e1]
      exact h
    · have e1 : Rust.mapRemove k ((k', v) :: l) = ((Rust.mapRemove k l).1, (k', v) :: (Rust.mapRemove k l).2) := if_neg hk
      rw [e1]
      have e2 : Rust.mapGet j ((k', v) :: (Rust.mapRemove k l).2) = Rust.mapGet j (Rust.mapRemove k l).2 := if_neg hj
      rw [e2]
      exact mapGet_remove_none j k l h

theorem keysNodup_remove (k : UInt32) : ∀ (l : List (UInt32 × UInt64)), KeysNodup l → KeysNodup (Rust.mapRemove k l).2
  | [], _ => True.intro
  | ⟨k', v⟩ :: l, hl => by
    obtain ⟨h1, h2⟩ := hl
    by_cases hk : decide (k' = k) = true
    · have e1 : Rust.mapRemove k ((k', v) :: l) = (Option.some v, l) := if_pos hk
      rw [e1]
      exact h2
    · have e1 : Rust.mapRemove k ((k', v) :: l) = ((Rust.mapRemove k l).1, (k', v) :: (Rust.mapRemove k l).2) := if_neg hk
      rw [e1]
      exact ⟨mapGet_remove_none k' k l h1, keysNodup_remove k l h2⟩

/-- Each entry of `l'` is the entry at its key in `l`; still so in `e :: l`
if `e`'s key is not in `l`. -/
theorem allGet_cons {e : UInt32 × UInt64} {l : List (UInt32 × UInt64)} (he : Rust.mapGet e.1 l = .none) :
    ∀ (l' : List (UInt32 × UInt64)), AllL (fun (x : UInt32 × UInt64) => Rust.mapGet x.1 l = .some x.2) l' →
      AllL (fun (x : UInt32 × UInt64) => Rust.mapGet x.1 (e :: l) = .some x.2) l'
  | [], _ => True.intro
  | x :: l', hl => by
    obtain ⟨h1, h2⟩ := hl
    refine ⟨?_, allGet_cons he l' h2⟩
    show Rust.mapGet x.1 (e :: l) = .some x.2
    by_cases h : decide (e.1 = x.1) = true
    · have e1 : e.1 = x.1 := of_decide_eq_true h
      have h1' : Rust.mapGet x.1 l = .some x.2 := h1
      rw [← e1] at h1'
      rw [h1'] at he
      cases he
    · have e2 : Rust.mapGet x.1 (e :: l) = Rust.mapGet x.1 l := if_neg h
      rw [e2]
      exact h1

/-- With distinct keys, every entry is the entry at its key. -/
theorem allGet_self : ∀ (l : List (UInt32 × UInt64)), KeysNodup l → AllL (fun (x : UInt32 × UInt64) => Rust.mapGet x.1 l = .some x.2) l
  | [], _ => True.intro
  | e :: l, hl => by
    obtain ⟨h1, h2⟩ := hl
    refine ⟨?_, allGet_cons h1 l (allGet_self l h2)⟩
    show Rust.mapGet e.1 (e :: l) = .some e.2
    exact if_pos (decide_eq_true rfl)

/-! ## Loops and waits -/

/-- A `for` loop over a list whose elements satisfy `Q`. -/
theorem forList_inv2 {α ρ β : Type} {I : α → Prop} {J : ρ → Prop} {Q : β → Prop} {body : β → α → Rust.Out (Rust.Ctl α ρ)}
    (hb : ∀ a s r, Q a → I s → body a s = .ok r → CtlOk I J r) (l : List β) (hl : AllL Q l) :
    ∀ (s : α) (r : Rust.Ctl α ρ), I s → Rust.forList l s body = .ok r → CtlOk I J r := by
  induction l with
  | nil =>
    intro s r hs h
    cases h
    exact hs
  | cons a l ih =>
    intro s r hs h
    obtain ⟨ha, hl'⟩ := hl
    obtain ⟨c1, h1, h2⟩ := Rust.bind_eq_ok h
    have hc := hb a s c1 ha hs h1
    cases c1 with
    | next s' => exact ih hl' s' r hc h2
    | brk s' =>
      cases h2
      exact hc
    | ret x =>
      cases h2
      exact hc

/-- `Rust.waitUntil` keeps an invariant the closure and the blocking keep. -/
theorem waitUntil_inv {S σ' : Type} {I : S → σ' → Prop} {block : σ' → Rust.Out (Unit × σ')}
    {f : S → σ' → Rust.Out (Bool × S × σ')} (hb : ∀ x s r, I x s → block s = .ok r → I x r.2)
    (hf : ∀ x s r, I x s → f x s = .ok r → I r.2.1 r.2.2) (n : Nat) :
    ∀ (x : S) (s : σ') (r : S × σ'), I x s → Rust.waitUntil block f n x s = .ok r → I r.1 r.2 := by
  induction n with
  | zero =>
    intro x s r hI h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    have hI' := hf x s t hI ht
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
      exact hI'
    · cases h
  | succ n ih =>
    intro x s r hI h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    have hI' := hf x s t hI ht
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
      exact hI'
    · obtain ⟨b, hbk, h⟩ := Rust.bind_eq_ok h
      exact ih t.2.1 b.2 r (hb t.2.1 t.2.2 b hI' hbk) h

/-- `Rust.waitUntilI` too, the interrupt check keeping it as well. -/
theorem waitUntilI_inv {S σ' : Type} {I : S → σ' → Prop} {intr : σ' → Rust.Out (Bool × σ')}
    {block : σ' → Rust.Out (Unit × σ')} {f : S → σ' → Rust.Out (Bool × S × σ')}
    (hi : ∀ x s r, I x s → intr s = .ok r → I x r.2) (hb : ∀ x s r, I x s → block s = .ok r → I x r.2)
    (hf : ∀ x s r, I x s → f x s = .ok r → I r.2.1 r.2.2) (n : Nat) :
    ∀ (x : S) (s : σ') (r : (Rust.Result Unit Unit × S) × σ'), I x s →
      Rust.waitUntilI intr block f n x s = .ok r → I r.1.2 r.2 := by
  induction n with
  | zero =>
    intro x s r hI h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    have hI' := hf x s t hI ht
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
      exact hI'
    · obtain ⟨i, hik, h⟩ := Rust.bind_eq_ok h
      have hI2 := hi t.2.1 t.2.2 i hI' hik
      rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · cases h
        exact hI2
      · cases h
  | succ n ih =>
    intro x s r hI h
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    have hI' := hf x s t hI ht
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
      exact hI'
    · obtain ⟨i, hik, h⟩ := Rust.bind_eq_ok h
      have hI2 := hi t.2.1 t.2.2 i hI' hik
      rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · cases h
        exact hI2
      · obtain ⟨b, hbk, h⟩ := Rust.bind_eq_ok h
        exact ih t.2.1 b.2 r (hb t.2.1 i.2 b hI2 hbk) h

/-! ## Dropping a process whose memory map is gone -/

/-- **Dropping a reference to an object without a memory map** keeps `UK`
and the process table: at the last reference only its fd table is dropped. -/
theorem dropArc_none_uk {c : Mm.Ctx} {σ : Sys} {q : Nat} {st cur : Mm.St} {a : UInt64}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {r : Unit × Mm.St} (k : UKW σ q st cur)
    (hfd : ∀ x, KOnly σ (drop_FdTable x)) (hm : st.Process_mm a = .none)
    (h : Mm.Process.dropArc c drop_FdTable a cur = .ok r) : UKW σ q st r.2 ∧ r.2.TABLE = cur.TABLE := by
  have hm' : cur.Process_mm a = .none := by rw [k.mm]; exact hm
  unfold Mm.Process.dropArc at h
  by_cases h0 : cur.Process_strong a = 0
  · rw [if_pos h0] at h
    cases h
  rw [if_neg h0] at h
  by_cases h1 : cur.Process_strong a = 1
  · rw [if_pos h1] at h
    obtain ⟨r0, h0', h⟩ := Rust.bind_eq_ok h
    obtain ⟨r1, h1', h⟩ := Rust.bind_eq_ok h
    cases h
    rw [hm'] at h0'
    cases h0'
    have eq : { cur with Process_mm := Rust.Field.set cur.Process_mm a .none } = cur := by
      rw [← hm', field_set_self]
    rw [eq] at h1'
    have o := hfd (cur.Process_files a) cur r1 h1'
    exact ⟨ukw_step k o.asids o.pool o.asm o.stack o.bufs o.mm (fun x hx hne => absurd (o.mem x hx) hne), o.table⟩
  · rw [if_neg h1] at h
    cases h
    exact ⟨ukw_same k rfl rfl rfl rfl rfl rfl rfl, rfl⟩

/-- An `Option` of one. -/
theorem dropOptArc_none_uk {c : Mm.Ctx} {σ : Sys} {q : Nat} {st cur : Mm.St} {o : Option UInt64}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {r : Unit × Mm.St} (k : UKW σ q st cur)
    (hfd : ∀ x, KOnly σ (drop_FdTable x)) (hm : ∀ a, o = .some a → st.Process_mm a = .none)
    (h : Rust.dropOptM (Mm.Process.dropArc c drop_FdTable) o cur = .ok r) : UKW σ q st r.2 ∧ r.2.TABLE = cur.TABLE := by
  cases o with
  | none =>
    cases h
    exact ⟨k, rfl⟩
  | some a => exact dropArc_none_uk k hfd (hm a rfl) h

/-! ## `wait_child` -/

/-- What the wait keeps: `UK`, distinct keys in the table, and the reaped
process (if any) without a memory map. -/
def WaitInv (σ : Sys) (q : Nat) (st : Mm.St) (x : Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Option UInt64)
    (cur : Mm.St) : Prop :=
  UKW σ q st cur ∧ KeysNodup cur.TABLE ∧ ∀ a, x.2 = .some a → st.Process_mm a = .none

/-- `isNoneOrM` with a closure that keeps the state keeps it. -/
theorem isNoneOrM_st {α : Type} {g : α → Bool} {o : Option α} {cur : Mm.St} {r : Bool × Mm.St}
    (h : Rust.isNoneOrM (fun x st => .ok (g x, st)) o cur = .ok r) : r.2 = cur := by
  cases o with
  | none =>
    cases h
    rfl
  | some a =>
    cases h
    rfl

/-- The loop of `wait_child`'s closure: `UK`, the table unchanged, and any
child found has the entry at its pid without a memory map. -/
def LoopInv (σ : Sys) (q : Nat) (st : Mm.St) (T : List (UInt32 × UInt64)) (x : Bool × Option (UInt32 × UInt32) × Mm.St) :
    Prop :=
  UKW σ q st x.2.2 ∧ x.2.2.TABLE = T ∧ ∀ (kv : UInt32 × UInt32), x.2.1 = .some kv → ∀ a, Rust.mapGet kv.1 T = .some a →
    st.Process_mm a = .none

/-- **`wait_child`'s closure `check`** (`process.rs:511-536`) keeps `WaitInv`:
an entry whose status is seen has no memory map (`StatusOk`), with distinct
keys it is the entry `t.remove(&pid)` takes, and the old `reaped` it drops
has none either. -/
theorem wait_closure_inv {c : Mm.Ctx} {σ : Sys} {q : Nat} {st : Mm.St}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {parent : UInt32} {target : Option UInt32}
    {nohang : Bool} (hProcess_parent : ∀ a, KOnly σ (Process_parent a)) (hProcess_status : StatusOk σ Process_status)
    (hdrop_FdTable : ∀ x, KOnly σ (drop_FdTable x)) :
    ∀ x s0 r0, WaitInv σ q st x s0 →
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
              .ok (!any_3, (s.1, s.2), st_8)))) (fun r => .ok r))) x s0 = .ok r0 → WaitInv σ q st r0.2.1 r0.2.2 := by
  intro x s0 r0 hI hf
  obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok hf
  have hc : CtlOk (LoopInv σ q st s0.TABLE) (fun _ => False) t4 := by
    refine forList_inv2 (Q := fun (e : UInt32 × UInt64) => Rust.mapGet e.1 s0.TABLE = .some e.2)
      (fun a s1 r1 ha hL hb => ?_) s0.TABLE (allGet_self _ hI.2.1) _ _ ⟨hI.1, rfl, fun kv hkv => by cases hkv⟩ h4
    obtain ⟨t, ht, hb⟩ := Rust.bind_eq_ok hb
    have o1 := hProcess_parent _ _ _ ht
    have k1 := ukw_kOnly hL.1 (hProcess_parent _) ht
    obtain ⟨t2, ht2, hb⟩ := Rust.bind_eq_ok hb
    have e2 : t2.2 = t.2 := by
      rcases ite_ok ht2 with ⟨_, h2⟩ | ⟨_, h2⟩
      · obtain ⟨t1, h1, h2⟩ := Rust.bind_eq_ok h2
        cases h2
        exact isNoneOrM_st h1
      · cases h2
        rfl
    have k2 : UKW σ q st t2.2 := by rw [e2]; exact k1
    have tb2 : t2.2.TABLE = s0.TABLE := by rw [e2, o1.table]; exact hL.2.1
    rcases ite_ok hb with ⟨_, hb⟩ | ⟨_, hb⟩
    · obtain ⟨t3, ht3, hb⟩ := Rust.bind_eq_ok hb
      obtain ⟨o3, hst⟩ := hProcess_status _ _ _ ht3
      have k3 := ukw_step k2 o3.asids o3.pool o3.asm o3.stack o3.bufs o3.mm (fun y hy hne => absurd (o3.mem y hy) hne)
      have tb3 : t3.2.TABLE = s0.TABLE := by rw [o3.table]; exact tb2
      cases hs : t3.1 with
      | some v =>
        rw [hs] at hb
        cases hb
        refine ⟨k3, tb3, fun kv hkv b hb => ?_⟩
        cases hkv
        have hm : t2.2.Process_mm a.2 = .none := hst (by rw [hs]; rfl)
        rw [k2.mm] at hm
        have e : Rust.mapGet a.1 s0.TABLE = .some a.2 := ha
        rw [e] at hb
        cases hb
        exact hm
      | none =>
        rw [hs] at hb
        cases hb
        exact ⟨k3, tb3, hL.2.2⟩
    · cases hb
      exact ⟨k2, tb2, hL.2.2⟩
  refine loopThen_ok (P := fun (r : Bool × (Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Option UInt64) × Mm.St) =>
    WaitInv σ q st r.2.1 r.2.2) h hc (fun s3 r hL hk => ?_) (fun _ _ hj _ => absurd hj id)
  cases hf3 : s3.2.1 with
  | some kv =>
    obtain ⟨pid, s4⟩ := kv
    rw [hf3] at hk
    obtain ⟨rd, hd, hk⟩ := Rust.bind_eq_ok hk
    cases hk
    have k9 : UKW σ q st { s3.2.2 with TABLE := (Rust.mapRemove pid s3.2.2.TABLE).2 } :=
      ukw_same hL.1 rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨kd, td⟩ := dropOptArc_none_uk k9 hdrop_FdTable hI.2.2 hd
    refine ⟨kd, ?_, fun b hb => ?_⟩
    · rw [td]
      show KeysNodup (Rust.mapRemove pid s3.2.2.TABLE).2
      rw [hL.2.1]
      exact keysNodup_remove pid _ hI.2.1
    · have hb' : (Rust.mapRemove pid s3.2.2.TABLE).1 = .some b := hb
      rw [mapRemove_fst_w, hL.2.1] at hb'
      exact hL.2.2 (pid, s4) hf3 b hb'
  | none =>
    rw [hf3] at hk
    rcases ite_ok hk with ⟨_, hk⟩ | ⟨_, hk⟩
    · cases hk
      exact ⟨hL.1, by rw [hL.2.1]; exact hI.2.1, hI.2.2⟩
    · cases hk
      exact ⟨hL.1, by rw [hL.2.1]; exact hI.2.1, hI.2.2⟩

/-- **`wait_child`** (`process.rs:508-544`): every run that returns keeps
`UK`, the processes' memory maps among it: the reaped child's `Arc<Process>`
(and an earlier one, if any) is dropped only after its memory map is gone. -/
theorem wait_child_uk {c : Mm.Ctx} {σ : Sys} {q : Nat} {st cur : Mm.St}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {EXITED_block : Mm.St → Rust.Out (Unit × Mm.St)}
    {EXITED_interrupted : Mm.St → Rust.Out (Bool × Mm.St)} (k : UKW σ q st cur) (hkeys : KeysNodup cur.TABLE)
    (hProcess_parent : ∀ a, KOnly σ (Process_parent a)) (hProcess_status : StatusOk σ Process_status)
    (hdrop_FdTable : ∀ x, KOnly σ (drop_FdTable x)) (hEXITED_block : KOnly σ EXITED_block)
    (hEXITED_interrupted : KOnly σ EXITED_interrupted) {parent : UInt32} {target : Option UInt32}
    {interruptible nohang : Bool} {r : Rust.Result (Option (UInt32 × UInt32)) Mm.Errno × Mm.St}
    (h : Mm.wait_child c Process_parent Process_status drop_FdTable EXITED_block EXITED_interrupted parent target
      interruptible nohang cur = .ok r) : UKW σ q st r.2 := by
  have hI0 : WaitInv σ q st (Rust.Result.err (Mm.Errno.ECHILD c), Option.none) cur := ⟨k, hkeys, fun _ e => by cases e⟩
  have hb : ∀ x s r, WaitInv σ q st x s → EXITED_block s = .ok r → WaitInv σ q st x r.2 := by
    intro x s r hI e
    have o := hEXITED_block s r e
    exact ⟨ukw_step hI.1 o.asids o.pool o.asm o.stack o.bufs o.mm (fun y hy hne => absurd (o.mem y hy) hne),
      by rw [o.table]; exact hI.2.1, hI.2.2⟩
  have hi : ∀ x s r, WaitInv σ q st x s → EXITED_interrupted s = .ok r → WaitInv σ q st x r.2 := by
    intro x s r hI e
    have o := hEXITED_interrupted s r e
    exact ⟨ukw_step hI.1 o.asids o.pool o.asm o.stack o.bufs o.mm (fun y hy hne => absurd (o.mem y hy) hne),
      by rw [o.table]; exact hI.2.1, hI.2.2⟩
  unfold Mm.wait_child at h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨w, hw, h⟩ := Rust.bind_eq_ok h
    have hW := waitUntilI_inv hi hb (wait_closure_inv (c := c) (parent := parent) (target := target) (nohang := nohang)
      hProcess_parent hProcess_status hdrop_FdTable) cur.waits _ cur w hI0 hw
    refine res_cases h (fun e h => ?_) (fun x h => ?_)
    · obtain ⟨rd, hd, h⟩ := Rust.bind_eq_ok h
      cases h
      exact (dropOptArc_none_uk hW.1 hdrop_FdTable hW.2.2 hd).1
    · obtain ⟨rd, hd, h⟩ := Rust.bind_eq_ok h
      cases h
      exact (dropOptArc_none_uk hW.1 hdrop_FdTable hW.2.2 hd).1
  · obtain ⟨w, hw, h⟩ := Rust.bind_eq_ok h
    have hW := waitUntil_inv hb (wait_closure_inv (c := c) (parent := parent) (target := target) (nohang := nohang)
      hProcess_parent hProcess_status hdrop_FdTable) cur.waits _ cur w hI0 hw
    obtain ⟨rd, hd, h⟩ := Rust.bind_eq_ok h
    cases h
    exact (dropOptArc_none_uk hW.1 hdrop_FdTable hW.2.2 hd).1

/-- The join point of `sys_wait` after the `check`. -/
theorem sys_wait_j_1_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {EXITED_block : Mm.St → Rust.Out (Unit × Mm.St)}
    {EXITED_interrupted : Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} (E : Pre c σ s q p st) (k : UKW σ q st cur) (hkeys : KeysNodup cur.TABLE)
    (hProcess_parent : ∀ a, KOnly σ (Process_parent a)) (hProcess_status : StatusOk σ Process_status)
    (hdrop_FdTable : ∀ x, KOnly σ (drop_FdTable x)) (hEXITED_block : KOnly σ EXITED_block)
    (hEXITED_interrupted : KOnly σ EXITED_interrupted) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {status flags : UInt64} {target : Option UInt32} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_wait.j_1 c Process_parent Process_status drop_FdTable EXITED_block EXITED_interrupted Process_pid p status flags target cur = .ok r) : UKW σ q st r.2 := by
  unfold Mm.sys_wait.j_1 at h
  obtain ⟨t, h0, h⟩ := Rust.bind_eq_ok h
  have k0 := ukw_kOnly k (hProcess_pid _) h0
  have hk0 : KeysNodup t.2.TABLE := by rw [(hProcess_pid _ _ _ h0).table]; exact hkeys
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := wait_child_uk k0 hk0 hProcess_parent hProcess_status hdrop_FdTable hEXITED_block hEXITED_interrupted h1
  refine res_cases h (fun e h => by cases h; exact k1) (fun x h => ?_)
  rcases opt_ok h with ⟨y, _, hy⟩ | ⟨_, hy⟩
  · rcases ite_ok hy with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
      obtain ⟨k2, _, _⟩ := ukw_placeBytes E k1 h2
      obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
      have k3 := (ukw_copyOut E k2 h3).1
      refine res_cases h (fun e h => by cases h; exact k3) (fun _ h => by cases h; exact k3)
    · cases h
      exact k1
  · cases hy
    exact k1

theorem sys_wait_j_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {EXITED_block : Mm.St → Rust.Out (Unit × Mm.St)}
    {EXITED_interrupted : Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} (E : Pre c σ s q p st) (k : UKW σ q st cur) (hkeys : KeysNodup cur.TABLE)
    (hProcess_parent : ∀ a, KOnly σ (Process_parent a)) (hProcess_status : StatusOk σ Process_status)
    (hdrop_FdTable : ∀ x, KOnly σ (drop_FdTable x)) (hEXITED_block : KOnly σ EXITED_block)
    (hEXITED_interrupted : KOnly σ EXITED_interrupted) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {status flags : UInt64} {x : Option UInt32} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_wait.j c Process_parent Process_status drop_FdTable EXITED_block EXITED_interrupted Process_pid p status flags x cur = .ok r) : UKW σ q st r.2 := by
  unfold Mm.sys_wait.j at h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
    have k4 : UKW σ q st t4.2 := by rw [check_uk h4]; exact k
    have hk4 : KeysNodup t4.2.TABLE := by rw [check_uk h4]; exact hkeys
    refine res_cases h (fun e h => by cases h; exact k4) (fun _ h => ?_)
    exact sys_wait_j_1_uk E k4 hk4 hProcess_parent hProcess_status hdrop_FdTable hEXITED_block hEXITED_interrupted hProcess_pid h
  · exact sys_wait_j_1_uk E k hkeys hProcess_parent hProcess_status hdrop_FdTable hEXITED_block hEXITED_interrupted hProcess_pid h

/-- **`sys_wait`** (`syscall.rs:390-408`): the process table, the reaped
child's `Arc<Process>` (its memory map gone), and the exit code `copy_out`
to the caller. -/
theorem sys_wait_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {Process_parent : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)}
    {Process_status : UInt64 → Mm.St → Rust.Out (Option UInt32 × Mm.St)}
    {drop_FdTable : Mm.FdTable → Mm.St → Rust.Out (Unit × Mm.St)} {EXITED_block : Mm.St → Rust.Out (Unit × Mm.St)}
    {EXITED_interrupted : Mm.St → Rust.Out (Bool × Mm.St)}
    {Process_pid : UInt64 → Mm.St → Rust.Out (UInt32 × Mm.St)} (E : Pre c σ s q p st) (hkeys : KeysNodup st.TABLE)
    (hProcess_parent : ∀ a, KOnly σ (Process_parent a)) (hProcess_status : StatusOk σ Process_status)
    (hdrop_FdTable : ∀ x, KOnly σ (drop_FdTable x)) (hEXITED_block : KOnly σ EXITED_block)
    (hEXITED_interrupted : KOnly σ EXITED_interrupted) (hProcess_pid : ∀ a, KOnly σ (Process_pid a))
    {pid status flags : UInt64} {r : Rust.Result UInt64 Mm.Errno × Mm.St}
    (h : Mm.sys_wait c Process_parent Process_status drop_FdTable EXITED_block EXITED_interrupted Process_pid p pid status flags st = .ok r) : UKW σ q st r.2 := by
  unfold Mm.sys_wait at h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact sys_wait_j_uk E (ukw_refl σ q st) hkeys hProcess_parent hProcess_status hdrop_FdTable hEXITED_block hEXITED_interrupted hProcess_pid h
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · exact sys_wait_j_uk E (ukw_refl σ q st) hkeys hProcess_parent hProcess_status hdrop_FdTable hEXITED_block hEXITED_interrupted hProcess_pid h
  · cases h
    exact ukw_refl σ q st

end PtOs.MmRust

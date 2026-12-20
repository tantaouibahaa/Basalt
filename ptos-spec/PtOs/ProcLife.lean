/-!
# The life of a process object: when its last reference is dropped

pt-os keeps a process (`os/src/process.rs`) in an `Arc<Process>`: the
process table holds one reference per entry, the thread running it holds
one (`process_main`'s `p`), `spawn` holds some while it builds the process,
and any thread may hold more for a while (`find`, `list`, `spawn`'s parent,
`wait_child`'s reaped zombie). The last drop runs `Process`'s drop glue,
which drops its memory map if it still has one: `Drop for AddressSpace`
destroys the address space. For isolation that address space must not be
one a thread has loaded (`TTBR0_EL1`) or will load again.

This file models that protocol for one object, as read off
`os/src/process.rs` (pt-os 95dd5b8), and proves the discipline it keeps:

* `Obj`: the object's strong count and who holds its references (`sp`:
  `spawn`'s locals `p`, `theirs`, `gone`; `th`: its own thread; `tr`: other
  threads' passing references; `tab`: the process table), whether it has a
  memory map (`mm`), an exit status (`status`), whether its thread was made
  (`started`: `Builder::spawn` returned `Ok`) and whether that thread loaded
  its tables (`loaded`: `process_main`'s `set_address_space`).
* `Ev`, `En`, `next`: one event per place in the code that changes these,
  with the line it is at; `Reach`: the states reached from a free object.
  Events of different objects do not interact here (each changes one
  object's references), so a run of the whole system is, for each object, a
  run of this model (interleaved with the others').
* **`inv_reach`**: in every reached state the count is the number of
  references held (`cnt = sp + th + tr + tab`), an object with a memory map
  whose thread was made is in the table and held by its thread, an object
  with an exit status has no memory map, and an object whose tables were
  loaded had its thread made.
* **`last_drop`**: a drop of the last reference (count 1) to an object that
  still has a memory map is of an object whose thread was never made, so
  whose tables were never loaded: what its drop destroys is an address
  space no thread has loaded or will load. `drop_live`: no drop happens at
  count 0 (no use after free). `exited_no_mm`: after `exit_process` there
  is no memory map left to destroy.
* **`race`**: the last drop of an object with a memory map is not always
  `spawn`'s or after `exit_process` took the map: if `Builder::spawn` fails
  (`process.rs:413-422`) while another thread holds a reference it took from
  the table (`find`, `list`) after `spawn` released the table's lock, that
  thread's drop is the last one, the memory map still there. The address
  space it destroys was never loaded (`last_drop`), so this is fine for
  isolation; but "the last drop happens only after `exit_process` took the
  memory map" is false as stated.

What is read off the source: that these are all the places that take,
move or drop a reference to a `Process` or change its memory map, status
or thread, and their order (`spawn` inserts before `Builder::spawn`;
`process_main` loads its tables first and calls `exit_process` last;
`exit_process` takes the map before it sets the status; `wait_child` and
`exit_process` reap only zombies). The model allows more interleavings
than the code (it ignores the table's lock), so its theorems hold for the
code's runs too, and the `race` trace is one the code can run (the lock is
released at `process.rs:392`, before `Builder::spawn`).
-/

namespace PtOs.ProcLife

/-- One process object: its strong count, who holds its references, and
its state. -/
structure Obj where
  /-- The strong count. -/
  cnt : Nat
  /-- References `spawn` holds (`p`, `theirs`, `gone`). -/
  sp : Nat
  /-- The reference its thread holds (`process_main`'s `p`, at first in
  `Builder::spawn`'s closure). -/
  th : Nat
  /-- References other threads hold for a while (`find`, `list`, a `spawn`
  call's parent, `wait_child`'s and `exit_process`'s reaped zombies). -/
  tr : Nat
  /-- References the process table holds. -/
  tab : Nat
  /-- `mm` is `Some`. -/
  mm : Bool
  /-- `status` is `Some` (it exited). -/
  status : Bool
  /-- `Builder::spawn` made its thread. -/
  started : Bool
  /-- Its thread loaded its tables. -/
  loaded : Bool

/-- A free object (nothing allocated there). -/
def fresh : Obj := ⟨0, 0, 0, 0, 0, false, false, false, false⟩

/-- The events, by where they are in `os/src/process.rs`. -/
inductive Ev where
  /-- `Arc::new(Process { .., mm: Mutex::new(Some(mm)), .. })` (`:359-375`). -/
  | new
  /-- `t.insert(pid, p.clone())` (`:376`). -/
  | insert
  /-- `let theirs = p.clone();` (`:403`). -/
  | spClone
  /-- `b.spawn(move || process_main(theirs, frame))` returns `Ok`
  (`:408-409`): `theirs` is the new thread's. -/
  | spawnOk
  /-- `t.remove(&pid)` (`:387`, a doomed spawn) or `TABLE.lock().remove(&pid)`
  (`:417`, `Builder::spawn` failed): the table's reference is `spawn`'s now. -/
  | spTake
  /-- A drop of one of `spawn`'s references: the removed entry (`:387`),
  `theirs` in `Builder::spawn`'s error path, `gone` (`:420`), `p` at a
  return. -/
  | spDrop
  /-- `process_main` loads the process's tables (`:434-436`, after its
  `expect("process without memory")`). -/
  | load
  /-- `exit_process` (`:474-491`): `set_address_space(0)`, `drop(p.mm.lock()
  .take())`, then `*p.status.lock() = Some(status)`. -/
  | exit
  /-- `process_main` returns after `exit_process` (`:471-472`): its `p`
  dropped. -/
  | mainDrop
  /-- A zombie taken out of the table: `wait_child`'s `reaped = t.remove(&pid)`
  (`:526`), `exit_process`'s detached zombies (`:495-497`). -/
  | reapTake
  /-- A reference taken from the table: `find` (`:264`), `list` (`:269`),
  another `spawn`'s parent (`:346`). -/
  | trClone
  /-- The drop of such a reference (or of a reaped zombie, `:500`, `:542`). -/
  | trDrop

/-- When the code can do the event. -/
def En : Ev → Obj → Prop
  | .new, o => o.cnt = 0
  | .insert, o => 1 ≤ o.sp ∧ o.tab = 0 ∧ o.started = false ∧ o.status = false
  | .spClone, o => 1 ≤ o.sp ∧ o.started = false
  | .spawnOk, o => 2 ≤ o.sp ∧ o.tab = 1 ∧ o.th = 0 ∧ o.started = false
  | .spTake, o => o.tab = 1 ∧ o.started = false
  | .spDrop, o => 1 ≤ o.sp
  | .load, o => o.th = 1 ∧ o.mm = true
  | .exit, o => o.th = 1 ∧ o.status = false
  | .mainDrop, o => o.th = 1 ∧ o.status = true
  | .reapTake, o => o.tab = 1 ∧ o.status = true
  | .trClone, o => o.tab = 1
  | .trDrop, o => 1 ≤ o.tr

/-- The memory map after a drop: the last reference's drop glue drops it. -/
def glue (o : Obj) : Bool := if o.cnt = 1 then false else o.mm

/-- What the event leaves. -/
def next : Ev → Obj → Obj
  | .new, _ => ⟨1, 1, 0, 0, 0, true, false, false, false⟩
  | .insert, o => ⟨o.cnt + 1, o.sp, o.th, o.tr, o.tab + 1, o.mm, o.status, o.started, o.loaded⟩
  | .spClone, o => ⟨o.cnt + 1, o.sp + 1, o.th, o.tr, o.tab, o.mm, o.status, o.started, o.loaded⟩
  | .spawnOk, o => ⟨o.cnt, o.sp - 1, o.th + 1, o.tr, o.tab, o.mm, o.status, true, o.loaded⟩
  | .spTake, o => ⟨o.cnt, o.sp + 1, o.th, o.tr, o.tab - 1, o.mm, o.status, o.started, o.loaded⟩
  | .spDrop, o => ⟨o.cnt - 1, o.sp - 1, o.th, o.tr, o.tab, glue o, o.status, o.started, o.loaded⟩
  | .load, o => ⟨o.cnt, o.sp, o.th, o.tr, o.tab, o.mm, o.status, o.started, true⟩
  | .exit, o => ⟨o.cnt, o.sp, o.th, o.tr, o.tab, false, true, o.started, o.loaded⟩
  | .mainDrop, o => ⟨o.cnt - 1, o.sp, o.th - 1, o.tr, o.tab, glue o, o.status, o.started, o.loaded⟩
  | .reapTake, o => ⟨o.cnt, o.sp, o.th, o.tr + 1, o.tab - 1, o.mm, o.status, o.started, o.loaded⟩
  | .trClone, o => ⟨o.cnt + 1, o.sp, o.th, o.tr + 1, o.tab, o.mm, o.status, o.started, o.loaded⟩
  | .trDrop, o => ⟨o.cnt - 1, o.sp, o.th, o.tr - 1, o.tab, glue o, o.status, o.started, o.loaded⟩

/-- The events that drop a reference. -/
def IsDrop : Ev → Prop
  | .spDrop => True
  | .mainDrop => True
  | .trDrop => True
  | _ => False

/-- The states reached from a free object. -/
inductive Reach : Obj → Prop where
  | fresh : Reach fresh
  | step {o : Obj} (ev : Ev) : Reach o → En ev o → Reach (next ev o)

/-- What every reached state keeps. -/
structure Inv (o : Obj) : Prop where
  /-- The count is the number of references held. -/
  cnt : o.cnt = o.sp + o.th + o.tr + o.tab
  tab1 : o.tab ≤ 1
  th1 : o.th ≤ 1
  /-- A process with a memory map whose thread was made is in the table and
  held by its thread. -/
  run : o.mm = true → o.started = true → o.tab = 1 ∧ o.th = 1
  /-- A process with an exit status has no memory map. -/
  stat : o.status = true → o.mm = false
  /-- A process whose tables were loaded had its thread made. -/
  load : o.loaded = true → o.started = true
  /-- Only its thread holds a process's thread reference once it is made. -/
  th0 : o.th = 1 → o.started = true

theorem inv_fresh : Inv fresh :=
  ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun h => by cases h, fun h => by cases h, fun h => by cases h, fun h => by cases h⟩

theorem glue_false {o : Obj} (h : o.mm = false) : glue o = false := by
  unfold glue
  by_cases e : o.cnt = 1
  · rw [if_pos e]
  · rw [if_neg e, h]

theorem glue_true {o : Obj} (h : glue o = true) : o.mm = true := by
  unfold glue at h
  by_cases e : o.cnt = 1
  · rw [if_pos e] at h
    cases h
  · rw [if_neg e] at h
    exact h

/-- **The events keep the invariant.** -/
theorem inv_next {o : Obj} (hi : Inv o) (ev : Ev) (he : En ev o) : Inv (next ev o) := by
  have c := hi.cnt
  have t1 := hi.tab1
  have h1 := hi.th1
  cases ev with
  | new =>
    exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ h => by cases h, fun h => by cases h, fun h => by cases h,
      fun h => by cases h⟩
  | insert =>
    obtain ⟨hs, ht, hst, hstat⟩ := he
    refine ⟨?_, ?_, ?_, fun _ h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp only [next]
      omega
    · simp only [next]
      omega
    · exact h1
    · have h' : o.started = true := h
      rw [hst] at h'
      cases h'
    · have h' : o.status = true := h
      rw [hstat] at h'
      cases h'
    · exact hi.load h
    · exact hi.th0 h
  | spClone =>
    obtain ⟨_, hst⟩ := he
    refine ⟨?_, t1, h1, fun hm h => hi.run hm h, fun h => hi.stat h, fun h => hi.load h, fun h => hi.th0 h⟩
    simp only [next]
    omega
  | spawnOk =>
    obtain ⟨hs, ht, hth, hst⟩ := he
    refine ⟨?_, t1, ?_, fun _ _ => ?_, fun h => hi.stat h, fun _ => rfl, fun _ => rfl⟩
    · simp only [next]
      omega
    · simp only [next]
      omega
    · simp only [next]
      omega
  | spTake =>
    obtain ⟨ht, hst⟩ := he
    refine ⟨?_, ?_, h1, fun _ h => ?_, fun h => hi.stat h, fun h => hi.load h, fun h => hi.th0 h⟩
    · simp only [next]
      omega
    · simp only [next]
      omega
    · have h' : o.started = true := h
      rw [hst] at h'
      cases h'
  | spDrop =>
    refine ⟨?_, t1, h1, fun hm h => hi.run (glue_true hm) h, fun h => glue_false (hi.stat h), fun h => hi.load h,
      fun h => hi.th0 h⟩
    have hs : 1 ≤ o.sp := he
    simp only [next]
    omega
  | load =>
    obtain ⟨hth, _⟩ := he
    exact ⟨c, t1, h1, fun hm h => hi.run hm h, fun h => hi.stat h, fun _ => hi.th0 hth, fun h => hi.th0 h⟩
  | exit =>
    exact ⟨c, t1, h1, fun h => by cases h, fun _ => rfl, fun h => hi.load h, fun h => hi.th0 h⟩
  | mainDrop =>
    obtain ⟨hth, hstat⟩ := he
    have hm : o.mm = false := hi.stat hstat
    refine ⟨?_, t1, ?_, fun h => ?_, fun _ => glue_false hm, fun h => hi.load h, fun h => ?_⟩
    · simp only [next]
      omega
    · simp only [next]
      omega
    · have h' : glue o = true := h
      rw [glue_false hm] at h'
      cases h'
    · have h' : o.th - 1 = 1 := h
      omega
  | reapTake =>
    obtain ⟨ht, hstat⟩ := he
    have hm : o.mm = false := hi.stat hstat
    refine ⟨?_, ?_, h1, fun h => ?_, fun h => hi.stat h, fun h => hi.load h, fun h => hi.th0 h⟩
    · simp only [next]
      omega
    · simp only [next]
      omega
    · have h' : o.mm = true := h
      rw [hm] at h'
      cases h'
  | trClone =>
    refine ⟨?_, t1, h1, fun hm h => hi.run hm h, fun h => hi.stat h, fun h => hi.load h, fun h => hi.th0 h⟩
    simp only [next]
    omega
  | trDrop =>
    refine ⟨?_, t1, h1, fun hm h => hi.run (glue_true hm) h, fun h => glue_false (hi.stat h), fun h => hi.load h,
      fun h => hi.th0 h⟩
    have ht : 1 ≤ o.tr := he
    simp only [next]
    omega

/-- **Every reached state keeps the invariant.** -/
theorem inv_reach {o : Obj} (h : Reach o) : Inv o := by
  induction h with
  | fresh => exact inv_fresh
  | step ev _ he ih => exact inv_next ih ev he

/-- A drop takes a reference someone holds: the count is not 0 (no use
after free). -/
theorem drop_live {o : Obj} {ev : Ev} (h : Reach o) (he : En ev o) (hd : IsDrop ev) : 1 ≤ o.cnt := by
  have c := (inv_reach h).cnt
  cases ev with
  | spDrop =>
    have hs : 1 ≤ o.sp := he
    omega
  | mainDrop =>
    obtain ⟨hth, _⟩ := he
    omega
  | trDrop =>
    have ht : 1 ≤ o.tr := he
    omega
  | _ => exact absurd hd id

/-- **The drop discipline**: the last reference to a process object that
still has a memory map is dropped only if its thread was never made, so
its tables were never loaded (and never will be: no thread will run it). -/
theorem last_drop {o : Obj} {ev : Ev} (h : Reach o) (he : En ev o) (hd : IsDrop ev) (h1 : o.cnt = 1)
    (hm : o.mm = true) : o.started = false ∧ o.loaded = false := by
  have hi := inv_reach h
  have c := hi.cnt
  have hst : o.started = false := by
    cases e : o.started with
    | false => rfl
    | true =>
      obtain ⟨ht, hth⟩ := hi.run hm e
      omega
  refine ⟨hst, ?_⟩
  cases e : o.loaded with
  | false => rfl
  | true =>
    have := hi.load e
    rw [hst] at this
    cases this

/-- At the last reference, the drop glue drops the memory map: none is left. -/
theorem last_drop_glue {o : Obj} (h1 : o.cnt = 1) : glue o = false := by
  unfold glue
  rw [if_pos h1]

/-- After `exit_process` (an exit status) there is no memory map to drop. -/
theorem exited_no_mm {o : Obj} (h : Reach o) (hs : o.status = true) : o.mm = false := (inv_reach h).stat hs

/-! ## The race: a last drop that is neither `spawn`'s nor after exit -/

/-- `spawn` after `Arc::new`, `t.insert` and `let theirs = p.clone()`, with
another thread holding a reference from `find`/`list` taken after the table's
lock was released (`process.rs:392`), then `Builder::spawn` failing (its
closure, holding `theirs`, dropped), `gone` taken out of the table and
dropped, and `p` dropped at `spawn`'s return. -/
def raceState : Obj :=
  next .spDrop (next .spDrop (next .spTake (next .spDrop (next .trClone (next .spClone (next .insert (next .new fresh)))))))

theorem race_reach : Reach raceState := by
  have r1 : Reach (next .new fresh) := Reach.step .new Reach.fresh rfl
  have r2 : Reach (next .insert (next .new fresh)) := Reach.step .insert r1 ⟨by decide, rfl, rfl, rfl⟩
  have r3 : Reach (next .spClone (next .insert (next .new fresh))) := Reach.step .spClone r2 ⟨by decide, rfl⟩
  have r4 : Reach (next .trClone (next .spClone (next .insert (next .new fresh)))) := Reach.step .trClone r3 rfl
  have r5 : Reach (next .spDrop (next .trClone (next .spClone (next .insert (next .new fresh))))) :=
    Reach.step .spDrop r4 (by decide)
  have r6 : Reach (next .spTake (next .spDrop (next .trClone (next .spClone (next .insert (next .new fresh)))))) :=
    Reach.step .spTake r5 ⟨rfl, rfl⟩
  have r7 : Reach (next .spDrop (next .spTake (next .spDrop (next .trClone (next .spClone (next .insert (next .new fresh))))))) :=
    Reach.step .spDrop r6 (by decide)
  exact Reach.step .spDrop r7 (by decide)

/-- **The race**: in a reached state the other thread's drop is the last
reference's, the memory map still there and no exit status: the last drop
is not after `exit_process` took the map. Its thread was never made
(`last_drop`), so the address space it destroys was never loaded. -/
theorem race :
    Reach raceState ∧ En .trDrop raceState ∧ IsDrop .trDrop ∧ raceState.cnt = 1 ∧ raceState.mm = true ∧
      raceState.status = false ∧ raceState.started = false ∧ (next .trDrop raceState).cnt = 0 ∧
      (next .trDrop raceState).mm = false :=
  ⟨race_reach, (by decide : 1 ≤ raceState.tr), True.intro, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PtOs.ProcLife

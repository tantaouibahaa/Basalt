/-!
# Soundness of the declaration checks

Inductive blocks (DESIGN.md §10), quotients (§10a) and replay: whatever
the reference checker accepts satisfies `Replays`.
-/

import Selfcheck.SoundCore

namespace Selfcheck

theorem bool_false {b : Bool} (h : ¬ b = true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

/-! ## Telescopes -/

section
variable {env : Env} {U : Nat} {r : Fns}

theorem pushTele_append : (Γ : Ctx) → (As Bs : List Expr) → pushTele Γ (As ++ Bs) = pushTele (pushTele Γ As) Bs := by
  intro Γ As
  induction As generalizing Γ with
  | nil => intro Bs; rfl
  | cons A As ih => intro Bs; exact ih _ Bs

theorem teleDefEq_refl : (Γ : Ctx) → (As : List Expr) → TeleDefEq env U Γ As As := by
  intro Γ As
  induction As generalizing Γ with
  | nil => exact TeleDefEq.nil
  | cons A As ih => exact TeleDefEq.cons (IsDefEq.refl A) (ih _)

theorem pis_congr {Γ : Ctx} {As As' : List Expr} (h : TeleDefEq env U Γ As As') :
    ∀ (B B' : Expr), IsDefEq env U (pushTele Γ As) B B' → IsDefEq env U Γ (Expr.pis As B) (Expr.pis As' B') := by
  induction h with
  | nil => intro B B' hB; exact hB
  | cons hA _ ih => intro B B' hB; exact IsDefEq.pi hA (ih B B' hB)

theorem pis_tail {Γ : Ctx} (As : List Expr) {B B' : Expr} (h : IsDefEq env U (pushTele Γ As) B B') :
    IsDefEq env U Γ (Expr.pis As B) (Expr.pis As B') :=
  pis_congr (teleDefEq_refl Γ As) B B' h

theorem teleCheck_sound (hr : Sound env U r) : (Γ : Ctx) → (As As' : List Expr) → teleCheck r Γ As As' = true →
    TeleDefEq env U Γ As As' := by
  intro Γ As
  induction As generalizing Γ with
  | nil =>
    intro As' h
    cases As' with
    | nil => exact TeleDefEq.nil
    | cons _ _ => cases h
  | cons A As ih =>
    intro As' h
    cases As' with
    | nil => cases h
    | cons A' As' =>
      obtain ⟨h1, h2⟩ := band_true h
      exact TeleDefEq.cons (hr.isDefEq h1) (ih _ As' h2)

theorem peel_sound (hr : Sound env U r) : (k : Nat) → (Γ : Ctx) → (T : Expr) → (p : Prod (List Expr) Level) →
    peel r k Γ T = .some p → IsDefEq env U Γ T (Expr.pis p.1 (.sort p.2)) := by
  intro k
  induction k with
  | zero => intro Γ T p h; cases h
  | succ k ih =>
    intro Γ T p h
    unfold peel at h
    have hw := hr.whnf Γ T
    cases hs : r.whnf Γ T with
    | pi A B =>
      rw [hs] at h hw
      try dsimp only at h
      obtain ⟨q, hq, h⟩ := obind_some h
      cases h
      exact IsDefEq.trans hw (IsDefEq.pi (IsDefEq.refl A) (ih _ B q hq))
    | sort l =>
      rw [hs] at h hw
      cases h
      exact hw
    | _ => rw [hs] at h; cases h

/-! ## The types of a block -/

theorem checkTypeShapes_sound (hr : Sound env U r) {n np : Nat} {params : List Expr} {level : Level} :
    (ts : List IndType) → (pairs : List (Prod IndType (List Expr))) →
    checkTypeShapes r n np params level ts = .some pairs →
    List.map Prod.fst pairs = ts ∧
    ∀ (j : Nat) (p : Prod IndType (List Expr)), List.get? pairs j = .some p →
      (∃ s, HasType env U .nil p.1.type (.sort s)) ∧
      IsDefEq env U .nil p.1.type (Expr.pis (params ++ p.2) (.sort level)) := by
  intro ts
  induction ts with
  | nil =>
    intro pairs h
    cases h
    exact ⟨rfl, fun j p hj => by cases hj⟩
  | cons t ts ih =>
    intro pairs h
    unfold checkTypeShapes at h
    obtain ⟨u, hu, h⟩ := obind_some h
    obtain ⟨p, hp, h⟩ := obind_some h
    obtain ⟨g, h⟩ := oguard_some h
    obtain ⟨rest, hrest, h⟩ := obind_some h
    cases h
    obtain ⟨g12, g3⟩ := band_true g
    obtain ⟨_, g2⟩ := band_true g12
    obtain ⟨hmap, hall⟩ := ih rest hrest
    constructor
    · show List.cons t (List.map Prod.fst rest) = List.cons t ts
      rw [hmap]
    · intro j q hj
      cases j with
      | zero =>
        cases hj
        refine ⟨⟨u, hr.inferSort hu⟩, ?_⟩
        have e := peel_sound hr n .nil t.type p hp
        have e2 : Expr.pis p.1 (.sort p.2) = Expr.pis (ltake np p.1 ++ ldrop np p.1) (.sort p.2) := by
          rw [ltake_ldrop]
        rw [e2, Expr.pis_append] at e
        rw [Expr.pis_append]
        exact IsDefEq.trans e (pis_congr (teleCheck_sound hr .nil _ _ g2) _ _
          (pis_tail _ (IsDefEq.sort (Level.equiv_sound g3))))
      | succ j => exact hall j q hj

/-! ## Constructors and fields -/

theorem recShape_base {L : Nat} {sh : Shape} {np i : Nat} {Γ : Ctx} {ny : Nat} {W : Expr} {rf : RecField}
    (h : obind (Expr.asConst (Expr.spine W).1) (fun h =>
         obind (indexOf h.1 sh.names) (fun t =>
           obind (List.get? sh.nidx t) (fun ni =>
             oguard (levelsBeq h.2 (BlockD.lv L) && Nat.beq (List.length (Expr.spine W).2) (np + ni) &&
                 exprsBeq (ltake np (Expr.spine W).2) (Expr.vars np (i + ny)) &&
                 free sh.names (ldrop np (Expr.spine W).2)) (
               .some (RecField.mk .nil t (ldrop np (Expr.spine W).2)))))) = .some rf) :
    ∃ I ni, List.get? sh.names rf.target = .some I ∧ List.get? sh.nidx rf.target = .some ni ∧
      List.length rf.idx = ni ∧ free sh.names rf.ys = true ∧ free sh.names rf.idx = true ∧
      IsDefEq env U Γ W (Expr.pis rf.ys (Expr.apps (.const I (BlockD.lv L))
        (Expr.vars np (i + ny + List.length rf.ys) ++ rf.idx))) := by
  obtain ⟨hd, hhd, h⟩ := obind_some h
  obtain ⟨t, ht, h⟩ := obind_some h
  obtain ⟨ni, hni, h⟩ := obind_some h
  obtain ⟨g, h⟩ := oguard_some h
  cases h
  obtain ⟨g123, g4⟩ := band_true g
  obtain ⟨g12, g3⟩ := band_true g123
  obtain ⟨g1, g2⟩ := band_true g12
  have hW := Expr.spine_const hhd
  have hlen := Nat.eq_of_beq_eq_true _ _ g2
  refine ⟨hd.1, ni, indexOf_nth hd.1 sh.names t ht, hni, ?_, rfl, g4, ?_⟩
  · show List.length (ldrop np (Expr.spine W).2) = ni
    rw [length_ldrop, hlen]
    omega
  · show IsDefEq env U Γ W (Expr.apps (.const hd.1 (BlockD.lv L))
      (Expr.vars np (i + ny + 0) ++ ldrop np (Expr.spine W).2))
    rw [Nat.add_zero, ← exprsBeq_eq _ _ g3, ← levelsBeq_eq _ _ g1, ltake_ldrop, ← hW]
    exact IsDefEq.refl W

theorem recShape_sound (hr : Sound env U r) {L : Nat} {sh : Shape} {np i : Nat} :
    (k : Nat) → (Γ : Ctx) → (ny : Nat) → (W : Expr) → (rf : RecField) →
    recShape r L sh np i k Γ ny W = .some rf →
    ∃ I ni, List.get? sh.names rf.target = .some I ∧ List.get? sh.nidx rf.target = .some ni ∧
      List.length rf.idx = ni ∧ free sh.names rf.ys = true ∧ free sh.names rf.idx = true ∧
      IsDefEq env U Γ W (Expr.pis rf.ys (Expr.apps (.const I (BlockD.lv L))
        (Expr.vars np (i + ny + List.length rf.ys) ++ rf.idx))) := by
  intro k
  induction k with
  | zero => intro Γ ny W rf h; cases h
  | succ k ih =>
    intro Γ ny W rf h
    cases W with
    | pi A B =>
      unfold recShape at h
      try dsimp only at h
      obtain ⟨g, h⟩ := oguard_some h
      obtain ⟨rf', hrf', h⟩ := obind_some h
      cases h
      obtain ⟨I, ni, h1, h2, h3, h4, h5, h6⟩ := ih _ _ _ rf' hrf'
      refine ⟨I, ni, h1, h2, h3, ?_, h5, ?_⟩
      · show ((!Expr.mentions sh.names A) && free sh.names rf'.ys) = true
        rw [g, h4]
        rfl
      · have e : i + (ny + 1) + List.length rf'.ys = i + ny + (List.length rf'.ys + 1) := by omega
        rw [e] at h6
        exact IsDefEq.pi (IsDefEq.refl A) (IsDefEq.trans (hr.whnf _ B) h6)
    | bvar j => exact recShape_base h
    | sort l => exact recShape_base h
    | const c ls => exact recShape_base h
    | app f a => exact recShape_base h
    | lam A b => exact recShape_base h
    | letE T v b => exact recShape_base h
    | lit m => exact recShape_base h
    | str t => exact recShape_base h
    | proj s j e => exact recShape_base h

theorem classify_sound (hr : Sound env U r) {n : Nat} {sh : Shape} {np : Nat} {Γ : Ctx} {i : Nat} {F : Expr}
    {rf : Option RecField} (s : Level) (h : classify r n U sh np Γ i F = .some rf) :
    FieldKindOK env U sh np Γ i (FieldD.mk F s rf) := by
  unfold classify at h
  by_cases hm : Expr.mentions sh.names (r.whnf Γ F) = true
  · rw [if_pos hm] at h
    obtain ⟨rf', hrf', h⟩ := obind_some h
    cases h
    obtain ⟨I, ni, h1, h2, h3, h4, h5, h6⟩ := recShape_sound hr n Γ 0 _ rf' hrf'
    rw [Nat.add_zero] at h6
    exact FieldKindOK.recur rfl h1 h2 h3 h4 h5 (IsDefEq.trans (hr.whnf Γ F) h6)
  · rw [if_neg hm] at h
    cases h
    exact FieldKindOK.nonrec rfl (hr.whnf Γ F) (bool_false hm)

theorem checkFields_sound (hr : Sound env U r) {n : Nat} {sh : Shape} {np : Nat} :
    (Fs : List Expr) → (Γ : Ctx) → (i : Nat) → (fds : List FieldD) →
    checkFields r n U sh np Γ i Fs = .some fds →
    FieldsOK env U sh np Γ i fds ∧ List.map FieldD.type fds = Fs := by
  intro Fs
  induction Fs with
  | nil => intro Γ i fds h; cases h; exact ⟨FieldsOK.nil, rfl⟩
  | cons F Fs ih =>
    intro Γ i fds h
    unfold checkFields at h
    obtain ⟨s, hs, h⟩ := obind_some h
    obtain ⟨g, h⟩ := oguard_some h
    obtain ⟨rf, hrf, h⟩ := obind_some h
    obtain ⟨fds', hfds, h⟩ := obind_some h
    cases h
    obtain ⟨ih1, ih2⟩ := ih _ _ fds' hfds
    have hu : Level.alwaysZero sh.level = true ∨ Level.Le s sh.level := by
      cases bor_true g with
      | inl g1 => exact Or.inl g1
      | inr g2 =>
        refine Or.inr (fun σ => ?_)
        have := Level.geqF_sound 1000 _ _ g2 σ
        rw [Level.simp_eval, Level.simp_eval] at this
        exact this
    constructor
    · exact FieldsOK.cons (hr.inferSort hs) hu (classify_sound hr s hrf) ih1
    · show List.cons F (List.map FieldD.type fds') = List.cons F Fs
      rw [ih2]

theorem checkCtor_sound (hr : Sound env U r) {n : Nat} {params : List Expr} {sh : Shape} {I ni cn : Nat}
    {cty : Expr} {cd : CtorD} (h : checkCtor r n U params sh I ni cn cty = .some cd) :
    CtorOK env U params sh I ni cd ∧ cd.name = cn ∧ cd.type = cty := by
  unfold checkCtor at h
  obtain ⟨g0, h⟩ := oguard_some h
  obtain ⟨s, hs, h⟩ := obind_some h
  obtain ⟨p1, hp1, h⟩ := obind_some h
  obtain ⟨hd, hhd, h⟩ := obind_some h
  obtain ⟨g, h⟩ := oguard_some h
  obtain ⟨fds, hfds, h⟩ := obind_some h
  cases h
  obtain ⟨g15, g6⟩ := band_true g
  obtain ⟨g14, g5⟩ := band_true g15
  obtain ⟨g13, g4⟩ := band_true g14
  obtain ⟨g12, g3⟩ := band_true g13
  obtain ⟨g1, g2⟩ := band_true g12
  obtain ⟨hsplit, _⟩ := Expr.splitN_eq _ cty p1 hp1
  have hall := Expr.splitAll_eq p1.2
  have hsp := Expr.spine_const hhd
  obtain ⟨hF, hmap⟩ := checkFields_sound hr _ _ _ fds hfds
  have hlen : List.length fds = List.length (Expr.splitAll p1.2).1 := by
    rw [← hmap, List.length_map]
  have hlt := exprsBeq_eq _ _ g4
  have hh1 := Nat.eq_of_beq_eq_true _ _ g1
  have hh2 := levelsBeq_eq _ _ g2
  have e1 : (Expr.splitAll p1.2).2 = Expr.apps (.const I (BlockD.lv U))
      (Expr.vars (List.length params) (List.length fds) ++ ldrop (List.length params) (Expr.spine (Expr.splitAll p1.2).2).2) := by
    rw [hlen, ← hlt, ← hh1, ← hh2, ltake_ldrop]
    exact hsp
  have hshape : cty = Expr.pis (p1.1 ++ List.map FieldD.type fds) (Expr.apps (.const I (BlockD.lv U))
      (Expr.vars (List.length params) (List.length fds) ++ ldrop (List.length params) (Expr.spine (Expr.splitAll p1.2).2).2)) := by
    refine hsplit.trans ((congrArg (Expr.pis p1.1) (hall.trans (congrArg (Expr.pis (Expr.splitAll p1.2).1) e1))).trans ?_)
    rw [hmap, Expr.pis_append]
  refine ⟨⟨g0, ⟨s, hr.inferSort hs⟩, hshape, teleCheck_sound hr .nil _ _ g6, ?_, g5, hF⟩, rfl, rfl⟩
  show List.length (ldrop (List.length params) (Expr.spine (Expr.splitAll p1.2).2).2) = ni
  rw [length_ldrop, Nat.eq_of_beq_eq_true _ _ g3]
  omega

theorem checkCtors_sound (hr : Sound env U r) {n : Nat} {params : List Expr} {sh : Shape} {I ni : Nat} :
    (cs : List (Prod Nat Expr)) → (cds : List CtorD) → checkCtors r n U params sh I ni cs = .some cds →
    List.map BlockD.ctorInput cds = cs ∧
      ∀ (k : Nat) (c : CtorD), List.get? cds k = .some c → CtorOK env U params sh I ni c := by
  intro cs
  induction cs with
  | nil => intro cds h; cases h; exact ⟨rfl, fun k c hk => by cases hk⟩
  | cons c cs ih =>
    intro cds h
    unfold checkCtors at h
    obtain ⟨cd, hcd, h⟩ := obind_some h
    obtain ⟨cds', hcds, h⟩ := obind_some h
    cases h
    obtain ⟨ok, hn, ht⟩ := checkCtor_sound hr hcd
    obtain ⟨ih1, ih2⟩ := ih cds' hcds
    constructor
    · cases c with
      | mk cn cty =>
        show List.cons (cd.name, cd.type) (List.map BlockD.ctorInput cds') = List.cons (cn, cty) cs
        rw [hn, ht, ih1]
    · intro k c' hk
      cases k with
      | zero => cases hk; exact ok
      | succ k => exact ih2 k c' hk

theorem buildTypes_sound (hr : Sound env U r) {n : Nat} {params : List Expr} {sh : Shape} :
    (ps : List (Prod IndType (List Expr))) → (tds : List TypeD) → buildTypes r n U params sh ps = .some tds →
    List.map BlockD.typeInput tds = List.map Prod.fst ps ∧
    List.map (fun (t : TypeD) => List.length t.indices) tds =
      List.map (fun (p : Prod IndType (List Expr)) => List.length p.2) ps ∧
    ∀ (j : Nat) (t : TypeD), List.get? tds j = .some t → ∃ p, List.get? ps j = .some p ∧ t.type = p.1.type ∧
      t.indices = p.2 ∧
      ∀ (k : Nat) (c : CtorD), List.get? t.ctors k = .some c → CtorOK env U params sh t.name (List.length t.indices) c := by
  intro ps
  induction ps with
  | nil => intro tds h; cases h; exact ⟨rfl, rfl, fun j t hj => by cases hj⟩
  | cons p ps ih =>
    intro tds h
    unfold buildTypes at h
    obtain ⟨cs, hcs, h⟩ := obind_some h
    obtain ⟨rest, hrest, h⟩ := obind_some h
    cases h
    obtain ⟨c1, c2⟩ := checkCtors_sound hr _ cs hcs
    obtain ⟨ih1, ih2, ih3⟩ := ih rest hrest
    refine ⟨?_, ?_, ?_⟩
    · cases p with
      | mk it idx =>
        cases it with
        | mk nm ty ctors rn =>
          show List.cons (IndType.mk nm ty (List.map BlockD.ctorInput cs) rn) (List.map BlockD.typeInput rest) =
            List.cons (IndType.mk nm ty ctors rn) (List.map Prod.fst ps)
          rw [c1, ih1]
    · show List.cons (List.length p.2) (List.map (fun (t : TypeD) => List.length t.indices) rest) =
        List.cons (List.length p.2) (List.map (fun (p : Prod IndType (List Expr)) => List.length p.2) ps)
      rw [ih2]
    · intro j t hj
      cases j with
      | zero => cases hj; exact ⟨p, rfl, rfl, rfl, c2⟩
      | succ j => exact ih3 j t hj

end

/-! ## Blocks, quotients and replay -/

theorem checkGen_sound {n : Nat} {env' : Env} {L : Nat} {b : BlockD} (h : checkGen n env' L b = true) :
    GenOK env' L b := by
  unfold checkGen at h
  obtain ⟨h1, h2⟩ := band_true h
  have hr := fns_sound env' (BlockD.recL b L) n
  constructor
  · intro dj t hdj
    obtain ⟨s, hs⟩ := isSome_eq (allIdx0_nth h1 dj t hdj)
    exact ⟨s, hr.inferSort hs⟩
  · intro q dj c t hq ht
    obtain ⟨t', ht', h3⟩ := obool_true (allIdx0_nth h2 q (dj, c) hq)
    have htt : t' = t := by
      have e : List.get? b.types dj = .some t' := ht'
      rw [ht] at e
      exact Eq.symm (some_inj e)
    rw [htt] at h3
    obtain ⟨T, hT, h4⟩ := obool_true h3
    exact ⟨T, hr.infer hT, hr.check h4⟩

theorem checkBlock_sound {n : Nat} {env : Env} {L np : Nat} {ts : List IndType} {b : BlockD}
    (h : checkBlock n env L np ts = .some b) : IndOK env L np ts b := by
  unfold checkBlock at h
  obtain ⟨t0, ht0, h⟩ := obind_some h
  obtain ⟨p0, hp0, h⟩ := obind_some h
  obtain ⟨g0, h⟩ := oguard_some h
  obtain ⟨pairs, hpairs, h⟩ := obind_some h
  obtain ⟨tds, htds, h⟩ := obind_some h
  obtain ⟨g, h⟩ := oguard_some h
  cases h
  obtain ⟨gf, gg⟩ := band_true g
  obtain ⟨hmap1, hall1⟩ := checkTypeShapes_sound (fns_sound env L n) ts pairs hpairs
  obtain ⟨hm1, hm2, hall2⟩ := buildTypes_sound (fns_sound (BlockD.axEnv ts L env) L n) pairs tds htds
  have hnames : List.map TypeD.name tds = List.map IndType.name ts := by
    rw [← hmap1, ← hm1, map_map]
    rfl
  have hshape : BlockD.shape (BlockD.mk (ltake np p0.1) p0.2 tds) =
      Shape.mk (List.map IndType.name ts)
        (List.map (fun (p : Prod IndType (List Expr)) => List.length p.2) pairs) p0.2 := by
    show Shape.mk (List.map TypeD.name tds) (List.map (fun (t : TypeD) => List.length t.indices) tds) p0.2 = _
    rw [hnames, hm2]
  refine ⟨?_, ?_, ?_, gf, ?_, checkGen_sound gg⟩
  · show List.map BlockD.typeInput tds = ts
    rw [hm1, hmap1]
  · show 0 < List.length tds
    have e : List.length (List.map BlockD.typeInput tds) = List.length ts := by rw [hm1, hmap1]
    rw [List.length_map] at e
    cases ts with
    | nil => cases ht0
    | cons _ _ => rw [e]; show 0 < _ + 1; omega
  · exact length_ltake np p0.1 (Nat.le_of_ble_eq_true _ _ g0)
  · intro j t hj
    obtain ⟨p, hp, hty, hidx, hctors⟩ := hall2 j t hj
    obtain ⟨⟨s, hs⟩, hsh⟩ := hall1 j p hp
    refine ⟨⟨s, ?_⟩, ?_, ?_⟩
    · rw [hty]; exact hs
    · show IsDefEq env L .nil t.type (Expr.pis (ltake np p0.1 ++ t.indices) (.sort p0.2))
      rw [hty, hidx]
      exact hsh
    · intro k c hk
      rw [hshape]
      exact hctors k c hk

theorem checkInd_sound {n : Nat} {env env' : Env} {L np : Nat} {ts : List IndType}
    (h : checkInd n env L np ts = .some env') : DeclOK env (.ind L np ts) env' := by
  unfold checkInd at h
  obtain ⟨b, hb, h⟩ := obind_some h
  cases h
  exact DeclOK.ind (checkBlock_sound hb)

/-! ## Nested blocks -/

theorem ctorsBeq_eq : (cs ds : List (Prod Nat Expr)) → ctorsBeq cs ds = true → cs = ds := by
  intro cs
  induction cs with
  | nil =>
    intro ds h
    cases ds with
    | nil => rfl
    | cons _ _ => cases h
  | cons c cs ih =>
    intro ds h
    cases ds with
    | nil => cases h
    | cons d ds =>
      obtain ⟨h12, h3⟩ := band_true h
      obtain ⟨h1, h2⟩ := band_true h12
      cases c with
      | mk c1 c2 =>
        cases d with
        | mk d1 d2 =>
          have e1 : c1 = d1 := Nat.eq_of_beq_eq_true c1 d1 h1
          have e2 : c2 = d2 := Expr.beq_eq c2 d2 h2
          rw [e1, e2, ih ds h3]

theorem indTypesBeq_eq : (ts us : List IndType) → indTypesBeq ts us = true → ts = us := by
  intro ts
  induction ts with
  | nil =>
    intro us h
    cases us with
    | nil => rfl
    | cons _ _ => cases h
  | cons t ts ih =>
    intro us h
    cases us with
    | nil => cases h
    | cons u us =>
      obtain ⟨h1234, h5⟩ := band_true h
      obtain ⟨h123, h4⟩ := band_true h1234
      obtain ⟨h12, h3⟩ := band_true h123
      obtain ⟨h1, h2⟩ := band_true h12
      cases t with
      | mk tn tt tc tr =>
        cases u with
        | mk un ut uc ur =>
          have e1 : tn = un := Nat.eq_of_beq_eq_true tn un h1
          have e2 : tt = ut := Expr.beq_eq tt ut h2
          have e3 : tc = uc := ctorsBeq_eq tc uc h3
          have e4 : tr = ur := Nat.eq_of_beq_eq_true tr ur h4
          rw [e1, e2, e3, e4, ih us h5]

theorem checkLineCtors_sound {env : Env} {U : Nat} {r : Fns} (hr : Sound env U r) :
    (ts : List IndType) → checkLineCtors r ts = true →
    ∀ (j k : Nat) (t : IndType) (c : Prod Nat Expr), List.get? ts j = .some t →
      List.get? t.ctors k = .some c → ∃ s, HasType env U .nil c.2 (.sort s) := by
  intro ts
  induction ts with
  | nil => intro _ j k t c hj; cases hj
  | cons t ts ih =>
    intro h j k t' c hj hk
    unfold checkLineCtors at h
    obtain ⟨h1, h2⟩ := band_true h
    cases j with
    | zero =>
      cases hj
      obtain ⟨s, hs⟩ := isSome_eq (lall_nth _ h1 k c hk)
      exact ⟨s, hr.inferSort hs⟩
    | succ j => exact ih h2 j k t' c hj hk

theorem checkNestedGen_sound {n : Nat} {env' : Env} {L : Nat} {R : Restorer} {ts : List IndType} {E : Elim}
    {b : BlockD} (h : checkNestedGen n env' L R ts E b = true) : NestedGenOK env' L R ts E b := by
  unfold checkNestedGen at h
  obtain ⟨h123, h4⟩ := band_true h
  obtain ⟨h12, h3⟩ := band_true h123
  obtain ⟨h1, h2⟩ := band_true h12
  have hr := fns_sound env' (BlockD.recL b L) n
  constructor
  · intro dj t hdj
    obtain ⟨s, hs⟩ := isSome_eq (allIdx0_nth h1 dj t hdj)
    exact ⟨s, hr.inferSort hs⟩
  · intro q dj c t hq ht
    obtain ⟨t', ht', h5⟩ := obool_true (allIdx0_nth h2 q (dj, c) hq)
    have htt : t' = t := by
      have e : List.get? b.types dj = .some t' := ht'
      rw [ht] at e
      exact Eq.symm (some_inj e)
    rw [htt] at h5
    obtain ⟨T, hT, h6⟩ := obool_true h5
    exact ⟨T, hr.infer hT, hr.check h6⟩
  · exact checkLineCtors_sound (fns_sound env' L n) ts h3
  · intro k a hk
    obtain ⟨T, hT⟩ := isSome_eq (allIdx0_nth h4 k a hk)
    exact ⟨T, (fns_sound env' L n).infer hT⟩

theorem checkNested_sound {n : Nat} {env env' : Env} {L np : Nat} {ts : List IndType} {rs : List Nat}
    (h : checkNested n env L np ts rs = .some env') : DeclOK env (.nind L np ts rs) env' := by
  unfold checkNested at h
  cases he : elimNested env L np ts with
  | none => rw [he] at h; cases h
  | some E =>
    rw [he] at h
    try dsimp only at h
    cases ha : E.aux with
    | nil =>
      rw [ha] at h
      try dsimp only at h
      unfold checkInd at h
      obtain ⟨b, hb, h⟩ := obind_some h
      cases h
      exact DeclOK.nindMutual he ha (checkBlock_sound hb)
    | cons a as =>
      rw [ha] at h
      try dsimp only at h
      obtain ⟨g, h⟩ := oguard_some h
      obtain ⟨b, hb, h⟩ := obind_some h
      obtain ⟨g', h⟩ := oguard_some h
      cases h
      obtain ⟨g12, g3⟩ := band_true g
      obtain ⟨g1, g2⟩ := band_true g12
      obtain ⟨g'123, g'4⟩ := band_true g'
      obtain ⟨g'12, g'3⟩ := band_true g'123
      obtain ⟨g'1, g'2⟩ := band_true g'12
      have hlen : 0 < List.length E.aux := by rw [ha]; show 0 < _ + 1; omega
      exact DeclOK.nind ⟨he, hlen, (by rw [ha]; exact Nat.le_of_ble_eq_true _ _ g1), g2,
        checkLineCtors_sound (fns_sound (BlockD.axEnv ts L env) L n) ts g3, checkBlock_sound hb,
        indTypesBeq_eq _ _ g'1, g'2, g'3, checkNestedGen_sound g'4⟩

theorem checkQuot_sound {n : Nat} {env env' : Env} (h : checkQuot n env = .some env') : DeclOK env .quot env' := by
  unfold checkQuot at h
  obtain ⟨g, h⟩ := oguard_some h
  cases h
  obtain ⟨g12, g3⟩ := band_true g
  obtain ⟨g1, g2⟩ := band_true g12
  refine DeclOK.quot ⟨g1, g2, ?_⟩
  intro k c ci hk
  obtain ⟨s, hs⟩ := isSome_eq (allIdx0_nth g3 k (c, ci) hk)
  exact ⟨s, (fns_sound _ ci.lparams n).inferSort hs⟩

theorem checkDecl_sound {n : Nat} {env env' : Env} {d : Decl} (h : checkDecl n env d = .some env') :
    DeclOK env d env' := by
  cases d with
  | ax c U T =>
    unfold checkDecl at h
    rw [Env.findC_eq] at h
    obtain ⟨g, h⟩ := oguard_some h
    cases h
    obtain ⟨h1, h2⟩ := band_true g
    obtain ⟨u, hu⟩ := isSome_eq h2
    exact DeclOK.ax (isNone_eq h1) ((fns_sound env U n).inferSort hu)
  | defn c U T v =>
    unfold checkDecl at h
    rw [Env.findC_eq] at h
    obtain ⟨g, h⟩ := oguard_some h
    cases h
    obtain ⟨h12, h3⟩ := band_true g
    obtain ⟨h1, h2⟩ := band_true h12
    obtain ⟨u, hu⟩ := isSome_eq h2
    exact DeclOK.defn (isNone_eq h1) ((fns_sound env U n).inferSort hu) ((fns_sound env U n).check h3)
  | thm c U T v =>
    unfold checkDecl at h
    rw [Env.findC_eq] at h
    obtain ⟨g, h⟩ := oguard_some h
    cases h
    obtain ⟨h12, h3⟩ := band_true g
    obtain ⟨h1, h2⟩ := band_true h12
    obtain ⟨l, hl, hz⟩ := obool_true h2
    have hT : HasType env U .nil T (.sort .zero) :=
      HasType.conv ((fns_sound env U n).inferSort hl) (IsDefEq.sort (Level.equiv_zero hz))
    exact DeclOK.thm (isNone_eq h1) hT ((fns_sound env U n).check h3)
  | opq c U T v =>
    unfold checkDecl at h
    rw [Env.findC_eq] at h
    obtain ⟨g, h⟩ := oguard_some h
    cases h
    obtain ⟨h12, h3⟩ := band_true g
    obtain ⟨h1, h2⟩ := band_true h12
    obtain ⟨u, hu⟩ := isSome_eq h2
    exact DeclOK.opq (isNone_eq h1) ((fns_sound env U n).inferSort hu) ((fns_sound env U n).check h3)
  | ind L np ts =>
    unfold checkDecl at h
    exact checkInd_sound h
  | nind L np ts rs =>
    unfold checkDecl at h
    exact checkNested_sound h
  | quot =>
    unfold checkDecl at h
    exact checkQuot_sound h

/-- **Soundness of the reference checker.** If it accepts a list of
declarations from `env`, building `env'`, then replaying them from `env`
is valid in the type theory and builds `env'`. -/
theorem checkDecls_sound (n : Nat) : (env : Env) → (ds : List Decl) → (env' : Env) →
    checkDecls n env ds = .some env' → Replays env ds env' := by
  intro env ds
  induction ds generalizing env with
  | nil => intro env' h; cases h; exact Replays.nil
  | cons d ds ih =>
    intro env' h
    unfold checkDecls at h
    obtain ⟨env1, h1, h2⟩ := obind_some h
    exact Replays.cons (checkDecl_sound h1) (ih env1 env' h2)

/-- The form the corpus uses: once `accepts` is decided, the declarations
replay to the environment the checker built. -/
theorem checkDecls_valid {n : Nat} {env : Env} {ds : List Decl} (h : accepts n env ds = true) :
    Replays env ds (Option.getD (checkDecls n env ds) .nil) := by
  obtain ⟨env', he⟩ := isSome_eq h
  have := checkDecls_sound n env ds env' he
  rw [he]
  exact this

/-- One step of `firstReject`: if it finds no rejection past a
declaration, that declaration checks and the rest find none either. -/
theorem firstReject_cons {n : Nat} {env : Env} {d : Decl} {ds : List Decl} {i : Nat} :
    (o : Option Env) → checkDecl n env d = o → firstReject n env (.cons d ds) i = .none →
    ∃ env1, checkDecl n env d = .some env1 ∧ firstReject n env1 ds (i + 1) = .none := by
  intro o hd h
  unfold firstReject at h
  rw [hd] at h
  rw [hd]
  cases o with
  | none => cases h
  | some e => exact ⟨e, rfl, h⟩

/-- What `basalt-refcheck` runs: `firstReject` finding no rejection means
`checkDecls` accepts, so `checkDecls_sound` applies. -/
theorem firstReject_none (n : Nat) : (env : Env) → (ds : List Decl) → (i : Nat) →
    firstReject n env ds i = .none → ∃ env', checkDecls n env ds = .some env' := by
  intro env ds
  induction ds generalizing env with
  | nil => intro i _; exact ⟨env, rfl⟩
  | cons d ds ih =>
    intro i h
    obtain ⟨env1, h1, h2⟩ := firstReject_cons (checkDecl n env d) rfl h
    obtain ⟨env', he⟩ := ih env1 (i + 1) h2
    unfold checkDecls
    rw [h1]
    exact ⟨env', he⟩

/-- The extracted checker's verdict: no rejection means the declarations
replay validly from `env`. -/
theorem firstReject_sound {n : Nat} {env : Env} {ds : List Decl} {i : Nat}
    (h : firstReject n env ds i = .none) : ∃ env', Replays env ds env' := by
  obtain ⟨env', he⟩ := firstReject_none n env ds i h
  exact ⟨env', checkDecls_sound n env ds env' he⟩

/-- A declaration that checks adds what `assumeDecl` adds. -/
theorem assumeDecl_eq {n : Nat} {env env1 env2 : Env} {d : Decl} (h : checkDecl n env d = .some env1)
    (ha : assumeDecl env d = .some env2) : env2 = env1 := by
  cases d with
  | defn c U T v => obtain ⟨_, h⟩ := oguard_some h; cases h; cases ha; rfl
  | thm c U T v => obtain ⟨_, h⟩ := oguard_some h; cases h; cases ha; rfl
  | opq c U T v => obtain ⟨_, h⟩ := oguard_some h; cases h; cases ha; rfl
  | _ => cases ha

theorem checkOrAssume_eq {b : Bool} {n : Nat} {env env1 : Env} {d : Decl} (h : checkDecl n env d = .some env1) :
    checkOrAssume b n env d = .some env1 := by
  unfold checkOrAssume
  cases b with
  | true => exact h
  | false =>
    show (match assumeDecl env d with
      | Option.some env' => Option.some env'
      | Option.none => checkDecl n env d) = _
    cases ha : assumeDecl env d with
    | none => exact h
    | some e => exact congrArg Option.some (assumeDecl_eq h ha)

theorem firstRejectPart_cons {n m k : Nat} {env : Env} {d : Decl} {ds : List Decl} {i : Nat} :
    (o : Option Env) → checkOrAssume (Nat.beq (Nat.mod i m) k) n env d = o → firstRejectPart n m k env (.cons d ds) i = .none →
    ∃ env1, o = .some env1 ∧ firstRejectPart n m k env1 ds (i + 1) = .none := by
  intro o hd h
  unfold firstRejectPart at h
  rw [hd] at h
  cases o with
  | none => cases h
  | some e => exact ⟨e, rfl, h⟩

/-- If none of the `m` parts rejects, the whole file is accepted. -/
theorem firstRejectPart_all {n m : Nat} (hm : 0 < m) : (env : Env) → (ds : List Decl) → (i : Nat) →
    (∀ k, k < m → firstRejectPart n m k env ds i = .none) → ∃ env', checkDecls n env ds = .some env' := by
  intro env ds
  induction ds generalizing env with
  | nil => intro i _; exact ⟨env, rfl⟩
  | cons d ds ih =>
    intro i h
    obtain ⟨env1, h1, _⟩ := firstRejectPart_cons _ rfl (h (Nat.mod i m) (Nat.mod_lt i hm))
    have hc : checkDecl n env d = .some env1 := by
      rw [Nat.beq_refl' (Nat.mod i m)] at h1
      exact h1
    obtain ⟨env', he⟩ := ih env1 (i + 1) (fun k hk => by
      obtain ⟨env2, h2, h3⟩ := firstRejectPart_cons _ rfl (h k hk)
      rw [checkOrAssume_eq hc] at h2
      cases h2
      exact h3)
    unfold checkDecls
    rw [hc]
    exact ⟨env', he⟩

/-- What the nightly check of a large export relies on. -/
theorem firstRejectPart_sound {n m : Nat} (hm : 0 < m) {env : Env} {ds : List Decl} {i : Nat}
    (h : ∀ k, k < m → firstRejectPart n m k env ds i = .none) : ∃ env', Replays env ds env' := by
  obtain ⟨env', he⟩ := firstRejectPart_all hm env ds i h
  exact ⟨env', checkDecls_sound n env ds env' he⟩

end Selfcheck

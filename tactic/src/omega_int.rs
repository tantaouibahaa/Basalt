//! `omega` on `Int`: a preprocessing step that turns linear `Int` facts
//! into `Nat` facts for the Fourier–Motzkin core in [`crate::omega`].
//!
//! Every integer is a difference of naturals, `x = Int.subNatNat (Int.toNat
//! x) (Int.negPart x)` (`Int.eq_subNatNat`, proved in `stdlib/Int.lean`),
//! and `+`, `-`, negation, `*`, numerals, `≤`, `<` and `=` on differences
//! are `Nat` statements (`Int.subNatNat_add`, `Int.subNatNat_le_iff`, ...).
//! So:
//! 1. the hypotheses that mention `Int` are reverted into the goal;
//! 2. every `Int` *atom* of a relation (a maximal subterm that is not built
//!    from `+`, `-`, `*`, unary `-`, numerals, `Int.ofNat`, `Int.negSucc`,
//!    `Int.subNatNat`) is rewritten to `subNatNat (toNat a) (negPart a)`;
//! 3. `simp only` with the difference lemmas turns every `Int` relation
//!    into a `Nat` relation whose atoms are `Int.toNat a`, `Int.negPart a`
//!    and the `Nat` arguments of `Int.ofNat` (so `↑n` and `n` share an
//!    atom);
//! 4. the `Nat` procedure runs on the result.
//!
//! `a / k` and `a % k` for a numeral `k > 0` first get the facts
//! `a % k + k * (a / k) = a ∧ 0 ≤ a % k ∧ a % k < k`
//! (`Int.emod_ediv_facts`) and are atoms afterwards.
//!
//! The translation is equivalence-preserving for linear problems (the two
//! `Nat` atoms of an `Int` atom are unconstrained, which is fine: every
//! pair denotes some integer), so the procedure is as complete on `Int`
//! as on `Nat`. The integer core treats such a pair as one unbounded
//! integer variable.
//! Everything is proved by the rewriting lemmas; nothing is trusted.

use crate::simp::{SimpCfg, push_lemma};
use crate::tacm::{TacM, c0};
use elab::EResult;
use kernel::expr::MVarId;
use kernel::{Expr, ExprKind, Level, Name};

/// The rewriting lemmas of step 3.
const LEMMAS: &[&str] = &[
    "Int.subNatNat_add",
    "Int.subNatNat_sub",
    "Int.neg_subNatNat",
    "Int.subNatNat_mul",
    "Int.ofNat_eq_subNatNat",
    "Int.lit_eq_subNatNat",
    "Int.negSucc_eq_subNatNat",
    "Int.subNatNat_le_iff",
    "Int.subNatNat_lt_iff",
    "Int.subNatNat_eq_iff",
    "ne_eq",
];

fn size(e: &Expr) -> usize {
    let mut n = 0;
    e.for_each(&mut |_, _| {
        n += 1;
        true
    });
    n
}

fn is_int(e: &Expr) -> bool {
    e.is_const_named(&Name::from("Int"))
}

fn mentions_int(e: &Expr) -> bool {
    let mut found = false;
    e.for_each(&mut |x, _| {
        if found {
            return false;
        }
        if is_int(x) {
            found = true;
        }
        true
    });
    found
}

/// The `Int` atoms of `e`: the operands of `Int` relations, below the
/// arithmetic operations.
fn collect(e: &Expr, out: &mut Vec<Expr>) {
    let (f, args) = e.get_app_fn_args();
    if let Some((n, _)) = f.as_const() {
        let n = n.to_string();
        let rel = match (n.as_str(), args.len()) {
            ("Eq" | "Ne", 3) => is_int(&args[0]),
            ("LE.le" | "LT.lt", 4) => is_int(&args[0]),
            _ => false,
        };
        if rel {
            let k = args.len();
            atoms(&args[k - 2], out);
            atoms(&args[k - 1], out);
            return;
        }
    }
    match e.kind() {
        ExprKind::App(a, b) => {
            collect(a, out);
            collect(b, out);
        }
        ExprKind::Pi(_, _, d, b) => {
            collect(d, out);
            collect(b, out);
        }
        _ => {}
    }
}

/// The `Int` subterms `a / k` and `a % k` with a numeral `k > 0`, as
/// `(a, k as written, k)`.
fn divmods(e: &Expr, out: &mut Vec<(Expr, Expr, num_bigint::BigUint)>) {
    e.for_each(&mut |x, _| {
        if x.has_loose_bvars() {
            return true;
        }
        let (f, args) = x.get_app_fn_args();
        if (f.is_const_named(&Name::from_dotted("HDiv.hDiv")) || f.is_const_named(&Name::from_dotted("HMod.hMod")))
            && args.len() == 6
            && is_int(&args[0])
        {
            let (k, kargs) = args[5].get_app_fn_args();
            if k.is_const_named(&Name::from_dotted("OfNat.ofNat"))
                && kargs.len() == 3
                && let Some(n) = crate::linnorm::nat_lit_value(&kargs[1])
                && !num_traits::Zero::is_zero(&n)
                && !out.iter().any(|(a, kk, _)| *a == args[4] && *kk == args[5])
            {
                out.push((args[4].clone(), args[5].clone(), n));
            }
        }
        true
    });
}

fn atoms(e: &Expr, out: &mut Vec<Expr>) {
    if e.has_loose_bvars() {
        return;
    }
    let (f, args) = e.get_app_fn_args();
    if let Some((n, _)) = f.as_const() {
        match (n.to_string().as_str(), args.len()) {
            ("HAdd.hAdd" | "HSub.hSub" | "HMul.hMul", 6) if is_int(&args[0]) && is_int(&args[1]) => {
                atoms(&args[4], out);
                atoms(&args[5], out);
                return;
            }
            ("Neg.neg", 3) if is_int(&args[0]) => {
                atoms(&args[2], out);
                return;
            }
            ("OfNat.ofNat", 3) if is_int(&args[0]) => return,
            ("Int.ofNat" | "Int.negSucc", 1) | ("Int.subNatNat", 2) => return,
            _ => {}
        }
    }
    if !out.contains(e) {
        out.push(e.clone());
    }
}

impl<'e, 'a> TacM<'e, 'a> {
    /// Translate the `Int` facts of `g` into `Nat` facts (see the module
    /// documentation). Returns `g` unchanged if nothing mentions `Int` or
    /// the `Int` library is not loaded, and `None` if `simp` closed the goal.
    pub fn omega_int_preprocess(&mut self, g: MVarId) -> EResult<Option<MVarId>> {
        if LEMMAS.iter().any(|c| !self.has_const(c)) || !self.has_const("Int.eq_subNatNat") {
            return Ok(Some(g));
        }
        let target = self.goal_type(g)?;
        let target = self.instantiate(&target);
        let mut props = Vec::new();
        for d in self.hyps(g)? {
            if d.is_let() {
                continue;
            }
            let ty = self.instantiate(&d.ty);
            if self.in_goal(g, |tm| Ok(tm.is_prop(&ty)))? {
                props.push((d.fvar, ty));
            }
        }
        if !mentions_int(&target) && !props.iter().any(|(_, ty)| mentions_int(ty)) {
            return Ok(Some(g));
        }
        // `a / k` and `a % k` for a numeral `k > 0`: add
        // `a % k + k * (a / k) = a ∧ 0 ≤ a % k ∧ a % k < k`
        // (`Int.emod_ediv_facts`); both become atoms below.
        let mut g = g;
        if self.has_const("Int.emod_ediv_facts") {
            let mut dm: Vec<(Expr, Expr, num_bigint::BigUint)> = Vec::new();
            divmods(&target, &mut dm);
            for (_, ty) in &props {
                divmods(ty, &mut dm);
            }
            for (a, kk, k) in dm {
                let kn = Expr::nat_lit(k.clone());
                let tt = Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![Level::one()]), [c0("Bool"), c0("Bool.true")]);
                let pos = Expr::apps(c0("Nat.le_of_ble_eq_true"), [Expr::nat_lit(num_bigint::BigUint::from(1u32)), kn.clone(), tt]);
                let pf = Expr::apps(c0("Int.emod_ediv_facts"), [a, kn.clone(), pos]);
                let ty = self.in_goal(g, |tm| tm.infer(&pf))?;
                let ofk = Expr::app(c0("Int.ofNat"), kn);
                let ty = ty.replace(&mut |e, _| (*e == ofk).then(|| kk.clone()));
                let (_, ng) = self.assert_hyp(g, Name::from("h✝"), ty, pf)?;
                g = ng;
            }
        }
        let mut props = Vec::new();
        for d in self.hyps(g)? {
            if d.is_let() {
                continue;
            }
            let ty = self.instantiate(&d.ty);
            if self.in_goal(g, |tm| Ok(tm.is_prop(&ty)))? {
                props.push((d.fvar, ty));
            }
        }
        // Revert the `Int` facts, and every fact mentioning one of their
        // atoms (rewriting an atom must happen everywhere it occurs).
        let mut found = Vec::new();
        collect(&target, &mut found);
        for (_, ty) in &props {
            collect(ty, &mut found);
        }
        let mentions_atom = |ty: &Expr| {
            let mut hit = false;
            ty.for_each(&mut |x, _| {
                if !hit && found.contains(x) {
                    hit = true;
                }
                !hit
            });
            hit
        };
        let xs: Vec<_> = props.iter().filter(|(_, ty)| mentions_int(ty) || mentions_atom(ty)).map(|(x, _)| *x).collect();
        let (_, ng) = self.revert(g, &xs)?;
        g = ng;
        let target = self.goal_type(g)?;
        let target = self.instantiate(&target);
        let mut found = Vec::new();
        collect(&target, &mut found);
        // Compound atoms first, so that rewriting a variable does not hide
        // a compound atom containing it.
        found.sort_by_key(|a| (a.as_fvar().is_some(), std::cmp::Reverse(size(a))));
        for a in found {
            let s = self.save();
            let rule = Expr::app(c0("Int.eq_subNatNat"), a);
            match self.rewrite_target(g, &rule, false) {
                Ok((ng, extra)) if extra.is_empty() => g = ng,
                _ => self.restore(&s),
            }
        }
        let mut cfg = SimpCfg { builtins: true, ..Default::default() };
        for c in LEMMAS {
            let n = Name::from_dotted(c);
            let proof = self.in_goal(g, |tm| tm.mk_const(&n))?;
            let ty = self.in_goal(g, |tm| tm.infer(&proof))?;
            push_lemma(&mut cfg, Some(n), proof, ty, false, c.to_string());
        }
        let (ng, _) = self.simp_target(g, &cfg)?;
        Ok(ng)
    }
}

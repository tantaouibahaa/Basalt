//! Universe level unification (Lean's `isLevelDefEq`).
//!
//! - Instantiate assigned level metavariables; if neither side has a
//!   metavariable left, decide with the kernel's complete `is_equiv`.
//! - `succ a =?= succ b` ⇒ `a =?= b`.
//! - `?u =?= l` with `?u` assignable and not occurring in `l` ⇒ `?u := l`.
//!   `?u =?= max ?u l` (and permutations of the `max`) ⇒ `?u := max ?w l`.
//! - `0 =?= max a b` ⇒ `0 =?= a ∧ 0 =?= b`; `0 =?= imax a b` ⇒ `0 =?= b`;
//!   `succ a =?= l` ⇒ `a =?= l - 1` when `l` can be decremented (a
//!   metavariable `?v` is decremented by `?v := succ ?w`).
//! - If both sides are already equivalent with metavariables read as
//!   opaque parameters, they are equal for every assignment: `true`.
//! - Otherwise, if some assignable metavariable occurs, the constraint is
//!   postponed (answer `true`) and re-examined by `synthesize_postponed`;
//!   with no assignable metavariable it fails.
//!
//! Final-pass approximation (only in `synthesize_postponed(true)`): both
//! sides are flattened into `max` components, components occurring on both
//! sides are dropped, and if one side is reduced to a single assignable
//! metavariable it is assigned the other side. This yields *a* solution,
//! not necessarily the most general one (`max a ?u = max a b` also holds
//! with `?u := 0` if `a ≥ b`), which is why it is only used at the end.

use crate::error::MetaResult;
use crate::mctx::PostponedLevelEq;
use crate::meta::Meta;
use crate::util::level_occurs;
use kernel::Level;
use kernel::level::{LMVarId, LevelKind};

impl<'a> Meta<'a> {
    /// Unify two levels. Assignments are rolled back on failure.
    pub fn is_level_def_eq(&mut self, a: &Level, b: &Level) -> MetaResult<bool> {
        let cp = self.mctx.save();
        let r = self.level_def_eq_core(a, b);
        if !r {
            self.mctx.restore(cp);
        }
        Ok(r)
    }

    pub fn is_levels_def_eq(&mut self, a: &[Level], b: &[Level]) -> MetaResult<bool> {
        if a.len() != b.len() {
            return Ok(false);
        }
        let cp = self.mctx.save();
        for (x, y) in a.iter().zip(b) {
            if !self.level_def_eq_core(x, y) {
                self.mctx.restore(cp);
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn level_def_eq_core(&mut self, a: &Level, b: &Level) -> bool {
        let a = self.instantiate_level_mvars(a);
        let b = self.instantiate_level_mvars(b);
        if a == b {
            return true;
        }
        if !a.has_mvar() && !b.has_mvar() {
            return a.is_equiv(&b);
        }
        if let (LevelKind::Succ(x), LevelKind::Succ(y)) = (a.kind(), b.kind()) {
            return self.level_def_eq_core(x, y);
        }
        if let Some(r) = self.solve_level(&a, &b) {
            return r;
        }
        if let Some(r) = self.solve_level(&b, &a) {
            return r;
        }
        if a.is_equiv(&b) {
            return true;
        }
        if !self.mctx.has_assignable_level_mvar(&a) && !self.mctx.has_assignable_level_mvar(&b) {
            return false;
        }
        self.mctx.push_postponed_level(PostponedLevelEq { lhs: a, rhs: b });
        true
    }

    /// `None`: no rule applies.
    fn solve_level(&mut self, a: &Level, b: &Level) -> Option<bool> {
        match a.kind() {
            LevelKind::MVar(u) if self.mctx.is_level_assignable(*u) => {
                // ?u =?= ?u + k (k > 0) has no solution.
                if let (LevelKind::MVar(v), k) = (b.offset().0.kind(), b.offset().1)
                    && v == u
                    && k > 0
                {
                    return Some(false);
                }
                if !level_occurs(*u, b) {
                    self.mctx.assign_level(*u, b.clone());
                    return Some(true);
                }
                // ?u =?= max … ?u … rest  ⇒  ?u := max ?w rest
                let comps = max_components(b);
                let (selfs, rest): (Vec<Level>, Vec<Level>) =
                    comps.into_iter().partition(|c| matches!(c.kind(), LevelKind::MVar(v) if v == u));
                if !selfs.is_empty() && !rest.is_empty() && rest.iter().all(|c| !level_occurs(*u, c)) {
                    let w = self.mk_fresh_level_mvar();
                    let r = rest.iter().fold(w, |acc, c| Level::max(&acc, c));
                    self.mctx.assign_level(*u, r);
                    return Some(true);
                }
                None
            }
            LevelKind::Zero => match b.kind() {
                LevelKind::Max(x, y) => {
                    Some(self.level_def_eq_core(&Level::zero(), x) && self.level_def_eq_core(&Level::zero(), y))
                }
                LevelKind::IMax(_, y) => Some(self.level_def_eq_core(&Level::zero(), y)),
                LevelKind::Succ(_) => Some(false),
                _ => None,
            },
            LevelKind::Succ(x) => match b.kind() {
                LevelKind::Zero => Some(false),
                LevelKind::MVar(v) if level_occurs(*v, x) => None,
                LevelKind::Max(..) | LevelKind::MVar(_) => {
                    let b2 = self.dec_level(b)?;
                    Some(self.level_def_eq_core(x, &b2))
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// `l - 1` if `l` is certainly a successor; assignable metavariables
    /// `?v` are decremented by `?v := succ ?w`.
    fn dec_level(&mut self, l: &Level) -> Option<Level> {
        match l.kind() {
            LevelKind::Succ(x) => Some(x.clone()),
            LevelKind::Max(a, b) => {
                let a = self.dec_level(a)?;
                let b = self.dec_level(b)?;
                Some(Level::max(&a, &b))
            }
            LevelKind::MVar(u) if self.mctx.is_level_assignable(*u) => {
                let w = self.mk_fresh_level_mvar();
                self.mctx.assign_level(*u, w.succ());
                Some(w)
            }
            _ => None,
        }
    }

    /// Re-examine postponed level constraints until no progress. With
    /// `final_pass`, use the approximation described in the module docs for
    /// what remains. Returns the constraints that are still unsolved.
    pub(crate) fn process_postponed_levels(&mut self, final_pass: bool) -> Vec<PostponedLevelEq> {
        loop {
            let cs = self.mctx.take_postponed_levels();
            if cs.is_empty() {
                return cs;
            }
            let before = self.mctx.num_assigned();
            for c in &cs {
                if !matches!(self.is_level_def_eq(&c.lhs, &c.rhs), Ok(true)) {
                    // Contradiction: keep it so the caller reports it.
                    self.mctx.push_postponed_level(c.clone());
                }
            }
            let progress = self.mctx.num_assigned() != before;
            if progress {
                continue;
            }
            if !final_pass {
                return self.mctx.postponed_levels().to_vec();
            }
            // Final pass: approximate one constraint at a time.
            let cs = self.mctx.take_postponed_levels();
            let mut approximated = false;
            let mut rest = Vec::new();
            for c in cs {
                if !approximated && self.approx_level(&c.lhs, &c.rhs) {
                    approximated = true;
                } else {
                    rest.push(c);
                }
            }
            for c in rest {
                self.mctx.push_postponed_level(c);
            }
            if !approximated {
                return self.mctx.postponed_levels().to_vec();
            }
        }
    }

    fn approx_level(&mut self, a: &Level, b: &Level) -> bool {
        let a = self.instantiate_level_mvars(a);
        let b = self.instantiate_level_mvars(b);
        let ca = max_components(&a);
        let cb = max_components(&b);
        let ra: Vec<Level> = ca.iter().filter(|c| !cb.contains(c)).cloned().collect();
        let rb: Vec<Level> = cb.iter().filter(|c| !ca.contains(c)).cloned().collect();
        let mk = |v: &[Level]| v.iter().skip(1).fold(v.first().cloned().unwrap_or_else(Level::zero), |acc, c| Level::max(&acc, c));
        for (x, y) in [(&ra, &rb), (&rb, &ra)] {
            if let [single] = x.as_slice()
                && let LevelKind::MVar(u) = single.kind()
                && self.mctx.is_level_assignable(*u)
            {
                let v = mk(y);
                if !level_occurs(*u, &v) {
                    self.mctx.assign_level(*u, v);
                    return true;
                }
            }
        }
        false
    }

    /// Level metavariable ids of `l` that are unassigned.
    pub fn unassigned_level_mvars(&mut self, l: &Level) -> Vec<LMVarId> {
        let l = self.instantiate_level_mvars(l);
        let mut out = Vec::new();
        crate::util::collect_level_mvars_in(&l, &mut out);
        out
    }
}

/// The components of nested `max`es (with `succ` pushed through `max`).
fn max_components(l: &Level) -> Vec<Level> {
    fn go(l: &Level, k: u32, out: &mut Vec<Level>) {
        match l.kind() {
            LevelKind::Max(a, b) => {
                go(a, k, out);
                go(b, k, out);
            }
            LevelKind::Succ(a) if matches!(a.kind(), LevelKind::Max(..)) => go(a, k + 1, out),
            _ => {
                let mut c = l.clone();
                for _ in 0..k {
                    c = c.succ();
                }
                if !out.contains(&c) {
                    out.push(c);
                }
            }
        }
    }
    let mut out = Vec::new();
    go(l, 0, &mut out);
    out
}

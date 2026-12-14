//! Goal states per tactic, for editor tooling (the goal view).
//!
//! Recording is off unless a [`Recording`] is active on the current
//! thread. While it is, every tactic run by [`crate::Runner`] (including
//! tactics nested in combinators, and once more for the whole `by` block,
//! with [`TacticInfo::is_block`] set) records the pretty-printed goals
//! before and after it ran, and its error if it failed.
//!
//! A tactic can run many times (`repeat`, `<;>`, `all_goals`, failed
//! `first` alternatives); at most [`MAX_RUNS_PER_SPAN`] runs per span are
//! recorded.

use crate::tacm::TacM;
use elab::EResult;
use kernel::Expr;
use kernel::expr::MVarId;
use rustc_hash::FxHashMap;
use std::cell::RefCell;
use syntax::Span;

pub const MAX_RUNS_PER_SPAN: usize = 8;

/// A hypothesis line: `a b : T` or `x : T := v`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hyp {
    pub names: Vec<String>,
    pub ty: String,
    pub value: Option<String>,
}

/// A pretty-printed goal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Goal {
    /// The case tag (`case succ`), if any.
    pub tag: Option<String>,
    pub hyps: Vec<Hyp>,
    pub target: String,
}

impl Goal {
    /// Lean's rendering: `case t`, one line per hypothesis group, `⊢ target`.
    pub fn render(&self) -> String {
        let mut out = String::new();
        if let Some(t) = &self.tag {
            out.push_str(&format!("case {t}\n"));
        }
        for h in &self.hyps {
            out.push_str(&h.names.join(" "));
            out.push_str(" : ");
            out.push_str(&h.ty);
            if let Some(v) = &h.value {
                out.push_str(" := ");
                out.push_str(v);
            }
            out.push('\n');
        }
        out.push_str("⊢ ");
        out.push_str(&self.target);
        out
    }
}

/// Render a goal list (`no goals` when empty).
pub fn render_goals(gs: &[Goal]) -> String {
    if gs.is_empty() {
        return "no goals".to_string();
    }
    gs.iter().map(Goal::render).collect::<Vec<_>>().join("\n\n")
}

/// One run of a tactic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TacticInfo {
    pub span: Span,
    /// The tactic's keyword (`intro`, `simp`, …; `by` for a whole block).
    pub name: String,
    /// The record covers a whole `by` block.
    pub is_block: bool,
    pub before: Vec<Goal>,
    pub after: Vec<Goal>,
    pub error: Option<String>,
}

#[derive(Default)]
struct Recorder {
    infos: Vec<TacticInfo>,
    runs: FxHashMap<(u32, u32), usize>,
}

thread_local! {
    static RECORDER: RefCell<Option<Recorder>> = const { RefCell::new(None) };
}

/// An active recording on the current thread; stop it with
/// [`Recording::finish`] (dropping it discards what was recorded).
pub struct Recording {
    _private: (),
}

impl Recording {
    /// Start recording (replacing any recording already active).
    pub fn start() -> Recording {
        RECORDER.with(|r| *r.borrow_mut() = Some(Recorder::default()));
        Recording { _private: () }
    }

    /// Stop recording and return the runs, in the order they finished.
    pub fn finish(self) -> Vec<TacticInfo> {
        RECORDER.with(|r| r.borrow_mut().take()).map(|r| r.infos).unwrap_or_default()
    }
}

impl Drop for Recording {
    fn drop(&mut self) {
        RECORDER.with(|r| *r.borrow_mut() = None);
    }
}

/// Should a run of the tactic at `span` be recorded?
fn wanted(span: Span) -> bool {
    RECORDER.with(|r| match r.borrow().as_ref() {
        Some(rec) => rec.runs.get(&(span.start, span.end)).copied().unwrap_or(0) < MAX_RUNS_PER_SPAN,
        None => false,
    })
}

/// The goals before a tactic at `span` runs (`None` when not recording).
pub(crate) fn before(tm: &mut TacM<'_, '_>, span: Span) -> Option<Vec<Goal>> {
    if !wanted(span) {
        return None;
    }
    tm.prune();
    let gs = tm.goals.clone();
    Some(goals(tm, &gs))
}

/// Record a finished run, given what [`before`] returned.
pub(crate) fn after(
    tm: &mut TacM<'_, '_>,
    span: Span,
    name: String,
    is_block: bool,
    before: Vec<Goal>,
    r: &EResult<()>,
) {
    let gs = tm.goals.clone();
    let after = goals(tm, &gs);
    let error = r.as_ref().err().map(|e| e.msg.clone());
    RECORDER.with(|rec| {
        if let Some(rec) = rec.borrow_mut().as_mut() {
            *rec.runs.entry((span.start, span.end)).or_insert(0) += 1;
            rec.infos.push(TacticInfo { span, name, is_block, before, after, error });
        }
    });
}

fn goals(tm: &mut TacM<'_, '_>, gs: &[MVarId]) -> Vec<Goal> {
    gs.iter().filter_map(|g| goal(tm, *g)).collect()
}

fn goal(tm: &mut TacM<'_, '_>, g: MVarId) -> Option<Goal> {
    let lctx = tm.goal_lctx(g).ok()?;
    let tag = tm.goal_tag(g).filter(|t| !t.is_anon()).map(|t| t.to_string());
    let mut hyps: Vec<Hyp> = Vec::new();
    for d in lctx.decls() {
        if tm.is_aux(d.fvar) {
            continue;
        }
        let ty = tm.pp_in(&lctx, &d.ty);
        let value = d.value.as_ref().map(|v| tm.pp_in(&lctx, v));
        let name = d.name.to_string();
        match hyps.last_mut() {
            Some(h) if value.is_none() && h.value.is_none() && h.ty == ty => h.names.push(name),
            _ => hyps.push(Hyp { names: vec![name], ty, value }),
        }
    }
    let t = tm.goal_type(g).unwrap_or_else(|_| Expr::prop());
    let target = tm.pp_in(&lctx, &t);
    Some(Goal { tag, hyps, target })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn records_goals_per_tactic() {
        let src = "theorem t (p q : Prop) : p → p := by\n  intro h\n  exact h\n";
        let mut fe = crate::frontend();
        let rec = Recording::start();
        let msgs = fe.process_source(src);
        let infos = rec.finish();
        assert!(msgs.is_empty(), "{msgs:?}");
        let intro = infos.iter().find(|i| i.name == "intro").expect("intro");
        assert_eq!(intro.span.text(src), "intro h");
        assert_eq!(render_goals(&intro.before), "p q : Prop\n⊢ p → p");
        assert_eq!(render_goals(&intro.after), "p q : Prop\nh : p\n⊢ p");
        let exact = infos.iter().find(|i| i.name == "exact").expect("exact");
        assert_eq!(render_goals(&exact.after), "no goals");
        let block = infos.iter().find(|i| i.is_block).expect("block");
        assert_eq!(block.before, intro.before);
        assert!(block.error.is_none());
        assert!(!RECORDER.with(|r| r.borrow().is_some()));
    }

    #[test]
    fn records_errors() {
        let src = "theorem t (p : Prop) : p → p := by\n  exact p\n";
        let mut fe = crate::frontend();
        let rec = Recording::start();
        let msgs = fe.process_source(src);
        let infos = rec.finish();
        assert!(!msgs.is_empty());
        let exact = infos.iter().find(|i| i.name == "exact").expect("exact");
        assert!(exact.error.is_some());
    }
}

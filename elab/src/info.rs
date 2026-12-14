//! Information for editor tooling (hover, go-to-definition): which
//! identifier at which span resolved to which constant or local, and the
//! type of every binder and local reference.
//!
//! Recording is off unless a [`Recording`] is active on the current
//! thread, so the batch front end pays only a thread-local check per
//! identifier. While recording, the elaborator reports each resolved
//! identifier and each signature / `fun` binder; local types are printed
//! when the [`Elab`] that produced them is dropped, so the metavariables
//! solved later in the declaration are instantiated.
//!
//! Elaboration may backtrack (postponement, tactic combinators), so a span
//! can be reported more than once; consumers should prefer the last entry.

use crate::term::Elab;
use kernel::{Expr, Name};
use std::cell::RefCell;
use std::sync::Arc;
use syntax::Span;

use crate::lctx::LocalContext;

/// What an identifier or binder at a span refers to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InfoKind {
    /// A global constant (resolved through namespaces and `open`s).
    Const(Name),
    /// A local (binder, hypothesis, pattern variable) and its type.
    Local { name: String, ty: String },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TermInfo {
    pub span: Span,
    pub kind: InfoKind,
}

struct Pending {
    span: Span,
    expr: Expr,
    lctx: Arc<LocalContext>,
}

#[derive(Default)]
struct Recorder {
    pending: Vec<Pending>,
    done: Vec<TermInfo>,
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

    /// Stop recording and return the entries, in elaboration order.
    pub fn finish(self) -> Vec<TermInfo> {
        let rec = RECORDER.with(|r| r.borrow_mut().take());
        let Some(rec) = rec else { return Vec::new() };
        let mut out = rec.done;
        // Entries whose `Elab` was never dropped (should not happen): keep
        // what does not need the metavariable context.
        for p in rec.pending {
            if let Some((c, _)) = p.expr.as_const() {
                out.push(TermInfo { span: p.span, kind: InfoKind::Const(c.clone()) });
            }
        }
        out
    }
}

impl Drop for Recording {
    fn drop(&mut self) {
        RECORDER.with(|r| *r.borrow_mut() = None);
    }
}

/// Is a recording active on this thread?
pub fn is_recording() -> bool {
    RECORDER.with(|r| r.borrow().is_some())
}

/// Record that the syntax at `span` elaborated to `e` (a constant or a
/// local of the current local context).
pub(crate) fn record(el: &Elab<'_>, span: Span, e: &Expr) {
    if !is_recording() {
        return;
    }
    // Recursive references to the declaration being defined are locals
    // standing for constants.
    let e = match el.pending_consts.iter().rev().find(|(_, x)| x == e) {
        Some((n, _)) => Expr::cnst(n.clone(), Vec::<kernel::Level>::new()),
        None => e.clone(),
    };
    let lctx = el.meta.lctx_arc();
    RECORDER.with(|r| {
        if let Some(rec) = r.borrow_mut().as_mut() {
            rec.pending.push(Pending { span, expr: e, lctx });
        }
    });
}

/// Resolve the pending entries of `el` (called when it is dropped).
fn flush(el: &mut Elab<'_>) {
    let pending = RECORDER.with(|r| match r.borrow_mut().as_mut() {
        Some(rec) => std::mem::take(&mut rec.pending),
        None => Vec::new(),
    });
    if pending.is_empty() {
        return;
    }
    let mut done = Vec::with_capacity(pending.len());
    for p in pending {
        if let Some((c, _)) = p.expr.as_const() {
            done.push(TermInfo { span: p.span, kind: InfoKind::Const(c.clone()) });
            continue;
        }
        let (name, ty) = match p.expr.as_fvar().and_then(|x| p.lctx.get(x)) {
            Some(d) => (d.name.to_string(), Some(d.ty.clone())),
            None => {
                let saved = el.meta.lctx_arc();
                el.set_lctx(p.lctx.clone());
                let ty = el.meta.infer_type(&p.expr).ok();
                el.set_lctx(saved);
                (pp_in(el, &p.lctx, &p.expr), ty)
            }
        };
        let Some(ty) = ty else { continue };
        let ty = pp_in(el, &p.lctx, &ty);
        done.push(TermInfo { span: p.span, kind: InfoKind::Local { name, ty } });
    }
    RECORDER.with(|r| {
        if let Some(rec) = r.borrow_mut().as_mut() {
            rec.done.extend(done);
        }
    });
}

fn pp_in(el: &mut Elab<'_>, lctx: &LocalContext, e: &Expr) -> String {
    let e = el.meta.instantiate_mvars(e);
    crate::pp::Printer::new(el.env(), lctx, el.st).print(&e)
}

impl Drop for Elab<'_> {
    fn drop(&mut self) {
        if is_recording() {
            flush(self);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Frontend;

    #[test]
    fn records_constants_and_locals() {
        let src = "inductive N where\n  | z : N\n  | s : N → N\n\ndef f (n : N) : N := N.s n\n";
        let mut fe = Frontend::new();
        let rec = Recording::start();
        let msgs = fe.process_source(src);
        let infos = rec.finish();
        assert!(msgs.is_empty(), "{msgs:?}");
        let at = |needle: &str, nth: usize| {
            let off = src.match_indices(needle).nth(nth).expect("needle").0 as u32;
            infos.iter().rev().find(|i| i.span.start == off).map(|i| i.kind.clone())
        };
        assert_eq!(at("N.s", 0), Some(InfoKind::Const(Name::from_dotted("N.s"))));
        assert_eq!(at("n :", 0), Some(InfoKind::Local { name: "n".into(), ty: "N".into() }));
        assert_eq!(at("n\n", 0), Some(InfoKind::Local { name: "n".into(), ty: "N".into() }));
        assert!(!is_recording());
    }

    #[test]
    fn off_by_default() {
        let mut fe = Frontend::new();
        fe.process_source("def x : Type := Prop → Prop\n");
        assert!(!is_recording());
        let rec = Recording::start();
        drop(rec);
        assert!(!is_recording());
    }
}

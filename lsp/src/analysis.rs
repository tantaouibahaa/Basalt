//! Elaborating a document: diagnostics, hover entries, goal states and
//! declaration indexes, computed on the worker thread into plain data
//! ([`Analysis`]) that the main loop queries.
//!
//! The Prelude (`stdlib/Prelude.lean`) is elaborated once per path (and
//! again if the file changes on disk); each document is elaborated in a
//! fresh layer on top of the Prelude's frozen environment.

use crate::text::{LineMap, Position, path_to_uri};
use elab::info::InfoKind;
use kernel::{Environment, Name};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::SystemTime;
use syntax::{Command, CommandKind, DeclKind, Module, Span};
use tactic::info::Goal;

/// LSP diagnostic severities.
pub const ERROR: u32 = 1;
pub const WARNING: u32 = 2;
pub const INFORMATION: u32 = 3;

/// A document to elaborate.
#[derive(Clone, Debug)]
pub struct Job {
    pub uri: String,
    pub version: i64,
    pub text: String,
    /// The local path of the document, if it is a file.
    pub path: Option<PathBuf>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diag {
    pub span: Span,
    pub severity: u32,
    pub message: String,
}

/// Where a constant is defined.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Target {
    /// In the analysed document.
    Here(Span),
    /// In another file (the Prelude), as an LSP range.
    Other { uri: String, start: Position, end: Position },
}

/// What hovering over `span` shows.
#[derive(Clone, Debug)]
pub struct HoverEntry {
    pub span: Span,
    pub markdown: String,
    pub def: Option<Target>,
}

/// The merged runs of one tactic (or `by` block).
#[derive(Clone, Debug)]
pub struct TacticEntry {
    pub span: Span,
    pub name: String,
    pub is_block: bool,
    pub before: Vec<Goal>,
    pub after: Vec<Goal>,
    pub error: Option<String>,
}

/// A document symbol (LSP `DocumentSymbol`, with byte spans).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Symbol {
    pub name: String,
    pub detail: String,
    pub kind: u32,
    pub span: Span,
    pub selection: Span,
    pub children: Vec<Symbol>,
}

/// LSP `SymbolKind`s used here.
pub mod kind {
    pub const MODULE: u32 = 2;
    pub const NAMESPACE: u32 = 3;
    pub const CLASS: u32 = 5;
    pub const FIELD: u32 = 8;
    pub const CONSTRUCTOR: u32 = 9;
    pub const ENUM: u32 = 10;
    pub const FUNCTION: u32 = 12;
    pub const CONSTANT: u32 = 14;
    pub const OBJECT: u32 = 19;
    pub const STRUCT: u32 = 23;
}

/// The goal state at a position.
#[derive(Clone, Debug)]
pub struct GoalsView {
    /// The tactic the state refers to (`None`: the start of a `by` block).
    pub tactic: Option<(String, Span)>,
    /// The state at the cursor.
    pub goals: Vec<Goal>,
    pub before: Vec<Goal>,
    pub after: Vec<Goal>,
    pub error: Option<String>,
}

/// Everything known about one version of a document.
#[derive(Clone, Debug)]
pub struct Analysis {
    pub uri: String,
    pub version: i64,
    pub text: String,
    pub map: LineMap,
    pub diags: Vec<Diag>,
    pub hovers: Vec<HoverEntry>,
    pub tactics: Vec<TacticEntry>,
    pub symbols: Vec<Symbol>,
    /// Definitions by full name (in this document or the Prelude).
    pub defs: HashMap<String, Target>,
}

impl Analysis {
    pub fn position(&self, offset: usize) -> Position {
        self.map.position(&self.text, offset)
    }

    pub fn offset(&self, pos: Position) -> usize {
        self.map.offset(&self.text, pos)
    }

    /// The innermost hover entry at `offset` (an entry ending exactly at
    /// `offset` counts, so the cursor just after an identifier works).
    pub fn hover_at(&self, offset: usize) -> Option<&HoverEntry> {
        let o = offset as u32;
        self.hovers
            .iter()
            .enumerate()
            .filter(|(_, h)| h.span.start <= o && o <= h.span.end)
            // Prefer strict containment, then the smallest span, then the latest entry.
            .min_by_key(|(i, h)| (o == h.span.end, h.span.len(), usize::MAX - i))
            .map(|(_, h)| h)
    }

    /// The goal state at `offset`, if it is inside a tactic block.
    pub fn goals_at(&self, offset: usize) -> Option<GoalsView> {
        let o = offset as u32;
        let view = |t: &TacticEntry, goals: &[Goal]| GoalsView {
            tactic: Some((t.name.clone(), t.span)),
            goals: goals.to_vec(),
            before: t.before.clone(),
            after: t.after.clone(),
            error: t.error.clone(),
        };
        // On a tactic: the innermost one.
        if let Some(t) = self
            .tactics
            .iter()
            .filter(|t| !t.is_block && t.span.start <= o && o <= t.span.end)
            .min_by_key(|t| t.span.len())
        {
            let goals = if o == t.span.start { &t.before } else { &t.after };
            return Some(view(t, goals));
        }
        // Between tactics: the state after the last tactic before the
        // cursor in the innermost block (or the block's initial state).
        let text = self.text.as_bytes();
        let block = self
            .tactics
            .iter()
            .filter(|t| t.is_block)
            .filter(|t| {
                (t.span.start <= o && o <= t.span.end)
                    || (o < t.span.start
                        && text
                            .get(offset..t.span.start as usize)
                            .is_some_and(|gap| gap.iter().all(u8::is_ascii_whitespace)))
            })
            .min_by_key(|t| t.span.len())?;
        let prev = self
            .tactics
            .iter()
            .filter(|t| !t.is_block && block.span.start <= t.span.start && t.span.end <= o.min(block.span.end))
            .max_by_key(|t| (t.span.end, t.span.len()));
        Some(match prev {
            Some(t) => view(t, &t.after),
            None => GoalsView {
                tactic: None,
                goals: block.before.clone(),
                before: block.before.clone(),
                after: block.after.clone(),
                error: block.error.clone(),
            },
        })
    }
}

/// An elaborated Prelude.
pub struct Prelude {
    pub path: PathBuf,
    pub uri: String,
    mtime: Option<SystemTime>,
    pub env: Arc<Environment>,
    pub st: elab::State,
    /// Definition ranges by full name.
    pub defs: HashMap<String, (Position, Position)>,
    pub docs: HashMap<String, String>,
    /// Number of errors the Prelude itself produced.
    pub errors: usize,
}

impl Prelude {
    pub fn load(path: &Path) -> Result<Prelude, String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read `{}`: {e}", path.display()))?;
        let mtime = std::fs::metadata(path).and_then(|m| m.modified()).ok();
        let mut fe = tactic::frontend();
        let msgs = fe.process_source(&text);
        let errors = msgs.iter().filter(|m| m.is_error()).count();
        let (module, _) = syntax::parse_file(&text);
        let index = DeclIndex::build(&module);
        let map = LineMap::new(&text);
        let defs = index
            .defs
            .into_iter()
            .map(|(n, s)| (n, (map.position(&text, s.start as usize), map.position(&text, s.end as usize))))
            .collect();
        let uri = path_to_uri(&std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf()));
        Ok(Prelude {
            path: path.to_path_buf(),
            uri,
            mtime,
            env: fe.env.freeze(),
            st: fe.st,
            defs,
            docs: index.docs,
            errors,
        })
    }

    fn is_stale(&self) -> bool {
        let now = std::fs::metadata(&self.path).and_then(|m| m.modified()).ok();
        now != self.mtime
    }
}

/// Declarations of a module: definition spans, docstrings and the
/// symbol outline.
#[derive(Default, Debug)]
pub struct DeclIndex {
    pub defs: HashMap<String, Span>,
    pub docs: HashMap<String, String>,
    pub symbols: Vec<Symbol>,
    /// `(span of the declared name, full name)`.
    pub names: Vec<(Span, String)>,
}

struct Scope {
    /// Namespace parts this scope adds.
    parts: Vec<String>,
    /// The symbol of a named namespace/section, collecting children.
    sym: Option<Symbol>,
    children: Vec<Symbol>,
}

impl DeclIndex {
    pub fn build(m: &Module) -> DeclIndex {
        let mut ix = DeclIndex::default();
        let mut scopes = vec![Scope { parts: Vec::new(), sym: None, children: Vec::new() }];
        ix.commands(&m.commands, &mut scopes);
        while scopes.len() > 1 {
            Self::close(&mut scopes, m.span.end);
        }
        ix.symbols = scopes.pop().map(|s| s.children).unwrap_or_default();
        ix
    }

    fn close(scopes: &mut Vec<Scope>, end: u32) {
        let Some(s) = scopes.pop() else { return };
        let parent = scopes.last_mut().expect("root scope");
        match s.sym {
            Some(mut sym) => {
                sym.span.end = end.max(sym.span.start);
                sym.children = s.children;
                parent.children.push(sym);
            }
            None => parent.children.extend(s.children),
        }
    }

    fn prefix(scopes: &[Scope]) -> Vec<String> {
        scopes.iter().flat_map(|s| s.parts.iter().cloned()).collect()
    }

    fn full(scopes: &[Scope], parts: &[String]) -> String {
        if parts.first().is_some_and(|p| p == "_root_") {
            return parts[1..].join(".");
        }
        let mut v = Self::prefix(scopes);
        v.extend(parts.iter().cloned());
        v.join(".")
    }

    fn add(&mut self, full: &str, span: Span, doc: Option<&String>) {
        self.defs.insert(full.to_string(), span);
        self.names.push((span, full.to_string()));
        if let Some(d) = doc {
            self.docs.insert(full.to_string(), clean_doc(d));
        }
    }

    fn commands(&mut self, cmds: &[Command], scopes: &mut Vec<Scope>) {
        for c in cmds {
            self.command(c, scopes);
        }
    }

    fn command(&mut self, c: &Command, scopes: &mut Vec<Scope>) {
        match &c.kind {
            CommandKind::Namespace(n) => scopes.push(Scope {
                parts: n.parts.clone(),
                sym: Some(Symbol {
                    name: n.dotted(),
                    detail: "namespace".into(),
                    kind: kind::NAMESPACE,
                    span: c.span,
                    selection: n.span,
                    children: Vec::new(),
                }),
                children: Vec::new(),
            }),
            CommandKind::Section { name, .. } => scopes.push(Scope {
                parts: Vec::new(),
                sym: name.as_ref().map(|n| Symbol {
                    name: n.dotted(),
                    detail: "section".into(),
                    kind: kind::MODULE,
                    span: c.span,
                    selection: n.span,
                    children: Vec::new(),
                }),
                children: Vec::new(),
            }),
            CommandKind::End(_) => {
                if scopes.len() > 1 {
                    Self::close(scopes, c.span.end);
                }
            }
            CommandKind::Mutual(cs) => self.commands(cs, scopes),
            CommandKind::In { body, .. } => self.command(body, scopes),
            CommandKind::Decl(d) => {
                let (name, full, sel) = match &d.name {
                    Some(n) => (n.dotted(), Some(Self::full(scopes, &n.parts)), n.span),
                    None => (d.kind.keyword().to_string(), None, d.span),
                };
                let mut children = Vec::new();
                if let Some(full) = &full {
                    self.add(full, sel, d.doc.as_ref());
                    match &d.kind {
                        DeclKind::Inductive { ctors, .. } => {
                            for ct in ctors {
                                let cf = format!("{full}.{}", ct.name.dotted());
                                self.add(&cf, ct.name.span, ct.doc.as_ref());
                                children.push(leaf(ct.name.dotted(), "constructor", kind::CONSTRUCTOR, ct.span, ct.name.span));
                            }
                        }
                        DeclKind::Structure { ctor, fields, .. } => {
                            // The default `mk` resolves to the structure (see `lookup_def`).
                            if let Some(n) = ctor {
                                self.add(&format!("{full}.{}", n.dotted()), n.span, None);
                            }
                            for f in fields {
                                for n in &f.names {
                                    self.add(&format!("{full}.{}", n.dotted()), n.span, f.doc.as_ref());
                                    children.push(leaf(n.dotted(), "field", kind::FIELD, f.span, n.span));
                                }
                            }
                        }
                        _ => {}
                    }
                    for w in &d.where_decls {
                        let wf = format!("{full}.{}", w.name.dotted());
                        self.add(&wf, w.name.span, None);
                        children.push(leaf(w.name.dotted(), "def", kind::FUNCTION, w.span, w.name.span));
                    }
                }
                let k = match &d.kind {
                    DeclKind::Def | DeclKind::Abbrev | DeclKind::Opaque | DeclKind::Example => kind::FUNCTION,
                    DeclKind::Theorem | DeclKind::Lemma | DeclKind::Axiom => kind::CONSTANT,
                    DeclKind::Instance { .. } => kind::OBJECT,
                    DeclKind::Inductive { is_class: false, .. } => kind::ENUM,
                    DeclKind::Structure { is_class: false, .. } => kind::STRUCT,
                    DeclKind::Inductive { is_class: true, .. } | DeclKind::Structure { is_class: true, .. } => {
                        kind::CLASS
                    }
                };
                let span = d.span.to(sel);
                let sym = Symbol { name, detail: d.kind.keyword().to_string(), kind: k, span, selection: sel, children };
                scopes.last_mut().expect("root scope").children.push(sym);
            }
            _ => {}
        }
    }
}

fn leaf(name: String, detail: &str, kind: u32, span: Span, sel: Span) -> Symbol {
    Symbol { name, detail: detail.to_string(), kind, span: span.to(sel), selection: sel, children: Vec::new() }
}

/// Strip doc-comment delimiters and common indentation.
fn clean_doc(d: &str) -> String {
    let d = d.trim();
    let d = d.strip_prefix("/--").unwrap_or(d);
    let d = d.strip_suffix("-/").unwrap_or(d);
    let lines: Vec<&str> = d.lines().collect();
    let indent = lines
        .iter()
        .skip(1)
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.len() - l.trim_start().len())
        .min()
        .unwrap_or(0);
    let mut out: Vec<String> = Vec::new();
    for (i, l) in lines.iter().enumerate() {
        if i == 0 {
            out.push(l.trim().to_string());
        } else {
            out.push(l.get(indent..).unwrap_or(l.trim_start()).trim_end().to_string());
        }
    }
    out.join("\n").trim().to_string()
}

/// Analyses documents; owns the Prelude cache. Lives on the worker thread.
#[derive(Default)]
pub struct Analyzer {
    /// The configured Prelude (`initializationOptions.preludePath`).
    pub prelude_path: Option<PathBuf>,
    cache: HashMap<PathBuf, Arc<Prelude>>,
}

impl Analyzer {
    pub fn new(prelude_path: Option<PathBuf>) -> Analyzer {
        Analyzer { prelude_path, cache: HashMap::new() }
    }

    /// Which Prelude a document uses: the configured one, else
    /// `$PROVER_PRELUDE`, else the nearest `stdlib/Prelude.lean` above the
    /// document.
    pub fn find_prelude(&self, doc: Option<&Path>) -> Option<PathBuf> {
        let p = if let Some(p) = &self.prelude_path {
            Some(p.clone())
        } else if let Some(p) = std::env::var_os("PROVER_PRELUDE").filter(|p| !p.is_empty()) {
            Some(PathBuf::from(p))
        } else {
            doc.and_then(|d| {
                d.ancestors().skip(1).map(|a| a.join("stdlib").join("Prelude.lean")).find(|c| c.is_file())
            })
        }?;
        // The Prelude itself is elaborated on its own.
        if let Some(d) = doc
            && same_file(d, &p)
        {
            return None;
        }
        Some(p)
    }

    fn prelude(&mut self, path: &Path) -> Result<Arc<Prelude>, String> {
        if let Some(p) = self.cache.get(path)
            && !p.is_stale()
        {
            return Ok(p.clone());
        }
        let p = Arc::new(Prelude::load(path)?);
        self.cache.insert(path.to_path_buf(), p.clone());
        Ok(p)
    }

    /// Elaborate a document. Never panics (an elaborator panic becomes a
    /// diagnostic).
    pub fn analyze(&mut self, job: Job) -> Analysis {
        let fallback = job.clone();
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.analyze_inner(job))) {
            Ok(a) => a,
            Err(e) => {
                let msg = e
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_default();
                let mut a = empty_analysis(fallback);
                a.diags.push(Diag {
                    span: Span::point(0),
                    severity: ERROR,
                    message: format!("internal error: the elaborator panicked: {msg}"),
                });
                a
            }
        }
    }

    fn analyze_inner(&mut self, job: Job) -> Analysis {
        let mut diags = Vec::new();
        let prelude = match self.find_prelude(job.path.as_deref()) {
            Some(path) => match self.prelude(&path) {
                Ok(p) => {
                    if p.errors > 0 {
                        diags.push(Diag {
                            span: Span::point(0),
                            severity: WARNING,
                            message: format!("the Prelude `{}` has {} error(s)", path.display(), p.errors),
                        });
                    }
                    Some(p)
                }
                Err(e) => {
                    diags.push(Diag { span: Span::point(0), severity: WARNING, message: e });
                    None
                }
            },
            None => None,
        };
        let mut fe = tactic::frontend();
        if let Some(p) = &prelude {
            fe.env = Environment::extend(p.env.clone());
            fe.st = p.st.clone();
        }
        let term_rec = elab::info::Recording::start();
        let tac_rec = tactic::info::Recording::start();
        let msgs = fe.process_source(&job.text);
        let tac_infos = tac_rec.finish();
        let term_infos = term_rec.finish();

        for m in &msgs {
            let severity = if m.is_error() { ERROR } else { INFORMATION };
            diags.push(Diag { span: m.span, severity, message: m.text.clone() });
        }

        let (module, _) = syntax::parse_file(&job.text);
        let index = DeclIndex::build(&module);
        let mut defs: HashMap<String, Target> = HashMap::new();
        if let Some(p) = &prelude {
            for (n, (s, e)) in &p.defs {
                defs.insert(n.clone(), Target::Other { uri: p.uri.clone(), start: *s, end: *e });
            }
        }
        for (n, s) in &index.defs {
            defs.insert(n.clone(), Target::Here(*s));
        }

        // Hovers: declared names, then everything the elaborator resolved.
        let mut consts: HashMap<String, String> = HashMap::new();
        let mut hovers = Vec::new();
        let mut const_hover = |name: &str, span: Span, hovers: &mut Vec<HoverEntry>| {
            let md = consts
                .entry(name.to_string())
                .or_insert_with(|| const_markdown(&fe.env, &fe.st, name, &index.docs, prelude.as_deref()))
                .clone();
            if md.is_empty() {
                return;
            }
            hovers.push(HoverEntry { span, markdown: md, def: lookup_def(&defs, name) });
        };
        for (span, full) in &index.names {
            const_hover(full, *span, &mut hovers);
        }
        for i in term_infos {
            match i.kind {
                InfoKind::Const(n) => const_hover(&n.to_string(), i.span, &mut hovers),
                InfoKind::Local { name, ty } => hovers.push(HoverEntry {
                    span: i.span,
                    markdown: format!("```lean\n{name} : {ty}\n```"),
                    def: None,
                }),
            }
        }

        let tactics = merge_tactics(tac_infos);
        Analysis {
            uri: job.uri,
            version: job.version,
            map: LineMap::new(&job.text),
            text: job.text,
            diags,
            hovers,
            tactics,
            symbols: index.symbols,
            defs,
        }
    }
}

fn same_file(a: &Path, b: &Path) -> bool {
    match (std::fs::canonicalize(a), std::fs::canonicalize(b)) {
        (Ok(x), Ok(y)) => x == y,
        _ => a == b,
    }
}

/// An analysis with no information (used when elaboration panicked).
pub fn empty_analysis(job: Job) -> Analysis {
    Analysis {
        uri: job.uri,
        version: job.version,
        map: LineMap::new(&job.text),
        text: job.text,
        diags: Vec::new(),
        hovers: Vec::new(),
        tactics: Vec::new(),
        symbols: Vec::new(),
        defs: HashMap::new(),
    }
}

/// The definition of `name`, or of the declaration it was generated from
/// (`Nat.rec` -> `Nat`, `Prod.mk` -> `Prod`).
fn lookup_def(defs: &HashMap<String, Target>, name: &str) -> Option<Target> {
    let mut n = name;
    loop {
        if let Some(t) = defs.get(n) {
            return Some(t.clone());
        }
        n = &n[..n.rfind('.')?];
    }
}

/// `name.{u} : type` and the docstring, as Markdown (empty if unknown).
fn const_markdown(
    env: &Environment,
    st: &elab::State,
    name: &str,
    docs: &HashMap<String, String>,
    prelude: Option<&Prelude>,
) -> String {
    let doc = docs.get(name).or_else(|| prelude.and_then(|p| p.docs.get(name)));
    let kn = Name::from_dotted(name);
    let sig = env.get(&kn).map(|c| {
        let lps = c.lparams();
        let us = if lps.is_empty() {
            String::new()
        } else {
            format!(".{{{}}}", lps.iter().map(|l| l.to_string()).collect::<Vec<_>>().join(", "))
        };
        let lctx = elab::LocalContext::new();
        let ty = elab::pp::Printer::new(env, &lctx, st).print(c.ty());
        format!("{name}{us} : {ty}")
    });
    let mut out = String::new();
    if let Some(s) = sig {
        out.push_str(&format!("```lean\n{s}\n```"));
    }
    if let Some(d) = doc {
        if !out.is_empty() {
            out.push_str("\n\n---\n\n");
        }
        out.push_str(d);
    }
    out
}

/// Merge the runs of each tactic: the first run's goals before, the last
/// run's goals after and error.
fn merge_tactics(infos: Vec<tactic::info::TacticInfo>) -> Vec<TacticEntry> {
    let mut out: Vec<TacticEntry> = Vec::new();
    let mut index: HashMap<(u32, u32, bool), usize> = HashMap::new();
    for i in infos {
        let key = (i.span.start, i.span.end, i.is_block);
        match index.get(&key) {
            Some(&k) => {
                let e = &mut out[k];
                e.after = i.after;
                e.error = i.error;
            }
            None => {
                index.insert(key, out.len());
                out.push(TacticEntry {
                    span: i.span,
                    name: i.name,
                    is_block: i.is_block,
                    before: i.before,
                    after: i.after,
                    error: i.error,
                });
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn analyze(src: &str) -> Analysis {
        let mut a = Analyzer::new(None);
        // No path: no Prelude lookup unless configured.
        a.analyze(Job { uri: "untitled:x".into(), version: 1, text: src.into(), path: None })
    }

    const SRC: &str = "/-- Naturals. -/\ninductive N where\n  | z : N\n  | s : N → N\n\nnamespace N\n\n\
                       def two : N := s (s z)\n\ntheorem t (p : Prop) : p → p := by\n  intro h\n  exact h\n\nend N\n";

    #[test]
    fn hovers_and_defs() {
        let a = analyze(SRC);
        assert!(a.diags.iter().all(|d| d.severity != ERROR), "{:?}", a.diags);
        let at = |needle: &str| SRC.find(needle).expect("needle");
        let h = a.hover_at(at("s (s z)")).expect("hover on s");
        assert!(h.markdown.contains("N.s : N → N"), "{}", h.markdown);
        assert_eq!(h.def, Some(Target::Here(Span::new(at("s : N") as u32, at("s : N") as u32 + 1))));
        let h = a.hover_at(at("inductive N") + 10).expect("hover on N");
        assert!(h.markdown.contains("N : Type"), "{}", h.markdown);
        assert!(h.markdown.contains("Naturals."), "{}", h.markdown);
        let h = a.hover_at(at("exact h") + 6).expect("hover on h");
        assert_eq!(h.markdown, "```lean\nh : p\n```");
        let h = a.hover_at(at("two")).expect("hover on two");
        assert!(h.markdown.contains("N.two : N"), "{}", h.markdown);
    }

    #[test]
    fn goals() {
        let a = analyze(SRC);
        let at = |needle: &str| SRC.find(needle).expect("needle");
        let g = a.goals_at(at("intro h") + 3).expect("goals");
        assert_eq!(g.tactic.as_ref().map(|t| t.0.as_str()), Some("intro"));
        assert_eq!(tactic::info::render_goals(&g.before), "p : Prop\n⊢ p → p");
        assert_eq!(tactic::info::render_goals(&g.goals), "p : Prop\nh : p\n⊢ p");
        // At the start of a tactic: the state before it.
        let g = a.goals_at(at("exact h")).expect("goals");
        assert_eq!(tactic::info::render_goals(&g.goals), "p : Prop\nh : p\n⊢ p");
        // After the last tactic.
        let g = a.goals_at(at("exact h") + 7).expect("goals");
        assert_eq!(tactic::info::render_goals(&g.goals), "no goals");
        // Right after `by`.
        let g = a.goals_at(at("by") + 2).expect("goals");
        assert!(g.tactic.is_none());
        assert_eq!(tactic::info::render_goals(&g.goals), "p : Prop\n⊢ p → p");
        assert!(a.goals_at(at("def two")).is_none());
    }

    #[test]
    fn symbols() {
        let a = analyze(SRC);
        let names: Vec<_> = a.symbols.iter().map(|s| (s.name.as_str(), s.kind)).collect();
        assert_eq!(names, vec![("N", kind::ENUM), ("N", kind::NAMESPACE)]);
        let ns = &a.symbols[1];
        let inner: Vec<_> = ns.children.iter().map(|s| s.name.as_str()).collect();
        assert_eq!(inner, vec!["two", "t"]);
        assert_eq!(a.symbols[0].children.len(), 2);
        assert_eq!(ns.span.end as usize, SRC.trim_end().len());
    }

    #[test]
    fn errors_become_diagnostics() {
        let a = analyze("def x : Prop := foo\ndef y :=\n");
        assert!(a.diags.iter().any(|d| d.severity == ERROR && d.message.contains("unknown")), "{:?}", a.diags);
        assert!(a.diags.len() >= 2, "{:?}", a.diags);
    }

    #[test]
    fn docs_are_cleaned() {
        assert_eq!(clean_doc("/-- A\n    b\n      c -/"), "A\nb\n  c");
        assert_eq!(clean_doc(" Plain "), "Plain");
    }
}

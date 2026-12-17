//! Commands (Lean's `Lean.Elab.Command` / `Declaration`): the
//! [`Frontend`] owns the kernel environment and the persistent [`State`],
//! elaborates each command of a parsed module and hands the results to the
//! kernel. Every accepted declaration is kept in [`Frontend::decls`] (for
//! export); every error becomes a [`Message`] with a span.
//!
//! **Section variables** are re-elaborated for each declaration and
//! included only if the declaration uses them (or, for instance-implicit
//! ones, if everything their type mentions is included), as in Lean 4.
//!
//! **Universe parameters**: explicit `.{u}` parameters, `universe u`
//! variables and auto-bound names used in the signature, then one
//! parameter `u_i` per universe metavariable left in the type (as Lean's
//! `levelMVarToParam`). Universe metavariables left only in a value become
//! `0`.

use crate::diag::{ElabError, Message};
use crate::state::{Expansion, InstanceInfo, NotationKey, State, kname, last_part, name_parts};
use crate::tactic_hook::TacticRunner;
use crate::term::Elab;
use crate::util::{collect_fvars, collect_level_mvars};
use kernel::env::{ConstantInfo, ReducibilityHint};
use kernel::{BinderInfo, Declaration, Environment, Expr, ExprKind, FVarId, Level, Name};
use rustc_hash::FxHashSet;
use syntax::{
    Command, CommandKind, Decl, DeclKind, DeclValue, Module, NotationDecl, NotationItem, NotationKind, Span, Term,
    TermKind,
};

pub struct Frontend {
    pub env: Environment,
    pub st: State,
    /// Every declaration the kernel accepted, in order.
    pub decls: Vec<Declaration>,
    pub messages: Vec<Message>,
    pub tactics: Option<Box<dyn TacticRunner>>,
    /// Roots searched by `import Foo.Bar` (for `Foo/Bar.lean`). With no
    /// roots and no embedded modules, `import` is ignored.
    pub search_path: Vec<std::path::PathBuf>,
    /// Modules available without a file, by dotted name, with their source
    /// (the standard library compiled into the command-line tool). Searched
    /// after `search_path`.
    pub embedded_modules: Vec<(String, String)>,
    /// Modules already imported (or marked loaded), by dotted name.
    pub imported: FxHashSet<String>,
    /// Modules being imported (to report cycles).
    importing: Vec<String>,
}

impl Default for Frontend {
    fn default() -> Frontend {
        Frontend::new()
    }
}

/// The result of elaborating one declaration, before touching the
/// environment.
#[derive(Default)]
pub(crate) struct DeclOut {
    pub decls: Vec<Declaration>,
    pub errors: Vec<ElabError>,
    pub infos: Vec<(Span, String)>,
    pub instance: Option<(Name, u32)>,
    /// `scoped instance` / `local instance`.
    pub instance_scoped: bool,
    pub instance_local: bool,
    pub reducible: Vec<Name>,
    /// Declarations tagged `@[simp]`.
    pub simp: Vec<Name>,
    /// Unfolding equations: (definition, `f.eq_def`).
    pub eqns: Vec<(Name, Name)>,
    /// Mutual blocks: (auxiliary function, functions).
    pub mutual_folds: Vec<(Name, Vec<Name>)>,
    /// Unfolding equations to prove once the definition is declared:
    /// (definition, equation name, universe parameters, statement).
    pub eq_jobs: Vec<(Name, Name, Vec<Name>, Expr)>,
}

impl Frontend {
    pub fn new() -> Frontend {
        Frontend {
            env: Environment::new(),
            st: State::new(),
            decls: Vec::new(),
            messages: Vec::new(),
            tactics: None,
            search_path: Vec::new(),
            embedded_modules: Vec::new(),
            imported: FxHashSet::default(),
            importing: Vec::new(),
        }
    }

    /// A frontend whose `by` blocks are run by `runner`.
    pub fn with_tactics(runner: Box<dyn TacticRunner>) -> Frontend {
        let mut fe = Frontend::new();
        fe.tactics = Some(runner);
        fe
    }

    pub fn has_errors(&self) -> bool {
        self.messages.iter().any(|m| m.is_error())
    }

    /// Parse and elaborate a source file. Returns the messages produced
    /// for this source (they are also appended to `self.messages`).
    pub fn process_source(&mut self, src: &str) -> Vec<Message> {
        let start = self.messages.len();
        let (module, diags) = syntax::parse_file(src);
        for d in diags {
            if d.severity == syntax::Severity::Error {
                let mut text = d.message.clone();
                if !d.expected.is_empty() {
                    text.push_str(&format!(" (expected {})", d.expected.join(", ")));
                }
                self.messages.push(Message::error(d.span, text));
            }
        }
        self.process_module(&module);
        self.messages[start..].to_vec()
    }

    pub fn process_module(&mut self, m: &Module) {
        for c in &m.commands {
            self.command(c);
        }
    }

    /// The module name of `path` if it lies under a search root
    /// (`root/Foo/Bar.lean` ↦ `Foo.Bar`).
    pub fn module_name_of(&self, path: &std::path::Path) -> Option<String> {
        let path = std::fs::canonicalize(path).ok()?;
        for r in &self.search_path {
            let Ok(r) = std::fs::canonicalize(r) else { continue };
            if let Ok(rel) = path.strip_prefix(&r) {
                let rel = rel.with_extension("");
                let parts: Vec<String> = rel.components().map(|c| c.as_os_str().to_string_lossy().into_owned()).collect();
                return Some(parts.join("."));
            }
        }
        None
    }

    /// Record that the module of `path` (if under a search root) is loaded,
    /// so a later `import` of it is a no-op.
    pub fn mark_loaded(&mut self, path: &std::path::Path) {
        if let Some(m) = self.module_name_of(path) {
            self.imported.insert(m);
        }
    }

    /// `import Foo.Bar`: elaborate `Foo/Bar.lean` from the first search
    /// root that has it (else the embedded module `Foo.Bar`), once, at the
    /// root scope. Errors in the imported file are reported at the `import`
    /// with their location.
    fn import(&mut self, span: Span, module: &str) {
        if (self.search_path.is_empty() && self.embedded_modules.is_empty()) || self.imported.contains(module) {
            return;
        }
        if self.importing.iter().any(|m| m == module) {
            self.error(span, format!("import cycle: {} -> {module}", self.importing.join(" -> ")));
            return;
        }
        let rel: std::path::PathBuf = module.split('.').collect::<std::path::PathBuf>().with_extension("lean");
        let (path, src) = match self.search_path.iter().map(|r| r.join(&rel)).find(|p| p.is_file()) {
            Some(path) => match std::fs::read_to_string(&path) {
                Ok(s) => (path, s),
                Err(e) => {
                    self.error(span, format!("{}: {e}", path.display()));
                    return;
                }
            },
            None => match self.embedded_modules.iter().find(|(m, _)| m == module) {
                Some((_, s)) => (std::path::Path::new("<stdlib>").join(&rel), s.clone()),
                None => {
                    self.error(span, format!("unknown module `{module}` (searched for {})", rel.display()));
                    return;
                }
            },
        };
        self.imported.insert(module.to_string());
        self.importing.push(module.to_string());
        // The module starts at the root scope (with the root-level `open`s
        // and `universe`s of the files loaded before, e.g. the Prelude).
        let root = self.st.scopes[0].clone();
        let scopes = std::mem::replace(&mut self.st.scopes, vec![root]);
        let start = self.messages.len();
        let (m, diags) = syntax::parse_file(&src);
        let mut errs: Vec<String> =
            diags.iter().filter(|d| d.severity == syntax::Severity::Error).map(|d| d.message.clone()).collect();
        self.process_module(&m);
        self.st.scopes = scopes;
        self.importing.pop();
        let index = syntax::LineIndex::new(&src);
        let msgs: Vec<Message> = self.messages.drain(start..).collect();
        errs.extend(msgs.iter().filter(|m| m.is_error()).map(|m| format!("{}:{}", path.display(), m.render(&index))));
        if !errs.is_empty() {
            self.error(span, format!("errors in imported module `{module}`:\n{}", errs.join("\n")));
        }
    }

    fn error(&mut self, span: Span, msg: impl Into<String>) {
        self.messages.push(Message::error(span, msg));
    }

    /// Elaborate one command. If it fails after the elaborator's recursion
    /// budget made some reduction give up (`depth.rs`), the failure may be
    /// an artifact of the limit, so a resource-limit error is added.
    fn command(&mut self, c: &Command) {
        let trips = crate::depth::trips();
        let start = self.messages.len();
        self.command_inner(c);
        if crate::depth::trips() != trips && !matches!(c.kind, CommandKind::Import(_)) {
            let limit = crate::depth::limit_message();
            let new = &self.messages[start..];
            if new.iter().any(Message::is_error) && !new.iter().any(|m| m.text.contains(&limit)) {
                self.error(c.span, format!("{limit}; the errors above may be caused by this limit"));
            }
        }
    }

    fn command_inner(&mut self, c: &Command) {
        let span = c.span;
        match &c.kind {
            CommandKind::Decl(d) => {
                self.decl(d);
                self.note_failed(d);
            }
            CommandKind::Import(n) => self.import(span, &n.dotted()),
            CommandKind::SetOption { .. } | CommandKind::Error => {}
            CommandKind::Namespace(n) => {
                let mut s = self.st.scope().clone();
                s.header = Some(n.dotted());
                s.is_namespace = true;
                s.namespace = s.namespace.append(&kname(n));
                self.st.scopes.push(s);
            }
            CommandKind::Section { name, .. } => {
                let mut s = self.st.scope().clone();
                s.header = name.as_ref().map(|n| n.dotted());
                s.is_namespace = false;
                self.st.scopes.push(s);
            }
            CommandKind::End(name) => {
                if self.st.scopes.len() <= 1 {
                    self.error(span, "invalid `end`, there is no open namespace or section");
                    return;
                }
                let top = self.st.scope();
                let given = name.as_ref().map(|n| n.dotted());
                if top.header != given {
                    let msg = match &top.header {
                        Some(h) => format!("invalid `end`, expected `end {h}`"),
                        None => "invalid `end`, the open section is anonymous".to_string(),
                    };
                    self.error(span, msg);
                    return;
                }
                self.st.scopes.pop();
            }
            CommandKind::Universe(ns) => {
                for n in ns {
                    let k = kname(n);
                    if !self.st.scope().universes.contains(&k) {
                        self.st.scope_mut().universes.push(k);
                    }
                }
            }
            CommandKind::Variable(bs) => {
                // Check the binders now (errors are reported here), then keep
                // the syntax: it is re-elaborated in each declaration.
                let errors = {
                    let mut el = Elab::new(&self.env, &self.st);
                    el.auto_bound_levels = true;
                    let mut all = self.st.scope().variables.clone();
                    all.extend(bs.iter().cloned());
                    let r = el.elab_binders(&all).and_then(|_| el.synthesize(true, span));
                    let mut errs = el.errors.clone();
                    if let Err(e) = r {
                        errs.push(e);
                    }
                    errs
                };
                if errors.is_empty() {
                    self.st.scope_mut().variables.extend(bs.iter().cloned());
                } else {
                    for e in errors {
                        self.report(e, span);
                    }
                }
            }
            CommandKind::Include(ns) | CommandKind::Omit(ns) => {
                let include = matches!(c.kind, CommandKind::Include(_));
                let declared: Vec<Name> =
                    self.st.scope().variables.iter().flat_map(|b| b.names.iter().map(kname)).collect();
                for n in ns {
                    let k = kname(n);
                    if !declared.contains(&k) {
                        let kw = if include { "include" } else { "omit" };
                        self.error(span, format!("invalid '{kw}', variable '{k}' has not been declared in the current scope"));
                        continue;
                    }
                    let sc = self.st.scope_mut();
                    sc.included.retain(|x| *x != k);
                    sc.omitted.retain(|x| *x != k);
                    if include {
                        sc.included.push(k);
                    } else {
                        sc.omitted.push(k);
                    }
                }
            }
            CommandKind::Open(ns) => {
                for n in ns {
                    let k = kname(n);
                    let mut cands: Vec<Name> =
                        self.st.namespaces().into_iter().filter(|p| !p.is_anon()).map(|p| p.append(&k)).collect();
                    cands.push(k);
                    for c in cands.into_iter().rev() {
                        if !self.st.scope().opens.contains(&c) {
                            self.st.scope_mut().opens.push(c);
                        }
                    }
                }
            }
            CommandKind::OpenDecl(od) => self.open_decl(od),
            CommandKind::Export { ns, names } => {
                let target_ns = kname(ns);
                for n in names {
                    let target = target_ns.append(&kname(n));
                    if !self.env.contains(&target) {
                        self.error(n.span, format!("unknown constant `{target}`"));
                        continue;
                    }
                    let cur = self.st.namespace();
                    let alias = if cur.is_anon() { kname(n) } else { cur.append(&kname(n)) };
                    self.st.aliases.insert(alias, target);
                }
            }
            CommandKind::In { cmd, body } => {
                // `cmd in body`: `cmd` (an `open`, `set_option`, ...) is scoped to `body`.
                let depth = self.st.scopes.len();
                let mut s = self.st.scope().clone();
                s.header = None;
                s.is_namespace = false;
                self.st.scopes.push(s);
                self.command(cmd);
                self.command(body);
                self.st.scopes.truncate(depth);
            }
            CommandKind::Opaque(o) => {
                self.error(span, format!("`{}` commands are not supported yet", o.keyword))
            }
            CommandKind::Check(t) => self.check_cmd(t, span),
            CommandKind::Reduce(t) => self.reduce_cmd(t, span, false),
            CommandKind::Eval(t) => self.reduce_cmd(t, span, true),
            CommandKind::Print(n) => {
                let k = kname(n);
                match self.env.get(&k) {
                    Some(c) => {
                        let text = match c.unfoldable_value() {
                            Some(v) => format!("{} : {} :=\n  {}", k, c.ty(), v),
                            None => format!("{} : {}", k, c.ty()),
                        };
                        self.messages.push(Message::info(span, text));
                    }
                    None => self.error(n.span, format!("unknown constant `{}`", n.dotted())),
                }
            }
            CommandKind::PrintAxioms(n) => match self.resolve_decl_name(n) {
                Some(k) => {
                    let axioms = self.axioms_of(&k);
                    let text = if axioms.is_empty() {
                        format!("'{k}' does not depend on any axioms")
                    } else {
                        let names: Vec<String> = axioms.iter().map(|a| a.to_string()).collect();
                        format!("'{k}' depends on axioms: [{}]", names.join(", "))
                    };
                    self.messages.push(Message::info(span, text));
                }
                None => self.error(n.span, format!("unknown constant `{}`", n.dotted())),
            },
            CommandKind::Mutual(cmds) => {
                self.mutual(cmds, span);
                for c in cmds {
                    if let CommandKind::Decl(d) = &c.kind {
                        self.note_failed(d);
                    }
                }
            }
            CommandKind::Notation(d) => self.notation(d),
            CommandKind::Attribute { attrs, names } => {
                for a in attrs {
                    let an = a.name.dotted();
                    // `attribute [local instance] f`, `attribute [scoped instance] f`.
                    let kind = match (an.as_str(), a.args.first()) {
                        ("local" | "scoped", Some(syntax::TokenTree::Leaf { text, .. })) if text == "instance" => {
                            Some(an.as_str() == "local")
                        }
                        _ => None,
                    };
                    for n in names {
                        let Some(full) = self.resolve_decl_name(n) else {
                            self.error(n.span, format!("unknown constant `{}`", n.dotted()));
                            continue;
                        };
                        match kind {
                            Some(local) => match self.instance_class(&full) {
                                Some(cls) => {
                                    let prio = attr_prio(&a.args[1..]).unwrap_or(1000);
                                    if local {
                                        let info = InstanceInfo { name: full, class: cls, priority: prio, scoped: None };
                                        self.st.scope_mut().local_instances.push(info);
                                    } else {
                                        let scoped = Some(self.st.namespace().clone());
                                        self.st.instances.push(InstanceInfo { name: full, class: cls, priority: prio, scoped });
                                    }
                                }
                                None => self.error(a.span, format!("`{full}` is not an instance of a class")),
                            },
                            None => self.apply_attr(&an, &full, a.span),
                        }
                    }
                }
            }
        }
    }

    /// The namespaces `open X` may mean: `X` under each enclosing
    /// namespace, outermost last.
    fn open_candidates(&self, n: &syntax::Name) -> Vec<Name> {
        let k = kname(n);
        let mut cands: Vec<Name> =
            self.st.namespaces().into_iter().filter(|p| !p.is_anon()).map(|p| p.append(&k)).collect();
        cands.push(k);
        cands
    }

    /// The declaration `ns.a` that `open ns (a)` / `renaming a → b` names.
    fn open_target(&mut self, ns: &syntax::Name, a: &syntax::Name) -> Option<Name> {
        let ka = kname(a);
        let found = self.open_candidates(ns).into_iter().map(|c| c.append(&ka)).find(|c| self.env.contains(c));
        if found.is_none() {
            self.error(a.span, format!("unknown constant `{}.{}`", ns.dotted(), a.dotted()));
        }
        found
    }

    /// `open X (a b)`, `open X hiding a`, `open X renaming a → b` and
    /// `open scoped X`, as in Lean: the selective and renaming forms only
    /// add the given names; `hiding` opens `X` except for the given names;
    /// `scoped` only activates the `scoped` instances of `X`.
    fn open_decl(&mut self, od: &syntax::ast::OpenDecl) {
        use syntax::ast::OpenDecl;
        match od {
            OpenDecl::Only { ns, names } => {
                for a in names {
                    if let Some(t) = self.open_target(ns, a) {
                        self.st.scope_mut().open_aliases.push((kname(a), t));
                    }
                }
            }
            OpenDecl::Renaming { ns, renames } => {
                for (a, b) in renames {
                    if let Some(t) = self.open_target(ns, a) {
                        self.st.scope_mut().open_aliases.push((kname(b), t));
                    }
                }
            }
            OpenDecl::Hiding { ns, names } => {
                let mut hidden = Vec::new();
                for a in names {
                    hidden.extend(self.open_target(ns, a));
                }
                let sc = self.st.scope_mut();
                sc.hidden.extend(hidden);
                for c in self.open_candidates(ns).into_iter().rev() {
                    if !self.st.scope().opens.contains(&c) {
                        self.st.scope_mut().opens.push(c);
                    }
                }
            }
            OpenDecl::Scoped(nss) => {
                for n in nss {
                    for c in self.open_candidates(n) {
                        if !self.st.scope().scoped_opens.contains(&c) {
                            self.st.scope_mut().scoped_opens.push(c);
                        }
                    }
                }
            }
        }
    }

    /// The axioms `n` depends on, transitively through the types and
    /// values of the constants it uses (Lean's `collectAxioms`), sorted as
    /// Lean's `#print axioms` sorts them (`Name.lt`: prefixes first).
    pub fn axioms_of(&self, n: &Name) -> Vec<Name> {
        let mut seen: FxHashSet<Name> = FxHashSet::default();
        let mut todo = vec![n.clone()];
        let mut axioms = Vec::new();
        while let Some(c) = todo.pop() {
            if !seen.insert(c.clone()) {
                continue;
            }
            let Some(info) = self.env.get(&c) else { continue };
            let mut exprs: Vec<&Expr> = vec![info.ty()];
            match info {
                ConstantInfo::Axiom(_) => axioms.push(c.clone()),
                ConstantInfo::Definition { value, .. }
                | ConstantInfo::Theorem { value, .. }
                | ConstantInfo::Opaque { value, .. } => exprs.push(value),
                ConstantInfo::Inductive(iv) => todo.extend(iv.ctors.iter().cloned()),
                _ => {}
            }
            for e in exprs {
                e.for_each(&mut |s, _| {
                    if let Some((k, _)) = s.as_const()
                        && !seen.contains(k)
                    {
                        todo.push(k.clone());
                    }
                    true
                });
            }
        }
        axioms.sort_by(lean_name_cmp);
        axioms
    }

    fn resolve_decl_name(&self, n: &syntax::Name) -> Option<Name> {
        let k = kname(n);
        for ns in self.st.namespaces() {
            let c = if ns.is_anon() { k.clone() } else { ns.append(&k) };
            if self.env.contains(&c) {
                return Some(c);
            }
        }
        None
    }

    fn apply_attr(&mut self, attr: &str, n: &Name, span: Span) {
        match attr {
            "instance" => match self.instance_class(n) {
                Some(cls) => self.st.instances.push(InstanceInfo { name: n.clone(), class: cls, priority: 1000, scoped: None }),
                None => self.error(span, format!("`{n}` is not an instance of a class")),
            },
            "reducible" | "inline" => self.st.reducibility.set_status(n.clone(), crate::ReducibilityStatus::Reducible),
            "irreducible" => self.st.reducibility.set_status(n.clone(), crate::ReducibilityStatus::Irreducible),
            "simp" => {
                if !self.st.simp_lemmas.contains(n) {
                    self.st.simp_lemmas.push(n.clone());
                }
            }
            "default_instance" => match self.instance_class(n) {
                Some(cls) => self.st.default_instances.push((cls, n.clone(), 1000)),
                None => self.error(span, format!("`{n}` is not an instance of a class")),
            },
            "class" | "match_pattern" | "refl" | "symm" | "trans" | "ext" | "specialize" | "macro_inline" => {}
            other => self.error(span, format!("unknown attribute `{other}`")),
        }
    }

    /// Record the `outParam` arguments of class `c`.
    fn register_out_params(&mut self, c: &Name) {
        let Some(info) = self.env.get(c) else { return };
        let mut t = info.ty().clone();
        let mut out = Vec::new();
        let mut i = 0;
        while let ExprKind::Pi(_, _, d, b) = t.kind() {
            if d.get_app_fn().is_const_named(&Name::from("outParam")) {
                out.push(i);
            }
            i += 1;
            t = b.clone();
        }
        if !out.is_empty() {
            self.st.out_params.insert(c.clone(), out);
        }
    }

    /// The class an instance's type concludes with.
    fn instance_class(&self, n: &Name) -> Option<Name> {
        let c = self.env.get(n)?;
        let mut t = c.ty().clone();
        let mut m = crate::meta::Meta::new(&self.env);
        m.reducibility = self.st.reducibility.clone();
        // Open the binders (as locals, so that reducible abbreviations in
        // the conclusion can be unfolded even when they mention them:
        // `instance {n} : DecidableEq (Fin n)`).
        loop {
            if let ExprKind::Pi(n, bi, d, b) = t.kind() {
                let x = m.push_local(n.clone(), *bi, d.clone());
                t = b.instantiate1(&x);
                continue;
            }
            let w = m.whnf_r(&t);
            if w != t {
                t = w;
                continue;
            }
            break;
        }
        let (h, _) = t.get_app_fn().as_const()?;
        self.st.is_class(h).then(|| h.clone())
    }

    pub(crate) fn report(&mut self, e: ElabError, fallback: Span) {
        if e.msg.is_empty() {
            return;
        }
        let span = if e.span == Span::default() { fallback } else { e.span };
        let m = Message::error(span, e.msg);
        if !self.messages.contains(&m) {
            self.messages.push(m);
        }
    }

    /// Add elaborated declarations to the environment (in order).
    pub(crate) fn commit(&mut self, out: DeclOut, span: Span) -> bool {
        let ok = out.errors.is_empty();
        for e in out.errors {
            self.report(e, span);
        }
        for (s, t) in out.infos {
            self.messages.push(Message::info(s, t));
        }
        if !ok {
            return false;
        }
        for d in out.decls {
            let name = d.name();
            match self.env.add(d.clone()) {
                Ok(()) => self.decls.push(d),
                Err(e) => {
                    self.error(span, format!("(kernel) declaration `{name}` rejected: {e}"));
                    return false;
                }
            }
        }
        for n in out.reducible {
            self.st.reducibility.set_status(n, crate::ReducibilityStatus::Reducible);
        }
        for n in out.simp {
            if !self.st.simp_lemmas.contains(&n) {
                self.st.simp_lemmas.push(n);
            }
        }
        for (f, l) in out.eqns {
            self.st.eqn_lemmas.insert(f, l);
        }
        for (g, fs) in out.mutual_folds {
            self.st.mutual_folds.insert(g, fs);
        }
        if let Some((n, prio)) = out.instance {
            match self.instance_class(&n) {
                Some(cls) => {
                    let scoped = out.instance_scoped.then(|| self.st.namespace().clone());
                    let info = InstanceInfo { name: n, class: cls, priority: prio, scoped };
                    if out.instance_local {
                        self.st.scope_mut().local_instances.push(info);
                    } else {
                        self.st.instances.push(info);
                    }
                }
                None => self.error(span, format!("instance `{n}` does not conclude with a class")),
            }
        }
        true
    }

    fn decl_name(&self, d: &Decl) -> Option<Name> {
        let n = d.name.as_ref()?;
        if n.parts.first().is_some_and(|p| p == "_root_") {
            return Some(crate::state::kname_parts(&n.parts[1..]));
        }
        let ns = self.st.namespace();
        Some(if ns.is_anon() { kname(n) } else { ns.append(&kname(n)) })
    }

    /// Record `d`'s name if it did not make it into the environment.
    fn note_failed(&mut self, d: &Decl) {
        let Some(n) = self.decl_name(d) else { return };
        if self.env.contains(&n) {
            return;
        }
        if let DeclKind::Inductive { ctors, .. } = &d.kind {
            for c in ctors {
                self.st.failed.insert(n.append(&kname(&c.name)));
            }
        }
        self.st.failed.insert(n);
    }

    fn decl(&mut self, d: &Decl) {
        let span = d.span;
        if d.mods.partial || d.mods.unsafe_ {
            self.error(span, "`partial` and `unsafe` declarations are not supported");
            return;
        }
        // `where` declarations and a leading `let rec` are lifted to
        // auxiliary definitions `f.g`, declared first; `g` refers to them
        // in the body (Lean also lets them use the definition's binders,
        // which is not supported here).
        if let Some((d2, aliases)) = self.lift_aux_decls(d) {
            self.decl(&d2);
            for a in aliases {
                self.st.aliases.remove(&a);
            }
            return;
        }
        let name = self.decl_name(d);
        if let Some(n) = &name
            && self.env.contains(n)
        {
            self.error(d.name.as_ref().map_or(span, |n| n.span), format!("`{n}` has already been declared"));
            return;
        }
        // Lean's prelude runs `init_quot` right before declaring the
        // `Quot.sound` axiom; a declaration of that name initializes the
        // built-in quotient constants first (the kernel checks `Eq`'s shape).
        if let Some(n) = &name
            && *n == Name::from_dotted("Quot.sound")
            && !self.env.extensions().quot
        {
            match self.env.add(Declaration::QuotInit) {
                Ok(()) => self.decls.push(Declaration::QuotInit),
                Err(e) => {
                    self.error(span, format!("(kernel) cannot initialize quotients: {e}"));
                    return;
                }
            }
        }
        if let Some(n) = &name
            && d.mods.protected
        {
            self.st.protected.insert(n.clone());
        }
        match &d.kind {
            DeclKind::Inductive { ctors, is_class } => {
                let out = crate::inductive::elab_inductives(&self.env, &self.st, &[(d, ctors)], span);
                if self.commit(out, span)
                    && let Some(n) = name
                {
                    if *is_class {
                        self.st.classes.insert(n.clone());
                        self.register_out_params(&n);
                    }
                    self.add_below_brecon(&n, span);
                    self.derive(d, &n);
                }
            }
            DeclKind::Structure { .. } => {
                self.structure(d, span);
                if let Some(n) = name
                    && self.env.contains(&n)
                {
                    self.derive(d, &n);
                }
            }
            _ => {
                // (An anonymous instance is named after its type.)
                let mut out = elab_def(&self.env, &self.st, self.tactics.as_deref(), d, name);
                out.instance_scoped = d.mods.scoped;
                out.instance_local = d.mods.local;
                for a in &d.attrs {
                    let an = a.name.dotted();
                    let Some(n) = out.decls.first().map(|x| x.name()) else {
                        continue;
                    };
                    match an.as_str() {
                        "reducible" => out.reducible.push(n),
                        "instance" => out.instance = Some((n, 1000)),
                        "simp" => out.simp.push(n),
                        _ => {}
                    }
                }
                let first = out.decls.first().map(|x| x.name());
                let jobs = std::mem::take(&mut out.eq_jobs);
                if self.commit(out, span)
                    && let Some(n) = first
                {
                    self.prove_eq_jobs(jobs, span);
                    for a in &d.attrs {
                        if a.name.dotted() == "default_instance" {
                            let prio = attr_prio(&a.args).unwrap_or(1000);
                            match self.instance_class(&n) {
                                Some(cls) => self.st.default_instances.push((cls, n.clone(), prio)),
                                None => self.error(a.span, format!("`{n}` is not an instance of a class")),
                            }
                        }
                    }
                }
            }
        }
    }

    /// Prove and add the unfolding equations of definitions compiled
    /// through `brecOn` (silently skipped if the proof fails: `simp [f]`
    /// then unfolds `f` by evaluation).
    fn prove_eq_jobs(&mut self, jobs: Vec<(Name, Name, Vec<Name>, Expr)>, span: Span) {
        for (f, eqn, lparams, stmt) in jobs {
            if self.env.contains(&eqn) {
                continue;
            }
            let Some(p) = crate::structural::prove_unfold_eq(&self.env, &self.st, &lparams, &stmt) else { continue };
            let decl = Declaration::Theorem { name: eqn.clone(), lparams, ty: stmt, value: p };
            let out = DeclOut { decls: vec![decl], eqns: vec![(f, eqn)], ..DeclOut::default() };
            self.commit(out, span);
        }
    }

    /// `T.below` and `T.brecOn` for a recursive inductive type (see
    /// `brecon.rs`), when `PProd` and `PUnit` are declared.
    fn add_below_brecon(&mut self, ind: &Name, span: Span) {
        // A mutual or nested block: all `below`s, then all `brecOn`s.
        if let Some(belows) = crate::brecon::block_below_decls(&self.env, ind) {
            let reducible = belows.iter().map(|d| d.name()).collect();
            let out = DeclOut { decls: belows, reducible, ..DeclOut::default() };
            if !self.commit(out, span) {
                return;
            }
            if let Some(brecs) = crate::brecon::block_brecon_decls(&self.env, ind) {
                let reducible = brecs.iter().map(|d| d.name()).collect();
                let out = DeclOut { decls: brecs, reducible, ..DeclOut::default() };
                self.commit(out, span);
            }
            return;
        }
        let Some(below) = crate::brecon::below_decl(&self.env, ind) else { return };
        let n = below.name();
        let out = DeclOut { decls: vec![below], reducible: vec![n], ..DeclOut::default() };
        if !self.commit(out, span) {
            return;
        }
        if let Some(brec) = crate::brecon::brecon_decl(&self.env, ind) {
            let n = brec.name();
            let out = DeclOut { decls: vec![brec], reducible: vec![n], ..DeclOut::default() };
            self.commit(out, span);
        }
    }

    /// `deriving` clauses: `DecidableEq` and `BEq` for enumeration types,
    /// `Inhabited` when the first constructor has no arguments. The
    /// instances are generated as source and elaborated like user code.
    fn derive(&mut self, d: &Decl, ind: &Name) {
        let Some(ConstantInfo::Inductive(iv)) = self.env.get(ind).cloned() else { return };
        let mut ctor_arity = Vec::new();
        for c in &iv.ctors {
            let mut n = 0;
            let mut t = self.env.get(c).map(|x| x.ty().clone()).unwrap_or_else(Expr::prop);
            while let ExprKind::Pi(_, _, _, b) = t.kind() {
                n += 1;
                t = b.clone();
            }
            ctor_arity.push((c.clone(), n));
        }
        let is_enum = iv.nparams == 0 && iv.nindices == 0 && !iv.ctors.is_empty() && ctor_arity.iter().all(|(_, n)| *n == 0);
        let ty = format!("_root_.{ind}");
        let last = last_part(ind);
        let mut done: Vec<String> = Vec::new();
        for cls in &d.deriving {
            let cname = cls.dotted();
            let src = match cname.as_str() {
                "DecidableEq" | "BEq" if !is_enum => {
                    self.error(cls.span, format!("deriving `{cname}` is only supported for enumeration types (constructors without arguments)"));
                    continue;
                }
                "DecidableEq" => {
                    let mut s = format!("def _root_.{ind}.toCtorIdx : {ty} → Nat\n");
                    for (i, (c, _)) in ctor_arity.iter().enumerate() {
                        s.push_str(&format!("  | _root_.{c} => {i}\n"));
                    }
                    s.push_str(&format!("instance instDecidableEq{last} : DecidableEq {ty} := fun a b =>\n  match a, b with\n"));
                    for (i, (c, _)) in ctor_arity.iter().enumerate() {
                        for (j, (c2, _)) in ctor_arity.iter().enumerate() {
                            if i == j {
                                s.push_str(&format!("  | _root_.{c}, _root_.{c2} => Decidable.isTrue rfl\n"));
                            } else {
                                s.push_str(&format!(
                                    "  | _root_.{c}, _root_.{c2} => Decidable.isFalse (fun h => Nat.ne_of_beq_eq_false {i} {j} rfl (congrArg _root_.{ind}.toCtorIdx h))\n"
                                ));
                            }
                        }
                    }
                    s
                }
                "BEq" => {
                    if !done.iter().any(|x| x == "DecidableEq") && !d.deriving.iter().any(|x| x.dotted() == "DecidableEq") {
                        self.error(cls.span, "deriving `BEq` needs `DecidableEq` (derive both)");
                        continue;
                    }
                    format!("instance instBEq{last} : BEq {ty} := ⟨fun a b => decide (a = b)⟩\n")
                }
                "Inhabited" => match ctor_arity.first() {
                    Some((c, 0)) if iv.nparams == 0 => format!("instance instInhabited{last} : Inhabited {ty} := ⟨_root_.{c}⟩\n"),
                    _ => {
                        self.error(cls.span, "deriving `Inhabited` needs a first constructor without arguments");
                        continue;
                    }
                },
                _ => {
                    self.error(cls.span, format!("deriving `{cname}` is not supported"));
                    continue;
                }
            };
            done.push(cname.clone());
            let start = self.messages.len();
            let (module, diags) = syntax::parse_file(&src);
            if diags.iter().any(|x| x.severity == syntax::Severity::Error) {
                self.error(cls.span, format!("deriving `{cname}` failed (internal parse error)"));
                continue;
            }
            self.process_module(&module);
            if self.messages[start..].iter().any(|m| m.is_error()) {
                let first = self.messages[start..].iter().find(|m| m.is_error()).map(|m| m.text.clone()).unwrap_or_default();
                self.messages.truncate(start);
                self.error(cls.span, format!("deriving `{cname}` failed: {first}"));
            }
        }
    }

    /// Declare the `where` / leading `let rec` auxiliary definitions of `d`;
    /// returns `d` without them (`None` if there are none).
    fn lift_aux_decls(&mut self, d: &Decl) -> Option<(Decl, Vec<Name>)> {
        let mut aux: Vec<syntax::WhereDecl> = d.where_decls.clone();
        let mut d2 = d.clone();
        d2.where_decls.clear();
        if let DeclValue::Term(t) = &d.value
            && let syntax::TermKind::LetRec { decls, body } = &t.kind
        {
            for ld in decls {
                let (syntax::LetLhs::Name(n), Some(v)) = (&ld.lhs, &ld.val) else {
                    self.error(ld.span, "`let rec`: expected `name binders* : type := value`");
                    return Some((d2, Vec::new()));
                };
                aux.push(syntax::WhereDecl {
                    name: n.clone(),
                    binders: ld.binders.clone(),
                    ty: ld.ty.as_deref().cloned(),
                    value: DeclValue::Term((**v).clone()),
                    span: ld.span,
                });
            }
            d2.value = DeclValue::Term((**body).clone());
        }
        if aux.is_empty() {
            return None;
        }
        let Some(fname) = &d.name else {
            self.error(d.span, "auxiliary declarations need a named definition");
            return Some((d2, Vec::new()));
        };
        let full = self.decl_name(d)?;
        let ns = self.st.namespace().clone();
        let mut added = Vec::new();
        for w in &aux {
            let alias = if ns.is_anon() { kname(&w.name) } else { ns.append(&kname(&w.name)) };
            let target = full.append(&kname(&w.name));
            self.st.aliases.insert(alias.clone(), target);
            added.push(alias);
        }
        for w in &aux {
            let mut parts = fname.parts.clone();
            parts.extend(w.name.parts.iter().cloned());
            let wd = Decl {
                doc: None,
                attrs: Vec::new(),
                mods: d.mods,
                kind: DeclKind::Def,
                name: Some(syntax::Name { parts, span: w.name.span }),
                univ_params: d.univ_params.clone(),
                binders: w.binders.clone(),
                ty: w.ty.clone(),
                value: w.value.clone(),
                termination_by: None,
                decreasing_by: None,
                where_decls: Vec::new(),
                deriving: Vec::new(),
                span: w.span,
            };
            self.decl(&wd);
        }
        // The aliases stay for the main body.
        Some((d2, added))
    }

    fn mutual(&mut self, cmds: &[Command], span: Span) {
        let defs: Vec<&Decl> = cmds
            .iter()
            .filter_map(|c| match &c.kind {
                CommandKind::Decl(d)
                    if matches!(d.kind, DeclKind::Def | DeclKind::Abbrev | DeclKind::Theorem | DeclKind::Lemma) =>
                {
                    Some(&**d)
                }
                _ => None,
            })
            .collect();
        if !defs.is_empty() {
            if defs.len() != cmds.len() {
                self.error(span, "a `mutual` block must contain only definitions or only inductive types");
                return;
            }
            let mut named = Vec::new();
            for d in &defs {
                let Some(n) = self.decl_name(d) else {
                    self.error(d.span, "mutual definitions need names");
                    return;
                };
                if self.env.contains(&n) {
                    self.error(d.name.as_ref().map_or(d.span, |n| n.span), format!("`{n}` has already been declared"));
                    return;
                }
                named.push((*d, n));
            }
            let mut out = crate::mutual::elab_mutual_defs(&self.env, &self.st, self.tactics.as_deref(), &named, span);
            let jobs = std::mem::take(&mut out.eq_jobs);
            if self.commit(out, span) {
                self.prove_eq_jobs(jobs, span);
            }
            return;
        }
        let mut inds: Vec<(&Decl, &Vec<syntax::Ctor>)> = Vec::new();
        for c in cmds {
            match &c.kind {
                CommandKind::Decl(d) => match &d.kind {
                    DeclKind::Inductive { ctors, is_class: false } => inds.push((d, ctors)),
                    _ => {
                        self.error(c.span, "a `mutual` block must contain only definitions or only inductive types");
                        return;
                    }
                },
                _ => {
                    self.error(c.span, "unexpected command in `mutual` block");
                    return;
                }
            }
        }
        if inds.is_empty() {
            return;
        }
        for (d, _) in &inds {
            if let Some(n) = self.decl_name(d)
                && self.env.contains(&n)
            {
                self.error(d.span, format!("`{n}` has already been declared"));
                return;
            }
        }
        let first = self.decl_name(inds[0].0);
        let out = crate::inductive::elab_inductives(&self.env, &self.st, &inds, span);
        if self.commit(out, span)
            && let Some(n) = first
        {
            self.add_below_brecon(&n, span);
        }
    }

    fn structure(&mut self, d: &Decl, span: Span) {
        let out = crate::inductive::elab_structure(&self.env, &self.st, d, self.decl_name(d), span);
        let (out, info) = out;
        if !self.commit(out, span) {
            return;
        }
        let Some((sname, info, is_class)) = info else {
            return;
        };
        // Projections, built directly from the constructor type.
        let projs = crate::inductive::projections(&self.env, &sname, &info, is_class);
        match projs {
            Ok(ds) => {
                for d in ds {
                    let n = d.name();
                    match self.env.add(d.clone()) {
                        Ok(()) => {
                            self.decls.push(d);
                            self.st.reducibility.set_status(n, crate::ReducibilityStatus::Reducible);
                        }
                        Err(e) => {
                            self.error(span, format!("(kernel) projection `{n}` rejected: {e}"));
                            return;
                        }
                    }
                }
            }
            Err(e) => {
                self.error(span, e);
                return;
            }
        }
        if is_class {
            self.st.classes.insert(sname.clone());
            self.register_out_params(&sname);
            for (f, parent) in &info.parents {
                if self.st.is_class(parent) {
                    self.st.instances.push(InstanceInfo {
                        name: sname.append(f),
                        class: parent.clone(),
                        priority: 100,
                        scoped: None,
                    });
                }
            }
        }
        self.st.structures.insert(sname, info);
    }

    fn notation(&mut self, d: &NotationDecl) {
        let atoms: Vec<String> = d
            .items
            .iter()
            .filter_map(|i| match i {
                NotationItem::Atom(a) => Some(a.trim().to_string()),
                NotationItem::Var { .. } => None,
            })
            .collect();
        if atoms.is_empty() {
            return; // the parser reported it
        }
        let key = match d.kind {
            NotationKind::Infix | NotationKind::Infixl | NotationKind::Infixr => NotationKey::Binop(atoms[0].clone()),
            NotationKind::Prefix => NotationKey::Prefix(atoms[0].clone()),
            NotationKind::Postfix => NotationKey::Postfix(atoms[0].clone()),
            NotationKind::Notation => {
                let shape: Vec<bool> = d.items.iter().map(|i| matches!(i, NotationItem::Atom(_))).collect();
                match shape.as_slice() {
                    [false, true, false] => NotationKey::Binop(atoms[0].clone()),
                    [true, false] => NotationKey::Prefix(atoms[0].clone()),
                    [false, true] => NotationKey::Postfix(atoms[0].clone()),
                    _ => NotationKey::Mixfix(atoms.clone()),
                }
            }
        };
        let exp = match d.kind {
            NotationKind::Notation => {
                let vars = d
                    .items
                    .iter()
                    .filter_map(|i| match i {
                        NotationItem::Var { name, .. } => Some(name.dotted()),
                        NotationItem::Atom(_) => None,
                    })
                    .collect();
                Expansion::Macro { vars, rhs: d.rhs.clone() }
            }
            _ => Expansion::Fun(d.rhs.clone()),
        };
        self.st.notations.insert(key, exp);
    }

    fn check_cmd(&mut self, t: &Term, span: Span) {
        // `#check c` / `#check @c` for a constant shows its signature.
        let id = match &t.kind {
            TermKind::Ident { name, univs } if univs.is_none() => Some(name),
            TermKind::Explicit(inner) => match &inner.kind {
                TermKind::Ident { name, univs } if univs.is_none() => Some(name),
                _ => None,
            },
            _ => None,
        };
        if let Some(n) = id {
            let found = {
                let mut el = Elab::new(&self.env, &self.st);
                match el.resolve_global(&kname(n)) {
                    Some(crate::app::Resolved::Const(c)) => {
                        let info = self.env.get(&c).expect("resolved");
                        let ty = info.ty().clone();
                        let lps = info.lparams();
                        let us = if lps.is_empty() {
                            String::new()
                        } else {
                            format!(".{{{}}}", lps.iter().map(|l| l.to_string()).collect::<Vec<_>>().join(", "))
                        };
                        Some(format!("{c}{us} : {}", el.pp(&ty)))
                    }
                    _ => None,
                }
            };
            if let Some(text) = found {
                self.messages.push(Message::info(span, text));
                return;
            }
        }
        let r = {
            let mut el = Elab::new(&self.env, &self.st);
            el.auto_bound_levels = true;
            let r = elab_closed_term(&mut el, t, span);
            match r {
                Ok(e) => {
                    let ty = el.meta.infer_type(&e).map(|t| el.instantiate(&t));
                    let errs = el.errors.clone();
                    match ty {
                        Ok(ty) => Ok((format!("{} : {}", el.pp(&e), el.pp(&ty)), errs)),
                        Err(err) => Err(vec![el.merr(span, err)]),
                    }
                }
                Err(mut errs) => {
                    errs.extend(el.errors.clone());
                    Err(errs)
                }
            }
        };
        match r {
            Ok((text, errs)) if errs.is_empty() => self.messages.push(Message::info(span, text)),
            Ok((_, errs)) | Err(errs) => {
                for e in errs {
                    self.report(e, span);
                }
            }
        }
    }

    /// `#reduce` and `#eval`. `#eval` unfolds the definitions that have
    /// unfolding equations (well-founded recursion) by those equations
    /// (`Meta::set_eval_unfoldings`); it builds no proof term, so this
    /// is outside the trusted base.
    fn reduce_cmd(&mut self, t: &Term, span: Span, eval: bool) {
        let r = {
            let mut el = Elab::new(&self.env, &self.st);
            el.auto_bound_levels = true;
            match elab_closed_term(&mut el, t, span) {
                Ok(e) => {
                    if eval {
                        el.meta.set_eval_unfoldings(&self.st.eqn_lemmas);
                    }
                    let mut fuel = 100_000usize;
                    let r = reduce(&mut el, &e, &mut fuel);
                    if fuel == 0 { Err(vec![ElabError::new(span, "#reduce: out of fuel")]) } else { Ok(format!("{r}")) }
                }
                Err(mut errs) => {
                    errs.extend(el.errors.clone());
                    Err(errs)
                }
            }
        };
        match r {
            Ok(text) => self.messages.push(Message::info(span, text)),
            Err(errs) => {
                for e in errs {
                    self.report(e, span);
                }
            }
        }
    }
}

/// Elaborate a standalone term (for `#check` / `#reduce`).
fn elab_closed_term(el: &mut Elab, t: &Term, span: Span) -> Result<Expr, Vec<ElabError>> {
    let e = match el.elab_term_ensuring(t, None) {
        Ok(e) => e,
        Err(err) => return Err(vec![err]),
    };
    if let Err(err) = el.synthesize(true, span) {
        return Err(vec![err]);
    }
    if !el.errors.is_empty() {
        return Err(el.errors.clone());
    }
    Ok(el.instantiate(&e))
}

/// Strong normalization (for `#reduce`), with fuel.
fn reduce(el: &mut Elab, e: &Expr, fuel: &mut usize) -> Expr {
    if *fuel == 0 {
        return e.clone();
    }
    *fuel -= 1;
    let w = el.meta.with_transparency(crate::Transparency::All, |m| m.whnf(e));
    match w.kind() {
        ExprKind::App(..) => {
            let (f, args) = w.get_app_fn_args();
            let f = reduce(el, f, fuel);
            let args: Vec<Expr> = args.iter().map(|a| reduce(el, a, fuel)).collect();
            Expr::apps(f, args)
        }
        ExprKind::Lam(..) | ExprKind::Pi(..) => {
            let len = el.meta.num_locals();
            let mut xs = Vec::new();
            let mut cur = w.clone();
            let mut lam_bi = Vec::new();
            loop {
                let next = match cur.kind() {
                    ExprKind::Lam(n, bi, d, b) | ExprKind::Pi(n, bi, d, b) if cur.is_lambda() == w.is_lambda() => {
                        Some((n.clone(), *bi, d.clone(), b.clone()))
                    }
                    _ => None,
                };
                let Some((n, bi, d, b)) = next else { break };
                let d = reduce(el, &d, fuel);
                let x = el.meta.push_local(n, bi, d);
                cur = b.instantiate1(&x);
                xs.push(x);
                lam_bi.push(bi);
            }
            let body = reduce(el, &cur, fuel);
            let r = if w.is_lambda() { el.meta.mk_lambda_fvars(&xs, &body) } else { el.meta.mk_pi_fvars(&xs, &body) };
            el.meta.pop_locals_to(len);
            r.unwrap_or(w)
        }
        _ => w,
    }
}

/// The namespaces a declaration's body sees: its name's prefixes
/// (Lean opens the namespace of `def A.B.f` inside it).
pub(crate) fn decl_namespaces(st: &State, name: Option<&Name>) -> Vec<Name> {
    let Some(n) = name else {
        return st.namespaces();
    };
    let mut out = Vec::new();
    let mut p = n.prefix();
    loop {
        out.push(p.clone());
        if p.is_anon() {
            break;
        }
        p = p.prefix();
    }
    for ns in st.namespaces() {
        if !out.contains(&ns) {
            out.push(ns);
        }
    }
    out
}

/// Section variables used by a declaration (see the module docs).
pub(crate) fn used_variables(el: &mut Elab, vars: &[Expr], es: &[&Expr]) -> Vec<Expr> {
    let mut used: FxHashSet<FVarId> = FxHashSet::default();
    for e in es {
        let e = el.instantiate(e);
        used.extend(collect_fvars(&e));
    }
    // `include x`: the last section variable named `x`, with what its type
    // mentions (below).
    let (included, omitted) = (el.st.scope().included.clone(), el.st.scope().omitted.clone());
    let name_of = |el: &Elab, v: &Expr| v.as_fvar().and_then(|id| el.meta.lctx().get(id).map(|d| d.name.clone()));
    let mut seen: Vec<Name> = Vec::new();
    for v in vars.iter().rev() {
        if let Some(n) = name_of(el, v)
            && !seen.contains(&n)
        {
            if included.contains(&n) {
                used.insert(v.as_fvar().expect("local"));
            }
            seen.push(n);
        }
    }
    for v in vars.iter().rev() {
        let id = v.as_fvar().expect("local");
        if used.contains(&id) {
            let ty = el.meta.lctx().get(id).map(|d| d.ty.clone()).unwrap_or_else(Expr::prop);
            let ty = el.instantiate(&ty);
            used.extend(collect_fvars(&ty));
        }
    }
    let var_ids: Vec<FVarId> = vars.iter().filter_map(|v| v.as_fvar()).collect();
    loop {
        let mut changed = false;
        for v in vars {
            let id = v.as_fvar().expect("local");
            if used.contains(&id) {
                continue;
            }
            let Some(d) = el.meta.lctx().get(id).cloned() else {
                continue;
            };
            if d.bi != BinderInfo::InstImplicit || omitted.contains(&d.name) {
                continue;
            }
            let ty = el.instantiate(&d.ty);
            let fv: Vec<FVarId> = collect_fvars(&ty).into_iter().filter(|x| var_ids.contains(x)).collect();
            if !fv.is_empty() && fv.iter().all(|x| used.contains(x)) {
                used.insert(id);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    vars.iter().filter(|v| v.as_fvar().is_some_and(|x| used.contains(&x))).cloned().collect()
}

/// Turn the universe metavariables left in `ty` into parameters, set those
/// left only in the values to `0`, and compute the parameter list.
pub(crate) fn generalize_levels(
    el: &mut Elab,
    tys: &[Expr],
    vals: &[Expr],
    explicit: &[Name],
) -> (Vec<Name>, Vec<Expr>, Vec<Expr>) {
    let mut names = el.level_names.clone();
    let mut k = 1;
    for ty in tys {
        let ty = el.instantiate(ty);
        for m in collect_level_mvars(&ty) {
            if el.meta.mctx.is_level_assigned(m) {
                continue;
            }
            let n = loop {
                let n = Name::from(format!("u_{k}").as_str());
                k += 1;
                if !names.contains(&n) {
                    break n;
                }
            };
            el.meta.mctx.assign_level(m, Level::param(n.clone()));
            names.push(n);
        }
    }
    for v in vals {
        let v = el.instantiate(v);
        for m in collect_level_mvars(&v) {
            if !el.meta.mctx.is_level_assigned(m) {
                el.meta.mctx.assign_level(m, Level::zero());
            }
        }
    }
    let tys: Vec<Expr> = tys.iter().map(|t| el.instantiate(t)).collect();
    let vals: Vec<Expr> = vals.iter().map(|v| el.instantiate(v)).collect();
    let mut used: FxHashSet<Name> = FxHashSet::default();
    for e in tys.iter().chain(vals.iter()) {
        collect_level_params(e, &mut used);
    }
    let lparams: Vec<Name> = names.into_iter().filter(|n| explicit.contains(n) || used.contains(n)).collect();
    el.meta.lparams = lparams.clone();
    (lparams, tys, vals)
}

pub(crate) fn collect_level_params(e: &Expr, out: &mut FxHashSet<Name>) {
    e.for_each(&mut |s, _| {
        if !s.has_lparam() {
            return false;
        }
        match s.kind() {
            ExprKind::Sort(l) => l.for_each_param(&mut |n| {
                out.insert(n.clone());
            }),
            ExprKind::Const(_, ls) => {
                for l in ls.iter() {
                    l.for_each_param(&mut |n| {
                        out.insert(n.clone());
                    });
                }
            }
            _ => {}
        }
        true
    });
}

/// `inst` followed by the head constants of the instance type, e.g.
/// `instInhabitedNat`.
fn instance_name(ty: &Expr) -> Name {
    let mut t = ty.clone();
    while let ExprKind::Pi(_, _, _, b) = t.kind() {
        t = b.clone();
    }
    let mut s = String::from("inst");
    let (h, args) = t.get_app_fn_args();
    if let Some((n, _)) = h.as_const() {
        s.push_str(&last_part(n));
    }
    for a in args {
        if let Some((n, _)) = a.get_app_fn().as_const() {
            s.push_str(&name_parts(n).join(""));
        }
    }
    Name::anon().str(&s)
}

/// Elaborate a `def` / `theorem` / `abbrev` / `opaque` / `axiom` /
/// `example` / `instance`.
pub(crate) fn elab_def(
    env: &Environment,
    st: &State,
    tactics: Option<&dyn TacticRunner>,
    d: &Decl,
    name: Option<Name>,
) -> DeclOut {
    let mut out = DeclOut::default();
    let mut el = Elab::new(env, st);
    el.tactics = tactics;
    el.namespaces = decl_namespaces(st, name.as_ref());
    match elab_def_core(&mut el, d, name, &mut out) {
        Ok(()) => {}
        Err(e) => el.report(e),
    }
    out.errors.extend(el.errors.clone());
    if !out.errors.is_empty() {
        out.decls.clear();
    }
    out
}

fn elab_def_core(el: &mut Elab, d: &Decl, name: Option<Name>, out: &mut DeclOut) -> Result<(), ElabError> {
    let span = d.span;
    let explicit: Vec<Name> = d.univ_params.iter().map(kname).collect();
    el.level_names = explicit.clone();
    el.auto_bound_levels = true;
    let vars = el.elab_binders(&st_vars(el.st))?;
    let is_thm = matches!(d.kind, DeclKind::Theorem | DeclKind::Lemma);
    let needs_type = matches!(
        d.kind,
        DeclKind::Theorem | DeclKind::Lemma | DeclKind::Axiom | DeclKind::Instance { .. } | DeclKind::Opaque
    );
    if needs_type && d.ty.is_none() {
        return Err(ElabError::new(span, format!("`{}` needs a type", d.kind.keyword())));
    }
    let (autos, (xs, ty)) = el.with_auto_bound(|el| {
        let xs = el.elab_binders(&d.binders)?;
        let ty = match &d.ty {
            Some(t) => el.elab_type(t)?,
            None => el.fresh_type(),
        };
        Ok((xs, ty))
    })?;
    let xs: Vec<Expr> = autos.into_iter().chain(xs).collect();
    if needs_type || matches!(d.value, DeclValue::Equations(_)) {
        el.synthesize(true, span)?;
        if !el.errors.is_empty() {
            return Ok(());
        }
        if !el.check_unsolved(&ty, d.ty.as_ref().map_or(span, |t| t.span)) {
            return Ok(());
        }
    } else if d.ty.is_some() {
        // A given type is elaborated completely (numerals defaulted,
        // instances solved) before the body, as Lean's header elaboration.
        el.synthesize(true, span)?;
        if !el.errors.is_empty() {
            return Ok(());
        }
    }
    el.auto_bound_levels = false;
    if is_thm {
        let t = el.instantiate(&ty);
        if !el.meta.is_prop(&t).unwrap_or(true) {
            return Err(ElabError::new(
                d.ty.as_ref().map_or(span, |t| t.span),
                format!("type of theorem is not a proposition\n  {}", el.pp(&t)),
            ));
        }
    }
    let name = match name {
        Some(n) => Some(n),
        None if matches!(d.kind, DeclKind::Instance { .. }) => {
            let t = el.instantiate(&ty);
            let base = instance_name(&t);
            let ns = el.st.namespace().clone();
            let mut n = if ns.is_anon() { base.clone() } else { ns.append(&base) };
            let mut k = 1;
            while el.env().contains(&n) {
                k += 1;
                let b = Name::from(format!("{base}_{k}").as_str());
                n = if ns.is_anon() { b } else { ns.append(&b) };
            }
            Some(n)
        }
        None => None,
    };
    if (d.termination_by.is_some() || d.decreasing_by.is_some()) && matches!(d.kind, DeclKind::Theorem | DeclKind::Lemma) {
        return Err(ElabError::new(span, "`termination_by` / `decreasing_by` on theorems are not supported"));
    }
    if let DeclKind::Axiom = d.kind {
        if !matches!(d.value, DeclValue::None) {
            return Err(ElabError::new(span, "axioms cannot have a value"));
        }
        let used = used_variables(el, &vars, &[&ty]);
        let ty = el.meta.mk_pi_fvars(&xs, &ty).map_err(|e| el.merr(span, e))?;
        let ty = el.meta.mk_pi_fvars(&used, &ty).map_err(|e| el.merr(span, e))?;
        let (lparams, tys, _) = generalize_levels(el, &[ty], &[], &explicit);
        let name = name.ok_or_else(|| ElabError::new(span, "axiom needs a name"))?;
        out.decls.push(Declaration::Axiom { name, lparams, ty: tys[0].clone() });
        return Ok(());
    }
    // The function itself, for recursive calls. As in Lean (and
    // `mutual_core`), it is in scope *before* the signature's binders, so
    // a binder with the declaration's own name shadows it, in the body and
    // in every goal of its tactic blocks. Its type `Π xs, ty` mentions only
    // the section variables, which precede `xs`.
    let fty = el.meta.mk_pi_fvars(&xs, &ty).map_err(|e| el.merr(span, e))?;
    let len = el.meta.num_locals();
    let pos = xs.iter().filter_map(|x| x.as_fvar().and_then(|id| el.meta.lctx().position(id))).min().unwrap_or(len);
    let fname = name.clone().unwrap_or_else(|| Name::from("_example"));
    let f = el.meta.insert_local(pos, fname.clone(), BinderInfo::Default, fty);
    let f_id = f.as_fvar().expect("local");
    el.pending_consts.push((fname, f.clone()));
    let value = match &d.value {
        DeclValue::Term(t) => el.elab_term_ensuring(t, Some(&ty)),
        DeclValue::Equations(alts) => el.elab_equations(alts, &ty, span),
        DeclValue::Where(fields) => {
            let t = Term::new(TermKind::StructInst { base: None, fields: fields.clone() }, span);
            el.elab_term_ensuring(&t, Some(&ty))
        }
        DeclValue::None => Err(ElabError::new(span, format!("`{}` needs a value (`:= …`)", d.kind.keyword()))),
    };
    let value = match value {
        Ok(v) => v,
        Err(e) => {
            el.report(e);
            el.pending_consts.pop();
            el.meta.pop_locals_to(len + 1);
            el.meta.remove_local(f_id);
            return Ok(());
        }
    };
    el.synthesize(true, span)?;
    if !el.errors.is_empty() {
        return Ok(());
    }
    if !el.check_unsolved(&value, span) || !el.check_unsolved(&ty, span) {
        return Ok(());
    }
    let value = el.instantiate(&value);
    let pre_value = value.clone();
    el.brecon_used = false;
    let mut eq_def: Option<(Expr, Expr)> = None;
    let value = if crate::util::has_any_fvar(&value, &[f_id]) {
        let fspan = d.name.as_ref().map_or(span, |n| n.span);
        let hint = d.termination_by.as_ref().and_then(structural_hint);
        if let Some(h) = &hint {
            if d.decreasing_by.is_some() {
                return Err(ElabError::new(span, "`decreasing_by` cannot be used with `termination_by structural`"));
            }
            finish_recursive(el, &f, &xs, &ty, &value, fspan, Some(h)).map_err(|e| {
                ElabError::new(e.span, format!("{}\n(structural recursion was requested by `termination_by structural`)", e.msg))
            })?
        } else {
            let force_wf = d.termination_by.is_some() || d.decreasing_by.is_some();
            let structural = if force_wf { None } else { Some(finish_recursive(el, &f, &xs, &ty, &value, fspan, None)) };
            match structural {
                Some(Ok(v)) => v,
                Some(Err(e)) if el.tactics.is_none() => {
                    return Err(ElabError::new(e.span, format!("{}\n(well-founded recursion needs the tactic framework)", e.msg)));
                }
                structural => match el.wf_recursion(d, &f, &xs, &ty, fspan) {
                    Ok(wout) => {
                        if let Some(Err(e)) = &structural {
                            // Never fall back silently: the definition will not
                            // reduce by evaluation.
                            let fname = name.as_ref().map_or_else(|| "this definition".to_string(), |n| format!("`{n}`"));
                            out.infos.push((
                                fspan,
                                format!(
                                    "{fname} is compiled by well-founded recursion, so it does not reduce by evaluation (`decide`, `rfl`); use `termination_by` to make this explicit, or `termination_by structural x` to require structural recursion\n{}",
                                    e.msg
                                ),
                            ));
                        }
                        eq_def = Some(wout.eq_def);
                        wout.value
                    }
                    Err(we) => {
                        let msg = match structural {
                            Some(Err(e)) => format!("{}\n{}", e.msg, we.msg),
                            _ => format!("fail to show termination: {}", we.msg),
                        };
                        return Err(ElabError::new(we.span, msg));
                    }
                },
            }
        }
    } else {
        if d.termination_by.is_some() || d.decreasing_by.is_some() {
            return Err(ElabError::new(span, "unused `termination_by` / `decreasing_by`: the function is not recursive"));
        }
        value
    };
    // The unfolding equation of a definition by course-of-values structural
    // recursion: `∀ xs ys, f xs ys = …` (`f` the local), proved once `f` is
    // declared (see `Frontend::prove_eq_jobs`).
    let brec_stmt = if el.brecon_used && name.is_some() {
        unfold_stmt(el, &f, &xs, &pre_value).and_then(|t| el.meta.mk_pi_fvars(&xs, &t).ok())
    } else {
        None
    };
    // The unfolding equation of a well-founded definition: `∀ xs ys, f xs ys = …`
    // with `f` the local, abstracted like the definition.
    let eq_def = match eq_def {
        Some((t, p)) => {
            let t = el.meta.mk_pi_fvars(&xs, &t).map_err(|e| el.merr(span, e))?;
            let p = el.meta.mk_lambda_fvars(&xs, &p).map_err(|e| el.merr(span, e))?;
            Some((t, p))
        }
        None => None,
    };
    el.pending_consts.pop();
    el.meta.pop_locals_to(len + 1);
    el.meta.remove_local(f_id);
    let val = el.meta.mk_lambda_fvars(&xs, &value).map_err(|e| el.merr(span, e))?;
    let ty = el.meta.mk_pi_fvars(&xs, &ty).map_err(|e| el.merr(span, e))?;
    let used = used_variables(el, &vars, &[&ty, &val]);
    let val = el.meta.mk_lambda_fvars(&used, &val).map_err(|e| el.merr(span, e))?;
    let ty = el.meta.mk_pi_fvars(&used, &ty).map_err(|e| el.merr(span, e))?;
    let fconst_name = name.clone().unwrap_or_else(|| Name::from("_example"));
    let mut gen_tys = vec![ty];
    let mut gen_vals = vec![val];
    if let Some((t, p)) = &eq_def {
        // `f` ↦ `f used` (the constant's levels are fixed below).
        let fid = f.as_fvar().expect("local");
        let fc = Expr::apps(Expr::cnst(fconst_name.clone(), Vec::new()), used.iter().cloned());
        let subst = |e: &Expr| e.replace(&mut |s, _| (s.as_fvar() == Some(fid)).then(|| fc.clone()));
        let t = el.meta.mk_pi_fvars(&used, &subst(t)).map_err(|e| el.merr(span, e))?;
        let p = el.meta.mk_lambda_fvars(&used, &subst(p)).map_err(|e| el.merr(span, e))?;
        gen_tys.push(t);
        gen_vals.push(p);
    }
    if let Some(t) = &brec_stmt {
        let fid = f.as_fvar().expect("local");
        let fc = Expr::apps(Expr::cnst(fconst_name.clone(), Vec::new()), used.iter().cloned());
        let t = t.replace(&mut |s, _| (s.as_fvar() == Some(fid)).then(|| fc.clone()));
        let t = el.meta.mk_pi_fvars(&used, &t).map_err(|e| el.merr(span, e))?;
        gen_tys.push(t);
    }
    let (lparams, tys, vals) = generalize_levels(el, &gen_tys, &gen_vals, &explicit);
    let (ty, val) = (tys[0].clone(), vals[0].clone());
    let eq_def = if eq_def.is_some() {
        let lvls: Vec<Level> = lparams.iter().map(|n| Level::param(n.clone())).collect();
        let fix = |e: &Expr| {
            e.replace(&mut |s, _| match s.kind() {
                ExprKind::Const(c, _) if *c == fconst_name => Some(Expr::cnst(c.clone(), lvls.clone())),
                _ => None,
            })
        };
        Some((fix(&tys[1]), fix(&vals[1])))
    } else {
        None
    };
    if crate::util::has_expr_mvar(&ty) || crate::util::has_expr_mvar(&val) || ty.has_mvar() || val.has_mvar() {
        return Err(ElabError::new(span, "internal: metavariables left after elaboration"));
    }
    let Some(name) = name else {
        // `example`: check with the kernel, do not add.
        if let Err(e) = el.meta.kernel_check(&val, Some(&ty)) {
            return Err(ElabError::new(span, format!("(kernel) example rejected: {e}")));
        }
        return Ok(());
    };
    let eq_lparams = lparams.clone();
    if brec_stmt.is_some() && tys.len() == 2 {
        let lvls: Vec<Level> = lparams.iter().map(|n| Level::param(n.clone())).collect();
        let stmt = tys[1].replace(&mut |s, _| match s.kind() {
            ExprKind::Const(c, _) if *c == fconst_name => Some(Expr::cnst(c.clone(), lvls.clone())),
            _ => None,
        });
        if !crate::util::has_expr_mvar(&stmt) && !stmt.has_mvar() {
            out.eq_jobs.push((name.clone(), name.append(&Name::from("eq_def")), lparams.clone(), stmt));
        }
    }
    let decl = match &d.kind {
        DeclKind::Theorem | DeclKind::Lemma => Declaration::Theorem { name: name.clone(), lparams, ty, value: val },
        DeclKind::Opaque => Declaration::Opaque { name: name.clone(), lparams, ty, value: val },
        DeclKind::Abbrev => {
            out.reducible.push(name.clone());
            Declaration::Definition {
                name: name.clone(),
                lparams,
                ty,
                value: val,
                hint: Some(ReducibilityHint::Abbrev),
            }
        }
        DeclKind::Instance { priority } => {
            let prio = priority
                .as_ref()
                .and_then(|p| match &p.kind {
                    TermKind::Num(s) => syntax::lexer::numeral_value(s).and_then(|v| u32::try_from(v).ok()),
                    // Lean's named priorities.
                    TermKind::Ident { name, .. } => match name.dotted().as_str() {
                        "low" => Some(100),
                        "mid" => Some(500),
                        "default" => Some(1000),
                        "high" => Some(10000),
                        _ => None,
                    },
                    _ => None,
                })
                .unwrap_or(1000);
            out.instance = Some((name.clone(), prio));
            out.reducible.push(name.clone());
            Declaration::Definition { name: name.clone(), lparams, ty, value: val, hint: None }
        }
        _ => Declaration::Definition { name: name.clone(), lparams, ty, value: val, hint: None },
    };
    out.decls.push(decl);
    if let Some((t, p)) = eq_def {
        let eqn = name.append(&Name::from("eq_def"));
        out.decls.push(Declaration::Theorem { name: eqn.clone(), lparams: eq_lparams, ty: t, value: p });
        out.eqns.push((name, eqn));
    }
    Ok(())
}

/// Lean's `Name.cmp`: the prefixes are compared first, so `propext` comes
/// before `Classical.choice`, which comes before `Quot.sound`.
fn lean_name_cmp(a: &Name, b: &Name) -> std::cmp::Ordering {
    let (pa, pb) = (name_parts(a), name_parts(b));
    fn go(a: &[String], b: &[String]) -> std::cmp::Ordering {
        match (a.split_last(), b.split_last()) {
            (None, None) => std::cmp::Ordering::Equal,
            (None, Some(_)) => std::cmp::Ordering::Less,
            (Some(_), None) => std::cmp::Ordering::Greater,
            (Some((x, ra)), Some((y, rb))) => go(ra, rb).then_with(|| x.cmp(y)),
        }
    }
    go(&pa, &pb)
}

/// A numeric attribute argument (`@[default_instance 100]`).
fn attr_prio(args: &[syntax::TokenTree]) -> Option<u32> {
    match args.first()? {
        syntax::TokenTree::Leaf { text, .. } => text.parse().ok(),
        _ => None,
    }
}

fn st_vars(st: &State) -> Vec<syntax::Binder> {
    st.scope().variables.clone()
}

/// Structural recursion: open the binders of `ty` that the value
/// abstracts (equations), then eliminate `f`.
fn finish_recursive(
    el: &mut Elab,
    f: &Expr,
    xs: &[Expr],
    ty: &Expr,
    value: &Expr,
    span: Span,
    hint: Option<&StructuralHint>,
) -> Result<Expr, ElabError> {
    let len = el.meta.num_locals();
    let r = (|| {
        let mut ys = Vec::new();
        let mut t = el.instantiate(ty);
        let mut v = value.clone();
        // Open the result type's binders, but not past the arity of the
        // recursive calls (`| n+1 => g n` with `g : Nat → Nat → Nat`
        // recurses at arity 1, with motive `fun _ => Nat → Nat`).
        let fid = f.as_fvar().expect("local");
        let max_open = crate::structural::min_call_arity(value, fid).map(|k| k.saturating_sub(xs.len()));
        loop {
            if max_open.is_some_and(|k| ys.len() >= k) {
                break;
            }
            let w = el.whnf(&t);
            let ExprKind::Pi(n, bi, d, b) = w.kind() else {
                break;
            };
            let y = el.meta.push_local(n.clone(), *bi, d.clone());
            t = b.instantiate1(&y);
            v = crate::util::beta(&v, std::slice::from_ref(&y));
            ys.push(y);
        }
        let mut args = xs.to_vec();
        args.extend(ys.iter().cloned());
        let only = match hint {
            None => None,
            Some(h) => Some(h.position(el, &args, span)?),
        };
        let body = el.structural(f, &args, &v, &t, span, only)?;
        el.meta.mk_lambda_fvars(&ys, &body).map_err(|e| el.merr(span, e))
    })();
    el.meta.pop_locals_to(len);
    r
}

/// `Π ys, f xs ys = body ys` for the pre-definition `value` (over `xs`,
/// with the recursive function the local `f`), opening its leading `fun`s.
fn unfold_stmt(el: &mut Elab, f: &Expr, xs: &[Expr], value: &Expr) -> Option<Expr> {
    let len = el.meta.num_locals();
    let r = (|| {
        let mut ys = Vec::new();
        let mut v = value.clone();
        while let ExprKind::Lam(n, bi, d, b) = v.kind() {
            let y = el.meta.push_local(n.clone(), *bi, d.clone());
            v = b.instantiate1(&y);
            ys.push(y);
        }
        let lhs = Expr::apps(f.clone(), xs.iter().chain(&ys).cloned());
        let ty = el.meta.infer_type(&lhs).ok()?;
        let ty = el.instantiate(&ty);
        let lvl = el.meta.get_level(&ty).ok()?;
        let lvl = el.meta.instantiate_level_mvars(&lvl);
        let eq = Expr::apps(Expr::cnst(Name::from("Eq"), vec![lvl]), [ty, lhs, v]);
        el.meta.mk_pi_fvars(&ys, &eq).ok()
    })();
    el.meta.pop_locals_to(len);
    r
}

/// `termination_by structural x` (or `termination_by structural y z => y`,
/// naming trailing pattern-bound arguments): require structural recursion,
/// optionally on the argument `x`.
pub(crate) struct StructuralHint {
    binders: Vec<String>,
    arg: Option<(String, Span)>,
}

fn structural_hint(t: &Term) -> Option<StructuralHint> {
    let ident = |t: &Term| match &t.kind {
        TermKind::Ident { name, .. } if name.parts.len() == 1 => Some((name.parts[0].clone(), t.span)),
        _ => None,
    };
    match &t.kind {
        TermKind::Ident { .. } if ident(t).is_some_and(|(n, _)| n == "structural") => {
            Some(StructuralHint { binders: Vec::new(), arg: None })
        }
        TermKind::App { func, args } if ident(func).is_some_and(|(n, _)| n == "structural") && args.len() == 1 => {
            let syntax::Arg::Pos(a) = &args[0] else { return None };
            Some(StructuralHint { binders: Vec::new(), arg: Some(ident(a)?) })
        }
        TermKind::Fun { binders, body } => {
            let mut names = Vec::new();
            for b in binders {
                match b {
                    syntax::FunBinder::Binder(b) if b.ty.is_none() => names.extend(b.names.iter().map(|n| n.dotted())),
                    _ => return None,
                }
            }
            if names.first().map(String::as_str) != Some("structural") {
                return None;
            }
            names.remove(0);
            Some(StructuralHint { binders: names, arg: Some(ident(body)?) })
        }
        _ => None,
    }
}

impl StructuralHint {
    /// The position of the requested argument among `args` (`usize::MAX`
    /// for any argument).
    fn position(&self, el: &mut Elab, args: &[Expr], span: Span) -> Result<usize, ElabError> {
        let Some((x, xspan)) = &self.arg else {
            return Ok(usize::MAX);
        };
        if self.binders.len() > args.len() {
            return Err(ElabError::new(span, "`termination_by structural`: too many binders"));
        }
        let start = args.len() - self.binders.len();
        if let Some(k) = self.binders.iter().rposition(|b| b == x) {
            return Ok(start + k);
        }
        let found = args[..start].iter().rposition(|a| {
            a.as_fvar().and_then(|id| el.meta.lctx().get(id)).is_some_and(|d| d.name.to_string() == *x)
        });
        found.ok_or_else(|| {
            ElabError::new(*xspan, format!("`termination_by structural`: `{x}` is not an argument of the function"))
        })
    }
}

#[allow(dead_code)]
fn _is_info(c: &ConstantInfo) -> bool {
    matches!(c, ConstantInfo::Definition { .. })
}

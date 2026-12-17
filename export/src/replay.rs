//! Replay (EXPORT.md §9): read a file, add every declaration to a fresh
//! kernel environment in file order, compare the `EXPECTED` section, and
//! classify the axioms (§8.2).

use crate::read::{ExpectedConst, ReadError, ReadErrorKind, check_utf8, read_partial};
use kernel::env::{ConstantInfo, names};
use kernel::expr::{BinderInfo, ExprKind, Literal};
use kernel::level::LevelKind;
use kernel::{Declaration, Environment, Expr, Level, Name};
use std::fmt;

/// Replay options.
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// Strict mode (§8.2): a non-standard axiom makes the verdict `REJECT`.
    pub strict_axioms: bool,
    /// Do not compare the `EXPECTED` section (it is still read and
    /// validated).
    pub skip_expected: bool,
    /// The kernel's memory budget per checker, in units
    /// (`Environment::set_max_memory`; 0 keeps the kernel's default,
    /// DESIGN.md §7a). Raising it can only turn `RESOURCE` into a verdict.
    pub max_memory: u64,
}

/// The verdict class (§9.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Accept,
    Reject {
        line: usize,
        /// The offending declaration's name (`IND`: its first type; `QUOT`:
        /// `Quot`), or `None` for a malformed line.
        decl: Option<Name>,
        /// `Malformed`, `NonStandardAxiom`, or a kernel error code.
        code: String,
        msg: String,
    },
    Unsupported {
        line: usize,
        msg: String,
    },
    Resource {
        line: usize,
        msg: String,
    },
}

/// One `AX` line that was checked.
#[derive(Clone, Debug)]
pub struct AxiomUse {
    pub line: usize,
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    /// Matches one of the three standard axioms of §8.2.
    pub standard: bool,
}

/// A disagreement between an `X…` line and the replaying kernel (§10).
#[derive(Clone, Debug)]
pub struct Mismatch {
    pub line: usize,
    pub name: Name,
    pub msg: String,
}

/// The result of a replay.
#[derive(Clone, Debug)]
pub struct Verdict {
    pub outcome: Outcome,
    /// Number of declarations that were checked and added.
    pub decls_checked: usize,
    /// Every checked `AX` line, in file order.
    pub axioms: Vec<AxiomUse>,
    /// Expected-mismatches. Only computed when the outcome is `Accept`.
    pub mismatches: Vec<Mismatch>,
}

impl Verdict {
    pub fn is_accept(&self) -> bool {
        self.outcome == Outcome::Accept
    }
    /// The non-standard axioms, which the summary must list.
    pub fn nonstandard_axioms(&self) -> impl Iterator<Item = &AxiomUse> {
        self.axioms.iter().filter(|a| !a.standard)
    }
}

impl fmt::Display for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Outcome::Accept => write!(f, "ACCEPT"),
            Outcome::Reject { line, decl: Some(d), code, msg } => write!(f, "REJECT line {line} `{d}` {code}: {msg}"),
            Outcome::Reject { line, decl: None, code, msg } => write!(f, "REJECT line {line} {code}: {msg}"),
            Outcome::Unsupported { line, msg } => write!(f, "UNSUPPORTED line {line}: {msg}"),
            Outcome::Resource { line, msg } => write!(f, "RESOURCE line {line}: {msg}"),
        }
    }
}

impl fmt::Display for Verdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.outcome)?;
        if self.is_accept() {
            write!(f, " ({} declarations)", self.decls_checked)?;
        }
        for a in &self.axioms {
            let tag = if a.standard { "standard axiom" } else { "non-standard axiom" };
            write!(f, "\n{tag}: {} : {}", a.name, a.ty)?;
        }
        for m in &self.mismatches {
            write!(f, "\nexpected-mismatch line {}: `{}`: {}", m.line, m.name, m.msg)?;
        }
        Ok(())
    }
}

/// Replay with default options.
pub fn replay(text: &str) -> Verdict {
    replay_with(text, &Options::default()).0
}

/// Replay raw bytes (invalid UTF-8 is a malformed line).
pub fn replay_bytes(bytes: &[u8], opts: &Options) -> (Verdict, Environment) {
    match check_utf8(bytes) {
        Ok(text) => replay_with(text, opts),
        Err(e) => (
            Verdict { outcome: read_outcome(e), decls_checked: 0, axioms: Vec::new(), mismatches: Vec::new() },
            Environment::new(),
        ),
    }
}

fn read_outcome(e: ReadError) -> Outcome {
    match e.kind {
        ReadErrorKind::Malformed => Outcome::Reject { line: e.line, decl: None, code: "Malformed".into(), msg: e.msg },
        ReadErrorKind::Unsupported => Outcome::Unsupported { line: e.line, msg: e.msg },
        ReadErrorKind::Resource => Outcome::Resource { line: e.line, msg: e.msg },
    }
}

/// Replay and also return the environment that was built.
pub fn replay_with(text: &str, opts: &Options) -> (Verdict, Environment) {
    let (export, read_err) = read_partial(text);
    let mut env = Environment::new();
    if opts.max_memory != 0 {
        env.set_max_memory(opts.max_memory);
    }
    let mut v = Verdict { outcome: Outcome::Accept, decls_checked: 0, axioms: Vec::new(), mismatches: Vec::new() };
    for (d, &line) in export.decls.iter().zip(&export.decl_lines) {
        if uses_str_lit(d) {
            v.outcome = Outcome::Unsupported { line, msg: "string literals are not implemented".into() };
            return (v, env);
        }
        if let Err(e) = env.add(d.clone()) {
            // A kernel resource limit (`DeepRecursion`, `MemoryLimit`) is not a verdict
            // about the file (§9.1).
            v.outcome = if e.is_resource() {
                Outcome::Resource { line, msg: e.to_string() }
            } else {
                Outcome::Reject { line, decl: Some(d.name()), code: e.code().into(), msg: e.to_string() }
            };
            return (v, env);
        }
        // EXPORT.md §9.3: without `FEAT nested-inductive`, a nested occurrence
        // is a strict-positivity failure for every checker.
        if let Declaration::Inductive(_) = d
            && let Some(kernel::env::ConstantInfo::Inductive(iv)) = env.get(&d.name())
            && iv.nnested > 0
            && !export.features.iter().any(|f| f == "nested-inductive")
        {
            v.outcome = Outcome::Reject {
                line,
                decl: Some(d.name()),
                code: "NonPositive".into(),
                msg: "nested inductive without `FEAT nested-inductive`".into(),
            };
            return (v, env);
        }
        v.decls_checked += 1;
        if let Declaration::Axiom { name, lparams, ty } = d {
            let standard = is_standard_axiom(&env, name, lparams, ty);
            v.axioms.push(AxiomUse { line, name: name.clone(), lparams: lparams.clone(), ty: ty.clone(), standard });
            if !standard && opts.strict_axioms {
                v.outcome = Outcome::Reject {
                    line,
                    decl: Some(name.clone()),
                    code: "NonStandardAxiom".into(),
                    msg: format!("non-standard axiom `{name}` (strict mode)"),
                };
                return (v, env);
            }
        }
    }
    if let Some(e) = read_err {
        v.outcome = read_outcome(e);
        return (v, env);
    }
    if !opts.skip_expected {
        v.mismatches = compare_expected(&env, &export.expected);
    }
    (v, env)
}

fn uses_str_lit(d: &Declaration) -> bool {
    let has = |e: &Expr| {
        let mut found = false;
        e.for_each(&mut |s, _| {
            if matches!(s.kind(), ExprKind::Lit(Literal::Str(_))) {
                found = true;
            }
            !found
        });
        found
    };
    match d {
        Declaration::Axiom { ty, .. } => has(ty),
        Declaration::Definition { ty, value, .. }
        | Declaration::Theorem { ty, value, .. }
        | Declaration::Opaque { ty, value, .. } => has(ty) || has(value),
        Declaration::Inductive(ind) => ind.types.iter().any(|t| has(&t.ty) || t.ctors.iter().any(|c| has(&c.ty))),
        Declaration::QuotInit => false,
    }
}

// ---------------------------------------------------------------------------
// Comparison up to alpha-equivalence and renaming of level parameters.

/// Structural renaming of level parameters (no simplification, unlike
/// `Level::instantiate`, so `max u u` stays distinct from `u`).
fn rename_level(l: &Level, from: &[Name], to: &[Level]) -> Level {
    match l.kind() {
        LevelKind::Zero | LevelKind::MVar(_) => l.clone(),
        LevelKind::Succ(a) => rename_level(a, from, to).succ(),
        LevelKind::Max(a, b) => Level::max_core(&rename_level(a, from, to), &rename_level(b, from, to)),
        LevelKind::IMax(a, b) => Level::imax_core(&rename_level(a, from, to), &rename_level(b, from, to)),
        LevelKind::Param(n) => match from.iter().position(|p| p == n) {
            Some(i) => to[i].clone(),
            None => l.clone(),
        },
    }
}

fn rename_expr(e: &Expr, from: &[Name], to: &[Level]) -> Expr {
    if !e.has_lparam() || from.iter().zip(to).all(|(f, t)| matches!(t.kind(), LevelKind::Param(p) if p == f)) {
        return e.clone();
    }
    e.replace(&mut |s, _| {
        if !s.has_lparam() {
            return Some(s.clone());
        }
        match s.kind() {
            ExprKind::Sort(l) => Some(Expr::sort(rename_level(l, from, to))),
            ExprKind::Const(n, ls) => {
                Some(Expr::cnst(n.clone(), ls.iter().map(|l| rename_level(l, from, to)).collect::<Vec<_>>()))
            }
            _ => None,
        }
    })
}

/// Every level parameter in `e` is among `lparams`.
fn params_declared(e: &Expr, lparams: &[Name]) -> bool {
    if !e.has_lparam() {
        return true;
    }
    let mut ok = true;
    e.for_each(&mut |s, _| {
        if !ok || !s.has_lparam() {
            return false;
        }
        match s.kind() {
            ExprKind::Sort(l) => ok &= l.undeclared_param(lparams).is_none(),
            ExprKind::Const(_, ls) => ok &= ls.iter().all(|l| l.undeclared_param(lparams).is_none()),
            _ => {}
        }
        true
    });
    ok
}

/// `a` (with level parameters `alps`) and `b` (with `blps`) are
/// alpha-equivalent after renaming `alps` to `blps` by position.
fn same_term(a: &Expr, alps: &[Name], b: &Expr, blps: &[Name]) -> bool {
    if alps.len() != blps.len() || !params_declared(a, alps) || !params_declared(b, blps) {
        return false;
    }
    let to: Vec<Level> = blps.iter().map(|p| Level::param(p.clone())).collect();
    rename_expr(a, alps, &to) == *b
}

fn compare_expected(env: &Environment, xs: &[ExpectedConst]) -> Vec<Mismatch> {
    let mut out = Vec::new();
    for x in xs {
        let name = x.info.name().clone();
        let mut bad = |msg: String| out.push(Mismatch { line: x.line, name: name.clone(), msg });
        let Some(k) = env.get(&name) else {
            bad("no such constant in the replayed environment".into());
            continue;
        };
        let (xl, kl) = (x.info.lparams(), k.lparams());
        if xl.len() != kl.len() {
            bad(format!("{} level parameters, kernel has {}", xl.len(), kl.len()));
            continue;
        }
        if !same_term(x.info.ty(), xl, k.ty(), kl) {
            bad(format!("type differs: expected {}, kernel has {}", x.info.ty(), k.ty()));
        }
        let mut field = |what: &str, a: String, b: String| {
            if a != b {
                out.push(Mismatch { line: x.line, name: name.clone(), msg: format!("{what}: expected {a}, kernel has {b}") });
            }
        };
        match (&x.info, k) {
            (ConstantInfo::Inductive(a), ConstantInfo::Inductive(b)) => {
                field("nparams", a.nparams.to_string(), b.nparams.to_string());
                field("nindices", a.nindices.to_string(), b.nindices.to_string());
                field("all", format!("{:?}", a.all), format!("{:?}", b.all));
                field("ctors", format!("{:?}", a.ctors), format!("{:?}", b.ctors));
                field("is_rec", a.is_rec.to_string(), b.is_rec.to_string());
                field("is_reflexive", a.is_reflexive.to_string(), b.is_reflexive.to_string());
                field("is_prop", a.is_prop.to_string(), b.is_prop.to_string());
            }
            (ConstantInfo::Constructor(a), ConstantInfo::Constructor(b)) => {
                field("induct", a.induct.to_string(), b.induct.to_string());
                field("cidx", a.cidx.to_string(), b.cidx.to_string());
                field("nparams", a.nparams.to_string(), b.nparams.to_string());
                field("nfields", a.nfields.to_string(), b.nfields.to_string());
            }
            (ConstantInfo::Recursor(a), ConstantInfo::Recursor(b)) => {
                field("all", format!("{:?}", a.all), format!("{:?}", b.all));
                field("induct", a.induct.to_string(), b.induct.to_string());
                field("nparams", a.nparams.to_string(), b.nparams.to_string());
                field("nindices", a.nindices.to_string(), b.nindices.to_string());
                field("nmotives", a.nmotives.to_string(), b.nmotives.to_string());
                field("nminors", a.nminors.to_string(), b.nminors.to_string());
                field("k", a.k.to_string(), b.k.to_string());
                field("number of rules", a.rules.len().to_string(), b.rules.len().to_string());
                for (i, (ra, rb)) in a.rules.iter().zip(&b.rules).enumerate() {
                    field(&format!("rule {i} constructor"), ra.ctor.to_string(), rb.ctor.to_string());
                    field(&format!("rule {i} nfields"), ra.nfields.to_string(), rb.nfields.to_string());
                    if !same_term(&ra.rhs, xl, &rb.rhs, kl) {
                        field(&format!("rule {i} rhs"), ra.rhs.to_string(), rb.rhs.to_string());
                    }
                }
            }
            (ConstantInfo::Quot { kind: a, .. }, ConstantInfo::Quot { kind: b, .. }) => {
                field("quotient kind", format!("{a:?}"), format!("{b:?}"));
            }
            (a, b) => field("kind of constant", kind_name(a).into(), kind_name(b).into()),
        }
    }
    out
}

fn kind_name(c: &ConstantInfo) -> &'static str {
    match c {
        ConstantInfo::Axiom(_) => "axiom",
        ConstantInfo::Definition { .. } => "definition",
        ConstantInfo::Theorem { .. } => "theorem",
        ConstantInfo::Opaque { .. } => "opaque",
        ConstantInfo::Quot { .. } => "quotient constant",
        ConstantInfo::Inductive(_) => "inductive type",
        ConstantInfo::Constructor(_) => "constructor",
        ConstantInfo::Recursor(_) => "recursor",
    }
}

// ---------------------------------------------------------------------------
// Standard axioms (§8.2).

mod reference {
    use super::*;

    pub fn n(s: &str) -> Name {
        Name::from(s)
    }
    pub fn u() -> Level {
        Level::param(n("u"))
    }
    fn c(s: &str, ls: &[Level]) -> Expr {
        Expr::cnst(n(s), ls.to_vec())
    }
    fn b(i: u32) -> Expr {
        Expr::bvar(i)
    }
    fn app(f: Expr, args: &[Expr]) -> Expr {
        Expr::apps(f, args.iter().cloned())
    }
    fn pi(x: &str, bi: BinderInfo, t: Expr, body: Expr) -> Expr {
        Expr::pi(n(x), bi, t, body)
    }
    const I: BinderInfo = BinderInfo::Implicit;
    const D: BinderInfo = BinderInfo::Default;

    /// `{α : Sort u} → α → α → Prop`
    pub fn eq_ty() -> Expr {
        pi("α", I, Expr::sort(u()), Expr::arrow(b(0), Expr::arrow(b(0), Expr::prop())))
    }
    /// `{α : Sort u} → (a : α) → @Eq.{u} α a a`
    pub fn eq_refl_ty() -> Expr {
        pi("α", I, Expr::sort(u()), pi("a", D, b(0), app(c("Eq", &[u()]), &[b(1), b(0), b(0)])))
    }
    /// `Prop → Prop → Prop`
    pub fn iff_ty() -> Expr {
        Expr::arrow(Expr::prop(), Expr::arrow(Expr::prop(), Expr::prop()))
    }
    /// `{a b : Prop} → (a → b) → (b → a) → Iff a b`
    pub fn iff_intro_ty() -> Expr {
        pi(
            "a",
            I,
            Expr::prop(),
            pi(
                "b",
                I,
                Expr::prop(),
                pi("mp", D, Expr::arrow(b(1), b(0)), pi("mpr", D, Expr::arrow(b(1), b(2)), app(c("Iff", &[]), &[b(3), b(2)]))),
            ),
        )
    }
    /// `Sort u → Prop`
    pub fn nonempty_ty() -> Expr {
        Expr::arrow(Expr::sort(u()), Expr::prop())
    }
    /// `{α : Sort u} → α → Nonempty.{u} α`
    pub fn nonempty_intro_ty() -> Expr {
        pi("α", I, Expr::sort(u()), Expr::arrow(b(0), app(c("Nonempty", &[u()]), &[b(0)])))
    }
    /// `∀ {a b : Prop}, Iff a b → @Eq.{1} Prop a b`
    pub fn propext_ty() -> Expr {
        pi(
            "a",
            I,
            Expr::prop(),
            pi(
                "b",
                I,
                Expr::prop(),
                Expr::arrow(app(c("Iff", &[]), &[b(1), b(0)]), app(c("Eq", &[Level::one()]), &[Expr::prop(), b(1), b(0)])),
            ),
        )
    }
    /// `{α : Sort u} → Nonempty.{u} α → α`
    pub fn choice_ty() -> Expr {
        pi("α", I, Expr::sort(u()), Expr::arrow(app(c("Nonempty", &[u()]), &[b(0)]), b(0)))
    }
    /// `∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b →
    ///   @Eq.{max 1 u} (@Quot.{u} α r) (@Quot.mk.{u} α r a) (@Quot.mk.{u} α r b)`
    pub fn quot_sound_ty() -> Expr {
        let quot = |a: Expr, r: Expr| app(c("Quot", &[u()]), &[a, r]);
        let mk = |a: Expr, r: Expr, x: Expr| app(c("Quot.mk", &[u()]), &[a, r, x]);
        let eq_lvl = Level::max_core(&Level::one(), &u());
        // Under α r a b: α = #3, r = #2, a = #1, b = #0.
        let concl = app(c("Eq", &[eq_lvl]), &[quot(b(3), b(2)), mk(b(3), b(2), b(1)), mk(b(3), b(2), b(0))]);
        pi(
            "α",
            I,
            Expr::sort(u()),
            pi(
                "r",
                I,
                Expr::arrow(b(0), Expr::arrow(b(0), Expr::prop())),
                pi("a", I, b(1), pi("b", I, b(2), Expr::arrow(app(b(2), &[b(1), b(0)]), concl))),
            ),
        )
    }
}

/// `name` is an inductive alone in its block with exactly the given shape.
fn inductive_matches(env: &Environment, name: &str, lps: &[Name], nparams: u32, ty: &Expr, ctors: &[(&str, Expr)]) -> bool {
    let Some(ConstantInfo::Inductive(iv)) = env.get(&Name::from(name)) else { return false };
    let ok = iv.all.len() == 1
        && iv.nparams == nparams
        && same_term(&iv.cval.ty, &iv.cval.lparams, ty, lps)
        && iv.ctors.len() == ctors.len();
    ok && iv.ctors.iter().zip(ctors).all(|(cn, (rn, rty))| {
        *cn == Name::from(*rn)
            && matches!(env.get(cn), Some(ConstantInfo::Constructor(cv)) if same_term(&cv.cval.ty, &cv.cval.lparams, rty, lps))
    })
}

fn eq_ok(env: &Environment) -> bool {
    inductive_matches(env, "Eq", &[reference::n("u")], 2, &reference::eq_ty(), &[("Eq.refl", reference::eq_refl_ty())])
}

/// §8.2: name, statement and the shapes of the constants it uses.
pub fn is_standard_axiom(env: &Environment, name: &Name, lparams: &[Name], ty: &Expr) -> bool {
    let u = [reference::n("u")];
    let is = |s: &str| *name == Name::from(s);
    if is("propext") {
            same_term(ty, lparams, &reference::propext_ty(), &[])
                && eq_ok(env)
                && inductive_matches(env, "Iff", &[], 2, &reference::iff_ty(), &[("Iff.intro", reference::iff_intro_ty())])
    } else if is("Classical.choice") {
            same_term(ty, lparams, &reference::choice_ty(), &u)
                && inductive_matches(
                    env,
                    "Nonempty",
                    &u,
                    1,
                    &reference::nonempty_ty(),
                    &[("Nonempty.intro", reference::nonempty_intro_ty())],
                )
    } else if is("Quot.sound") {
            same_term(ty, lparams, &reference::quot_sound_ty(), &u)
                && eq_ok(env)
                && matches!(env.get(&names::quot()), Some(ConstantInfo::Quot { .. }))
                && matches!(env.get(&names::quot_mk()), Some(ConstantInfo::Quot { .. }))
    } else {
        false
    }
}

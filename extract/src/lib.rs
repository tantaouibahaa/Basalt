//! `basalt-extract`: translate elaborated Basalt definitions into Rust.
//!
//! The input is a kernel [`Environment`] (the definitions exactly as the
//! kernel checked them, after elaboration: `match` compiled to recursors,
//! structural recursion to `T.rec` and `T.brecOn`), and a list of root
//! constants. The output is one Rust module over the runtime of
//! `refcheck/src/rt.rs`, with call-by-need evaluation:
//!
//! * a definition `c := fun x₁ … xₖ => b` becomes `fn dN(x₁: Th, …, xₖ: Th)
//!   -> V` (a definition without leading abstractions becomes a value
//!   computed once);
//! * every argument is passed unevaluated (a thunk, [`rt::lazy`]), so an
//!   argument is evaluated when, and only if, it is needed, as in the
//!   kernel's evaluation by `decide`;
//! * a constructor application becomes a constructor value (its tag is the
//!   constructor's position in its type, its parameters are dropped);
//! * a recursor becomes `fn rN(a: Vec<Th>) -> V`, which evaluates the major
//!   premise and continues with the right-hand side of the kernel's iota
//!   rule for its constructor (`RecursorRule::rhs`), translated like any
//!   other term;
//! * `Nat` values are numbers: `Nat.zero`, `Nat.succ` and literals build
//!   them, `Nat.rec` takes them apart, and the sixteen operations the
//!   kernel accelerates (DESIGN.md §9a) are computed on numbers when, and
//!   only when, the kernel accelerates them in this environment (their
//!   definitions are exactly the reference bodies);
//! * types and proofs are erased: inductive types, theorems, axioms whose
//!   type is a proposition, definitions whose type is a type former, sorts
//!   and function types become [`V::Erased`] values, never inspected. The
//!   recursor of an inductive proposition does not evaluate its major
//!   premise: with one constructor (subsingleton elimination: `Eq`, `And`,
//!   `Acc`, …) it continues with that constructor, its fields read from the
//!   recursor's indices where they occur there and erased otherwise (they
//!   are proofs, or the motive is a proposition); with none (`False`) it
//!   is unreachable; with several (`Or`) the motive is a proposition and the
//!   result is erased.
//!
//! Anything outside this subset is refused ([`Refusal`]): quotients
//! (`Quot.mk`, `Quot.lift`, `Quot.ind` in computational positions), opaque
//! constants, axioms whose type is not a proposition, string literals,
//! metavariables and free variables, and over-applied constructors.
//!
//! [`V::Erased`]: ../basalt_refcheck/rt/enum.V.html
//! [`rt::lazy`]: ../basalt_refcheck/rt/fn.lazy.html

#![forbid(unsafe_code)]

use kernel::env::{ConstantInfo, InductiveVal, RecursorVal};
use kernel::nat::NatOp;
use kernel::{BinderInfo, Environment, Expr, ExprKind, Level, Literal, Name, TypeChecker};
use std::collections::{HashMap, VecDeque};
use std::fmt::Write as _;
use std::path::Path;

/// Why a constant cannot be extracted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    /// The constant being translated.
    pub constant: String,
    pub msg: String,
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "cannot extract `{}`: {}", self.constant, self.msg)
    }
}

type R<T> = Result<T, Refusal>;

/// What a referenced constant translates to.
#[derive(Clone, Debug)]
enum Item {
    /// A type, a type former or a proof.
    Erased,
    /// A definition with `arity` leading abstractions: `dN`, and `vN()` as a
    /// function value; with no abstraction, `dN()` returns the shared value.
    Def { id: usize, arity: usize },
    /// A constructor: tag, parameters, fields; `nat` for `Nat.zero` (0) and
    /// `Nat.succ` (1).
    Ctor { tag: u32, np: usize, nf: usize, nat: Option<u32> },
    /// A recursor taking `nargs` arguments up to its major premise.
    Rec { id: usize, nargs: usize },
    /// An accelerated Nat operation (its position in `rt::NAT_OPS`).
    NatOp { op: usize, arity: usize },
}

/// A compilation unit waiting to be emitted.
enum Pending {
    Def(Name, usize),
    Rec(Name, usize),
}

/// An argument: a term in the current context.
type Arg = Expr;

/// The translation of a set of roots.
pub struct Extractor<'a> {
    env: &'a Environment,
    items: HashMap<Name, Item>,
    pending: VecDeque<Pending>,
    next_id: usize,
    /// Inductive types whose constructors appear, in order of appearance.
    inds: Vec<Name>,
    out: String,
    /// The constant being translated (for refusals).
    current: String,
    /// Fresh variable counter (per function).
    fresh: usize,
}

/// Rust variable names for the bound variables in scope (`last` = index 0).
type Cx = Vec<String>;

fn name_str(n: &Name) -> String {
    n.to_string()
}

/// The constant's type ends in a sort after its Pi binders: it is a type or
/// a type former.
fn is_type_former(ty: &Expr) -> bool {
    let mut t = ty;
    while let ExprKind::Pi(_, _, _, b) = t.kind() {
        t = b;
    }
    matches!(t.kind(), ExprKind::Sort(_))
}

/// Strip `n` leading abstractions.
fn strip_lams(e: &Expr, n: usize) -> Option<&Expr> {
    let mut e = e;
    for _ in 0..n {
        match e.kind() {
            ExprKind::Lam(_, _, _, b) => e = b,
            _ => return None,
        }
    }
    Some(e)
}

fn lam_arity(e: &Expr) -> usize {
    let mut k = 0;
    let mut e = e;
    while let ExprKind::Lam(_, _, _, b) = e.kind() {
        k += 1;
        e = b;
    }
    k
}

/// The type of `e`'s `i`-th leading binder.
fn param_type(e: &Expr, i: usize) -> &Expr {
    match strip_lams(e, i).map(Expr::kind) {
        Some(ExprKind::Lam(_, _, t, _)) => t,
        _ => unreachable!("fewer binders than counted"),
    }
}

/// `body` under the first `n` binders of `like`.
fn wrap(like: &Expr, n: usize, body: Expr) -> Expr {
    if n == 0 {
        return body;
    }
    match like.kind() {
        ExprKind::Lam(x, bi, t, b) => Expr::lam(x.clone(), *bi, t.clone(), wrap(b, n - 1, body)),
        _ => unreachable!("fewer binders than counted"),
    }
}

/// The universe arguments of a constant.
fn const_levels(e: &Expr) -> &[Level] {
    match e.kind() {
        ExprKind::Const(_, ls) => ls,
        _ => &[],
    }
}

/// The loose bound variables of `e` (as indices relative to `e`'s context).
fn loose_bvars(e: &Expr) -> Vec<u32> {
    let mut out = Vec::new();
    if !e.has_loose_bvars() {
        return out;
    }
    e.for_each(&mut |s, d| {
        if s.loose_bvar_range() <= d {
            return false;
        }
        if let ExprKind::BVar(i) = s.kind()
            && *i >= d
        {
            out.push(*i - d);
        }
        true
    });
    out.sort_unstable();
    out.dedup();
    out
}

impl<'a> Extractor<'a> {
    pub fn new(env: &'a Environment) -> Self {
        Extractor {
            env,
            items: HashMap::new(),
            pending: VecDeque::new(),
            next_id: 0,
            inds: Vec::new(),
            out: String::new(),
            current: String::new(),
            fresh: 0,
        }
    }

    fn refuse<T>(&self, msg: impl Into<String>) -> R<T> {
        Err(Refusal {
            constant: self.current.clone(),
            msg: msg.into(),
        })
    }

    fn get(&self, n: &Name) -> R<&'a ConstantInfo> {
        match self.env.get(n) {
            Some(c) => Ok(c),
            None => self.refuse(format!("unknown constant `{n}`")),
        }
    }

    fn ind(&self, n: &Name) -> R<&'a InductiveVal> {
        match self.get(n)? {
            ConstantInfo::Inductive(v) => Ok(v),
            _ => self.refuse(format!("`{n}` is not an inductive type")),
        }
    }

    fn note_ind(&mut self, n: &Name) {
        if !self.inds.contains(n) {
            self.inds.push(n.clone());
        }
    }

    fn fresh_id(&mut self) -> usize {
        self.next_id += 1;
        self.next_id - 1
    }

    /// The type is a proposition (checked by the kernel's type checker).
    fn is_prop_type(&self, lparams: &[Name], ty: &Expr) -> bool {
        let mut tc = TypeChecker::new(self.env, lparams);
        matches!(tc.is_prop(ty), Ok(true))
    }

    /// Classify a constant the first time it is referenced.
    fn item(&mut self, n: &Name) -> R<Item> {
        if let Some(it) = self.items.get(n) {
            return Ok(it.clone());
        }
        let it = match FAST.iter().find(|(slow, ..)| *slow == name_str(n)) {
            Some((_, fast, thm)) => {
                let fast = Name::from_dotted(fast);
                self.check_equal(n, &fast, &Name::from_dotted(thm))?;
                self.item(&fast)?
            }
            None => self.classify(n)?,
        };
        self.items.insert(n.clone(), it.clone());
        Ok(it)
    }

    fn classify(&mut self, n: &Name) -> R<Item> {
        let ci = self.get(n)?;
        Ok(match ci {
            ConstantInfo::Inductive(_) | ConstantInfo::Theorem { .. } => Item::Erased,
            ConstantInfo::Axiom(cv) => {
                if is_type_former(&cv.ty) || self.is_prop_type(&cv.lparams, &cv.ty) {
                    Item::Erased
                } else {
                    return self.refuse(format!("axiom `{n}` is not a proposition"));
                }
            }
            ConstantInfo::Quot { cval, .. } => {
                if is_type_former(&cval.ty) || self.is_prop_type(&cval.lparams, &cval.ty) {
                    Item::Erased
                } else {
                    return self.refuse(format!("quotients are not supported (`{n}`)"));
                }
            }
            ConstantInfo::Opaque { cval, .. } => {
                if is_type_former(&cval.ty) || self.is_prop_type(&cval.lparams, &cval.ty) {
                    Item::Erased
                } else {
                    return self.refuse(format!("opaque constant `{n}` has no value to run"));
                }
            }
            ConstantInfo::Definition { cval, value, .. } => {
                if is_type_former(&cval.ty) {
                    Item::Erased
                } else if let Some(op) = NatOp::from_name(n)
                    && self.env.extensions().nat_op(op)
                {
                    if op.returns_bool() {
                        self.check_bool()?;
                    }
                    Item::NatOp {
                        op: NatOp::ALL.iter().position(|o| *o == op).expect("op"),
                        arity: op.arity(),
                    }
                } else {
                    let id = self.fresh_id();
                    let arity = lam_arity(value);
                    self.pending.push_back(Pending::Def(n.clone(), id));
                    Item::Def { id, arity }
                }
            }
            ConstantInfo::Constructor(cv) => {
                let ind = self.ind(&cv.induct)?;
                if ind.is_prop {
                    Item::Erased
                } else {
                    let nat = if cv.induct == Name::from("Nat") {
                        if !self.env.extensions().nat {
                            return self.refuse("`Nat` does not have the standard shape");
                        }
                        Some(cv.cidx)
                    } else {
                        None
                    };
                    self.note_ind(&cv.induct.clone());
                    Item::Ctor {
                        tag: cv.cidx,
                        np: cv.nparams as usize,
                        nf: cv.nfields as usize,
                        nat,
                    }
                }
            }
            ConstantInfo::Recursor(rv) => {
                let id = self.fresh_id();
                self.pending.push_back(Pending::Rec(n.clone(), id));
                Item::Rec {
                    id,
                    nargs: rv.major_idx() as usize + 1,
                }
            }
        })
    }

    /// `thm` is a theorem of the environment that says
    /// `slow x… = fast x…` for all arguments.
    fn check_equal(&self, slow: &Name, fast: &Name, thm: &Name) -> R<()> {
        let refuse = || self.refuse(format!("`{thm}` does not prove that `{slow}` and `{fast}` are equal"));
        let (ConstantInfo::Definition { cval: s, value, .. }, ConstantInfo::Theorem { cval: t, .. }) =
            (self.get(slow)?, self.get(thm)?)
        else {
            return refuse();
        };
        let k = lam_arity(value);
        let mut ty = &t.ty;
        for _ in 0..k {
            let ExprKind::Pi(_, _, _, b) = ty.kind() else { return refuse() };
            ty = b;
        }
        let xs = || (0..u32::try_from(k).expect("arity")).rev().map(Expr::bvar);
        let side = |n: &Name| Expr::apps(Expr::cnst(n.clone(), vec![]), xs());
        let args = ty.get_app_args();
        let eq = matches!(ty.get_app_fn().kind(), ExprKind::Const(c, _) if *c == Name::from("Eq"));
        if !s.lparams.is_empty() || !eq || args.len() != 3 || args[1] != side(slow) || args[2] != side(fast) {
            return refuse();
        }
        Ok(())
    }

    /// `rt::bool` builds `Bool.false` and `Bool.true` with tags 0 and 1.
    fn check_bool(&self) -> R<()> {
        for (c, tag) in [("Bool.false", 0), ("Bool.true", 1)] {
            match self.env.get(&Name::from_dotted(c)) {
                Some(ConstantInfo::Constructor(cv)) if cv.cidx == tag && cv.nfields == 0 => {}
                _ => return self.refuse(format!("`{c}` is not constructor {tag} of `Bool`")),
            }
        }
        Ok(())
    }

    fn var(&mut self) -> String {
        self.fresh += 1;
        format!("x{}", self.fresh)
    }

    fn bvar<'c>(&self, cx: &'c Cx, i: u32) -> R<&'c String> {
        match cx.len().checked_sub(i as usize + 1) {
            Some(k) => Ok(&cx[k]),
            None => self.refuse("loose bound variable"),
        }
    }

    /// `{ let a = a.clone(); … ` for the variables `e` mentions.
    fn captures(&self, e: &Expr, cx: &Cx) -> R<String> {
        let mut s = String::from("{ ");
        for i in loose_bvars(e) {
            let v = self.bvar(cx, i)?;
            let _ = write!(s, "let {v} = {v}.clone(); ");
        }
        Ok(s)
    }

    /// A thunk of `e` (type `Th`).
    fn th(&mut self, e: &Expr, cx: &mut Cx) -> R<String> {
        Ok(match e.kind() {
            ExprKind::BVar(i) => format!("{}.clone()", self.bvar(cx, *i)?),
            ExprKind::Sort(_) | ExprKind::Pi(..) => "rt::erased()".into(),
            ExprKind::Lit(Literal::Nat(_)) | ExprKind::Lam(..) => format!("rt::val({})", self.val(e, cx)?),
            ExprKind::Const(n, _) => match self.item(n)? {
                Item::Erased => "rt::erased()".into(),
                Item::Def { id, arity: 0 } => format!("k{id}()"),
                _ => format!("rt::val({})", self.val(e, cx)?),
            },
            _ => {
                if let ExprKind::Const(n, _) = e.get_app_fn().kind()
                    && matches!(self.item(n)?, Item::Erased)
                {
                    return Ok("rt::erased()".into());
                }
                let caps = self.captures(e, cx)?;
                let body = self.val(e, cx)?;
                format!("{caps}rt::lazy(move || {body}) }}")
            }
        })
    }

    fn arg_th(&mut self, a: Arg, cx: &mut Cx) -> R<String> {
        self.th(&a, cx)
    }

    fn arg_val(&mut self, a: Arg, cx: &mut Cx) -> R<String> {
        self.val(&a, cx)
    }

    fn ths(&mut self, args: Vec<Arg>, cx: &mut Cx) -> R<Vec<String>> {
        args.into_iter().map(|a| self.arg_th(a, cx)).collect()
    }

    /// `rt::apply(f, vec![args])`, or `f` without arguments.
    fn apply(&mut self, f: String, args: Vec<Arg>, cx: &mut Cx) -> R<String> {
        if args.is_empty() {
            return Ok(f);
        }
        let ths = self.ths(args, cx)?;
        Ok(format!("rt::apply({f}, vec![{}])", ths.join(", ")))
    }

    /// The value of `e` (type `V`).
    fn val(&mut self, e: &Expr, cx: &mut Cx) -> R<String> {
        match e.kind() {
            ExprKind::BVar(i) => Ok(format!("{}.get()", self.bvar(cx, *i)?)),
            ExprKind::Sort(_) | ExprKind::Pi(..) => Ok("V::Erased".into()),
            ExprKind::Lit(Literal::Nat(n)) => {
                if !self.env.extensions().nat {
                    return self.refuse("a Nat literal without the standard `Nat`");
                }
                Ok(match u64::try_from(&**n) {
                    Ok(s) => format!("rt::nat({s})"),
                    Err(_) => format!("rt::nat_dec(\"{n}\")"),
                })
            }
            ExprKind::Lit(Literal::Str(_)) => self.refuse("string literals are not supported"),
            ExprKind::FVar(_) => self.refuse("free variable"),
            ExprKind::MVar(_) => self.refuse("metavariable"),
            ExprKind::Lam(..) => {
                let k = lam_arity(e);
                let caps = self.captures(e, cx)?;
                let body = strip_lams(e, k).expect("arity");
                let mut binds = String::new();
                for j in 0..k {
                    let v = self.var();
                    let _ = write!(binds, "let {v} = a[{j}].clone(); ");
                    cx.push(v);
                }
                let b = self.val(body, cx);
                cx.truncate(cx.len() - k);
                Ok(format!("{caps}rt::fun({k}, move |a: &[Th]| {{ {binds}{} }}) }}", b?))
            }
            ExprKind::Let(_, _, v, b) => {
                let t = self.th(v, cx)?;
                let x = self.var();
                cx.push(x.clone());
                let body = self.val(b, cx);
                cx.pop();
                Ok(format!("{{ let {x} = {t}; {} }}", body?))
            }
            ExprKind::Proj(s, i, x) => {
                let ind = self.ind(s)?;
                if ind.is_prop {
                    return Ok("V::Erased".into());
                }
                let v = self.val(x, cx)?;
                Ok(format!("rt::proj(&{v}, {i})"))
            }
            ExprKind::Const(..) | ExprKind::App(..) => {
                let (f, args) = e.get_app_fn_args();
                self.spine(f, args, cx)
            }
        }
    }

    /// The value of `f args`.
    fn spine(&mut self, f: &Expr, mut args: Vec<Arg>, cx: &mut Cx) -> R<String> {
        match f.kind() {
            ExprKind::Lam(_, _, _, body) if !args.is_empty() => {
                let a = args.remove(0);
                let t = self.arg_th(a, cx)?;
                let x = self.var();
                cx.push(x.clone());
                let r = self.spine(body, args, cx);
                cx.pop();
                Ok(format!("{{ let {x} = {t}; {} }}", r?))
            }
            ExprKind::App(..) => {
                let (g, mut first) = f.get_app_fn_args();
                let mut all: Vec<Arg> = std::mem::take(&mut first);
                all.extend(args);
                self.spine(g, all, cx)
            }
            ExprKind::Const(n, _) => {
                let item = self.item(n)?;
                self.const_app(n, item, args, cx)
            }
            ExprKind::Sort(_) | ExprKind::Pi(..) => Ok("V::Erased".into()),
            _ => {
                let h = self.val(f, cx)?;
                self.apply(h, args, cx)
            }
        }
    }

    fn const_app(&mut self, n: &Name, item: Item, mut args: Vec<Arg>, cx: &mut Cx) -> R<String> {
        match item {
            Item::Erased => Ok("V::Erased".into()),
            Item::Def { id, arity: 0 } => self.apply(format!("d{id}()"), args, cx),
            Item::Def { id, arity } => {
                if args.len() >= arity {
                    let rest = args.split_off(arity);
                    let ths = self.ths(args, cx)?;
                    self.apply(format!("d{id}({})", ths.join(", ")), rest, cx)
                } else {
                    self.apply(format!("v{id}()"), args, cx)
                }
            }
            Item::Ctor { tag, np, nf, nat } => {
                let n_all = np + nf;
                if args.len() > n_all {
                    return self.refuse(format!("constructor `{n}` applied to too many arguments"));
                }
                if args.len() < n_all {
                    let f = match nat {
                        Some(1) => "rt::succ_fn()".to_string(),
                        _ => format!("rt::ctor_fn({tag}, {np}, {nf})"),
                    };
                    return self.apply(f, args, cx);
                }
                match nat {
                    Some(0) => Ok("rt::nat(0)".into()),
                    Some(_) => {
                        let a = args.pop().expect("Nat.succ's field");
                        Ok(format!("rt::succ({})", self.arg_val(a, cx)?))
                    }
                    None => {
                        let fields = args.split_off(np);
                        let ths = self.ths(fields, cx)?;
                        Ok(format!("rt::ctor({tag}, vec![{}])", ths.join(", ")))
                    }
                }
            }
            Item::Rec { id, nargs } => {
                if args.len() >= nargs {
                    let rest = args.split_off(nargs);
                    let ths = self.ths(args, cx)?;
                    self.apply(format!("r{id}(vec![{}])", ths.join(", ")), rest, cx)
                } else {
                    self.apply(format!("rt::fun({nargs}, |a: &[Th]| r{id}(a.to_vec()))"), args, cx)
                }
            }
            Item::NatOp { op, arity } => {
                if args.len() >= arity {
                    let rest = args.split_off(arity);
                    let mut vs = Vec::new();
                    for a in args {
                        vs.push(self.arg_val(a, cx)?);
                    }
                    if arity == 1 {
                        vs.push("rt::nat(0)".into());
                    }
                    let call = format!("rt::nat_op({op}, &{}, &{})", vs[0], vs[1]);
                    self.apply(call, rest, cx)
                } else {
                    self.apply(format!("rt::nat_op_fn({op})"), args, cx)
                }
            }
        }
    }

    /// Emit a definition.
    fn emit_def(&mut self, n: &Name, id: usize) -> R<()> {
        let ConstantInfo::Definition { value, .. } = self.get(n)? else {
            return self.refuse("not a definition");
        };
        self.fresh = 0;
        let k = lam_arity(value);
        let shared = MEMO.iter().any(|(m, _)| *m == name_str(n));
        let value = if shared { &self.reenter(n, value, k)? } else { value };
        let body = strip_lams(value, k).expect("arity");
        let mut cx: Cx = Vec::new();
        let mut params = Vec::new();
        for _ in 0..k {
            let v = self.var();
            params.push(format!("{v}: Th"));
            cx.push(v);
        }
        let b = self.val(body, &mut cx)?;
        let _ = writeln!(self.out, "\n// {}", name_str(n));
        if k == 0 {
            let _ = writeln!(
                self.out,
                "thread_local! {{ static K{id}: Th = rt::lazy(|| {b}); }}\n\
                 fn k{id}() -> Th {{ K{id}.with(Th::clone) }}\n\
                 fn d{id}() -> V {{ k{id}().get() }}"
            );
        } else {
            if let Some((_, deep)) = MEMO.iter().find(|(m, _)| *m == name_str(n)) {
                if deep.len() != k {
                    return self.refuse("a memoized definition with another number of parameters");
                }
                let keys: Vec<String> = cx.iter().zip(deep.iter()).map(|(v, d)| format!("(&{v}, {d})")).collect();
                let _ = writeln!(
                    self.out,
                    "fn d{id}({}) -> V {{ rt::memo({id}, &[{}], || {{ {b} }}) }}",
                    params.join(", "),
                    keys.join(", ")
                );
            } else {
                let _ = writeln!(self.out, "fn d{id}({}) -> V {{ {b} }}", params.join(", "));
            }
            let args: Vec<String> = (0..k).map(|j| format!("a[{j}].clone()")).collect();
            let _ = writeln!(
                self.out,
                "fn v{id}() -> V {{ rt::fun({k}, |a: &[Th]| d{id}({})) }}",
                args.join(", ")
            );
        }
        Ok(())
    }

    /// `value`, the value of the memoized definition `n`, with its recursive
    /// results computed by `n` itself, so that `rt::memo` shares them. A
    /// definition by structural recursion is
    /// `fun x… => I.rec motive (fun fields ih… => m) y z…`, where `y, z…` are
    /// parameters; the minor premise becomes
    /// `fun fields ih… => m[ihᵢ := fun z… => n … fieldᵢ …]`. The two are
    /// equal by unfolding `n`, which the kernel checks here for every minor
    /// premise, so this adds nothing to the trusted base. A definition that
    /// is not recursive is returned as it is.
    fn reenter(&self, n: &Name, value: &Expr, k: usize) -> R<Expr> {
        let body = strip_lams(value, k).expect("arity");
        let (f, args) = body.get_app_fn_args();
        let ExprKind::Const(rec, _) = f.kind() else { return Ok(value.clone()) };
        let Some(ConstantInfo::Recursor(rv)) = self.env.get(rec) else { return Ok(value.clone()) };
        let ConstantInfo::Definition { cval, .. } = self.get(n)? else {
            return self.refuse("not a definition");
        };
        let major = rv.major_idx() as usize;
        let first_minor = (rv.nparams + rv.nmotives) as usize;
        let pre = first_minor + rv.nminors as usize;
        if args.len() <= major || rv.nindices != 0 {
            return self.refuse("a memoized definition with an unexpected recursor");
        }
        // The parameters that vary: the major premise, then the extra arguments.
        let mut varying = Vec::new();
        for a in &args[major..] {
            match a.kind() {
                ExprKind::BVar(i) if !varying.contains(i) => varying.push(*i),
                _ => return self.refuse("a memoized recursion whose arguments are not distinct parameters"),
            }
        }
        if args[..pre].iter().any(|a| loose_bvars(a).iter().any(|i| varying.contains(i))) {
            return self.refuse("a memoized recursion whose cases mention a varying parameter");
        }
        let extras = u32::try_from(varying.len() - 1).expect("arity");
        let k32 = u32::try_from(k).expect("arity");
        let us: Vec<Level> = cval.lparams.iter().cloned().map(Level::param).collect();
        let mut new_args = args.clone();
        for (j, rule) in rv.rules.iter().enumerate() {
            let nf = rule.nfields;
            let total = lam_arity(&rule.rhs);
            let Some(rhs) = strip_lams(&rule.rhs, pre + nf as usize) else {
                return self.refuse("a rule's right-hand side has too few abstractions");
            };
            if total != pre + nf as usize {
                return self.refuse("a rule's right-hand side has too many abstractions");
            }
            // `rhs` is `minor fields ih…`; each `ih` is `I.rec … field`.
            let ihs = rhs.get_app_args().split_off(nf as usize);
            let nih = u32::try_from(ihs.len()).expect("arity");
            let mut calls = Vec::new();
            for ih in &ihs {
                let field = match (ih.get_app_fn().kind(), ih.get_app_args().last().map(Expr::kind)) {
                    (ExprKind::Const(r, _), Some(ExprKind::BVar(i))) if r == rec && *i < nf => *i,
                    _ => return self.refuse("a memoized recursion through another type"),
                };
                // Under the fields and the extra arguments.
                let mut call = Expr::cnst(n.clone(), us.clone());
                for p in (0..k32).rev() {
                    call = Expr::app(
                        call,
                        Expr::bvar(match varying.iter().position(|v| *v == p) {
                            Some(0) => field + extras,
                            Some(t) => extras - u32::try_from(t).expect("arity"),
                            None => p + nf + extras,
                        }),
                    );
                }
                // The types of the extra arguments: `n`'s parameters' types.
                // They may not depend on other parameters.
                for t in (1..varying.len()).rev() {
                    let ty = param_type(value, k - 1 - varying[t] as usize);
                    if ty.has_loose_bvars() {
                        return self.refuse("a memoized recursion with a dependent argument");
                    }
                    call = Expr::lam(Name::from("z"), BinderInfo::Default, ty.clone(), call);
                }
                calls.push(call);
            }
            let minor = &args[first_minor + j];
            let Some(m) = strip_lams(minor, (nf + nih) as usize) else {
                return self.refuse("a memoized recursion with an eta-reduced case");
            };
            let new = m.instantiate_rev(&calls);
            // The old case: the rule's right-hand side at these arguments.
            let old = Expr::apps(
                rule.rhs.instantiate_lparams(&rv.cval.lparams, const_levels(f)),
                args[..pre].iter().map(|a| a.lift_loose_bvars(0, nf)).chain((0..nf).rev().map(Expr::bvar)),
            );
            let close = |e: Expr| wrap(value, k, wrap(minor, nf as usize, e));
            let (a, b) = (close(old), close(new.clone()));
            let mut tc = TypeChecker::new(self.env, &cval.lparams);
            let same = tc.infer(&a).and_then(|_| tc.infer(&b)).and_then(|_| tc.is_def_eq(&a, &b));
            if !matches!(same, Ok(true)) {
                return self.refuse(format!("case {j} is not equal to its recursive form: {same:?}"));
            }
            new_args[first_minor + j] = wrap(minor, (nf + nih) as usize, new.lift_loose_bvars(0, nih));
        }
        Ok(wrap(value, k, Expr::apps(f.clone(), new_args)))
    }

    /// Emit a recursor: evaluate the major premise, then continue with the
    /// right-hand side of the iota rule of its constructor.
    fn emit_rec(&mut self, n: &Name, id: usize) -> R<()> {
        let ConstantInfo::Recursor(rv) = self.get(n)? else {
            return self.refuse("not a recursor");
        };
        self.fresh = 0;
        let ind = self.ind(&rv.induct)?;
        let major = rv.major_idx() as usize;
        let pre = (rv.nparams + rv.nmotives + rv.nminors) as usize;
        let body = if ind.is_prop {
            match rv.rules.len() {
                0 => format!("rt::unreachable(\"{}\")", name_str(&rv.induct)),
                1 => self.prop_rule(rv, &rv.rules[0])?,
                _ => "V::Erased".into(),
            }
        } else {
            let is_nat = rv.induct == Name::from("Nat");
            if is_nat && !self.env.extensions().nat {
                return self.refuse("`Nat` does not have the standard shape");
            }
            self.note_ind(&rv.induct.clone());
            let mut arms = Vec::new();
            for rule in &rv.rules {
                let ConstantInfo::Constructor(cv) = self.get(&rule.ctor)? else {
                    return self.refuse("a rule's constructor is not a constructor");
                };
                let nf = rule.nfields as usize;
                let mut cx: Cx = Vec::new();
                let mut binds = String::new();
                for j in 0..pre {
                    let v = self.var();
                    let _ = write!(binds, "let {v} = a[{j}].clone(); ");
                    cx.push(v);
                }
                for j in 0..nf {
                    let v = self.var();
                    if is_nat {
                        let _ = write!(binds, "let {v} = rt::val(p.clone().expect(\"succ\")); ");
                    } else {
                        let _ = write!(binds, "let {v} = c.fields[{j}].clone(); ");
                    }
                    cx.push(v);
                }
                let b = self.rhs(&rule.rhs, pre + nf, &mut cx)?;
                arms.push((cv.cidx, format!("{{ {binds}{b} }}")));
            }
            arms.sort_by_key(|(t, _)| *t);
            if is_nat {
                let zero = arms.iter().find(|(t, _)| *t == 0).map(|a| a.1.clone());
                let succ = arms.iter().find(|(t, _)| *t == 1).map(|a| a.1.clone());
                match (zero, succ) {
                    (Some(z), Some(s)) => format!(
                        "let p = rt::nat_case(a[{major}].force()); match p {{ None => {z}, Some(_) => {s} }}"
                    ),
                    _ => return self.refuse("`Nat.rec` without its two rules"),
                }
            } else {
                let mut s = format!("let c = rt::as_ctor(a[{major}].force()).clone(); match c.tag {{ ");
                for (t, a) in arms {
                    let _ = write!(s, "{t} => {a}, ");
                }
                s.push_str("_ => rt::stuck(\"constructor tag\") }");
                s
            }
        };
        let _ = writeln!(self.out, "\n// {}", name_str(n));
        let _ = writeln!(self.out, "fn r{id}(a: Vec<Th>) -> V {{ {body} }}");
        Ok(())
    }

    /// The right-hand side of a rule applied to the bound prefix (`n`
    /// variables already in `cx`).
    fn rhs(&mut self, rhs: &Expr, n: usize, cx: &mut Cx) -> R<String> {
        match strip_lams(rhs, n) {
            Some(b) => {
                // The rule's right-hand side is closed: only the bound prefix
                // is in scope.
                self.val(b, cx)
            }
            None => self.refuse("a rule's right-hand side has too few abstractions"),
        }
    }

    /// The one rule of an inductive proposition's recursor, without
    /// evaluating the major premise: each field that occurs as an index of
    /// the constructor's type is that index of the recursor's arguments,
    /// the others are erased.
    fn prop_rule(&mut self, rv: &RecursorVal, rule: &kernel::env::RecursorRule) -> R<String> {
        let ConstantInfo::Constructor(cv) = self.get(&rule.ctor)? else {
            return self.refuse("a rule's constructor is not a constructor");
        };
        let np = cv.nparams as usize;
        let nf = rule.nfields as usize;
        // The constructor's result type, under its parameters and fields.
        let mut t = &cv.cval.ty;
        for _ in 0..np + nf {
            match t.kind() {
                ExprKind::Pi(_, _, _, b) => t = b,
                _ => return self.refuse("constructor type with too few binders"),
            }
        }
        let idx = t.get_app_args();
        let idx = &idx[idx.len().saturating_sub(rv.nindices as usize)..];
        let pre = (rv.nparams + rv.nmotives + rv.nminors) as usize;
        let mut cx: Cx = Vec::new();
        let mut binds = String::new();
        for j in 0..pre {
            let v = self.var();
            let _ = write!(binds, "let {v} = a[{j}].clone(); ");
            cx.push(v);
        }
        for j in 0..nf {
            let v = self.var();
            // Field j is bound variable `nf - 1 - j` in the result type.
            let from = idx.iter().position(|e| {
                matches!(e.kind(), ExprKind::BVar(b) if *b as usize == nf - 1 - j)
            });
            match from {
                Some(k) => {
                    let _ = write!(binds, "let {v} = a[{}].clone(); ", pre + k);
                }
                None => {
                    let _ = write!(binds, "let {v} = rt::erased(); ");
                }
            }
            cx.push(v);
        }
        let b = self.rhs(&rule.rhs, pre + nf, &mut cx)?;
        Ok(format!("{binds}{b}"))
    }

    /// Translate the roots and everything they use. Returns the module.
    pub fn run(mut self, roots: &[Name], data: &[Name]) -> R<String> {
        for d in data {
            self.current = name_str(d);
            self.ind(d)?;
            self.note_ind(d);
        }
        let mut root_items = Vec::new();
        for r in roots {
            self.current = name_str(r);
            let it = self.item(r)?;
            root_items.push((r.clone(), it));
        }
        while let Some(p) = self.pending.pop_front() {
            match p {
                Pending::Def(n, id) => {
                    self.current = name_str(&n);
                    self.emit_def(&n, id)?;
                }
                Pending::Rec(n, id) => {
                    self.current = name_str(&n);
                    self.emit_rec(&n, id)?;
                }
            }
        }
        let mut head = String::new();
        let _ = writeln!(
            head,
            "//! Generated by `basalt-extract` from the elaborated definitions of\n\
             //! `selfcheck/Selfcheck/Checker.lean` and what they use. Do not edit:\n\
             //! regenerate with `cargo run --release -p basalt-extract`.\n\n\
             #![allow(dead_code, unused_variables, unused_braces, clippy::all, clippy::pedantic)]\n\n\
             use crate::rt::{{self, Th, V}};"
        );
        let _ = writeln!(head, "\n/// The roots, as function values.");
        let _ = writeln!(head, "pub fn root(name: &str) -> Option<V> {{\n    match name {{");
        for (r, it) in &root_items {
            let v = match it {
                Item::Def { id, arity: 0 } => format!("d{id}()"),
                Item::Def { id, .. } => format!("v{id}()"),
                _ => {
                    self.current = name_str(r);
                    return self.refuse("a root must be a definition");
                }
            };
            let _ = writeln!(head, "        {:?} => Some({v}),", name_str(r));
        }
        let _ = writeln!(head, "        _ => None,\n    }}\n}}");
        let _ = writeln!(
            head,
            "\n/// The constructors of the inductive types the code uses: name, tag,\n\
             /// number of fields.\npub const CTORS: &[(&str, u32, usize)] = &["
        );
        for i in &self.inds {
            let iv = match self.env.get(i) {
                Some(ConstantInfo::Inductive(v)) => v,
                _ => continue,
            };
            for c in &iv.ctors {
                if let Some(ConstantInfo::Constructor(cv)) = self.env.get(c) {
                    let _ = writeln!(head, "    ({:?}, {}, {}),", name_str(c), cv.cidx, cv.nfields);
                }
            }
        }
        let _ = writeln!(head, "];");
        let ops: Vec<String> = NatOp::ALL.iter().map(|o| format!("{:?}", name_str(&o.name()))).collect();
        let _ = writeln!(
            head,
            "\n/// The accelerated operations, numbered as `rt::nat_op` numbers them.\n\
             pub const NAT_OPS: [&str; {}] = [{}];",
            ops.len(),
            ops.join(", ")
        );
        Ok(head + &self.out)
    }
}

/// Definitions whose results are shared between calls with the same
/// arguments (`rt::memo`), as the kernel's caches share them when it
/// evaluates the checker by `decide`: the environment's lookups and gates,
/// which the checker asks again at every step, substitution and the other
/// functions that walk a term, and one level of weak head normalization,
/// inference and conversion (the kernel's caches). Each parameter is
/// compared by identity or, when flagged, by structure. Their arguments are
/// data, evaluated first; evaluating one the definition would not need can
/// cost time but not change a result. Sharing does not change a result: the
/// code is pure.
///
/// The functions that walk a term are recursive: `Extractor::reenter` makes
/// their recursive calls go through the memo, so a shared subterm is walked
/// once.
///
/// Invariant: every parameter listed here has one fixed type (`Env`,
/// `Fns`, `Ctx`, `Expr`, `NatOp`, `Nat`). Structural keys (`rt`) record a
/// constructor's tag and fields but not its inductive type, so
/// `Bool.false`, `Option.none` and `List.nil` share a key; a parameter whose
/// type varies between calls would make such values collide. Do not add a
/// type-polymorphic definition.
pub const MEMO: &[(&str, &[bool])] = &[
    ("Selfcheck.Env.find", &[false, false]),
    ("Selfcheck.Env.findC", &[false, false]),
    ("Selfcheck.natStd", &[false]),
    ("Selfcheck.strOn", &[false]),
    ("Selfcheck.quotOn", &[false]),
    ("Selfcheck.eqStd", &[false]),
    ("Selfcheck.accelOn", &[false, false]),
    // `whnf env r Γ e`, keyed by the structure of `e`.
    ("Selfcheck.stepWhnf", &[false, false, true, true]),
    ("Selfcheck.Expr.liftF", &[true, true, true]),
    ("Selfcheck.Expr.instF", &[true, true, true]),
    ("Selfcheck.Expr.closedN", &[true, true]),
    ("Selfcheck.Expr.instL", &[true, true]),
    ("Selfcheck.Expr.beq", &[true, true]),
    ("Selfcheck.closedE", &[true, true]),
    ("Selfcheck.quickType", &[false, false, true, true]),
    // `infer env U r Γ e` and `isDefEq env sc r Γ a b`.
    ("Selfcheck.stepInfer", &[false, true, false, true, true]),
    ("Selfcheck.stepDefEq", &[false, false, false, true, true, true]),
    // `shortcut env U k`: one checker for all levels of `fns`, so that they
    // share its results.
    ("Selfcheck.shortcut", &[false, true, true]),
];

/// Definitions replaced by a faster one, with the theorem that says they are
/// equal for all arguments (`Extractor::check_equal`). The kernel has checked
/// the theorem, so this adds nothing to the trusted base.
pub const FAST: &[(&str, &str, &str)] = &[
    ("Selfcheck.Expr.liftN", "Selfcheck.Expr.liftF", "Selfcheck.Expr.liftN_eq"),
    ("Selfcheck.Expr.instN", "Selfcheck.Expr.instF", "Selfcheck.Expr.instN_eq"),
];

/// The roots of the reference checker.
pub const ROOTS: &[&str] = &["Selfcheck.checkDecls", "Selfcheck.accepts", "Selfcheck.firstReject", "Selfcheck.firstRejectPart"];

/// The inductive types the input and output values are built from.
pub const DATA: &[&str] = &[
    "Bool",
    "Option",
    "List",
    "Prod",
    "Selfcheck.Level",
    "Selfcheck.Expr",
    "Selfcheck.IndType",
    "Selfcheck.Decl",
];

/// Elaborate the Prelude, `Selfcheck.Checker` and `Selfcheck.Fast` (from the repository at
/// `root`) and extract the reference checker.
pub fn extract_refcheck(root: &Path) -> Result<String, String> {
    let mut fe = tactic::frontend();
    let prelude = std::fs::read_to_string(root.join("stdlib/Prelude.lean")).map_err(|e| e.to_string())?;
    let msgs = fe.process_source(&prelude);
    if msgs.iter().any(elab::Message::is_error) {
        return Err("the Prelude does not elaborate".into());
    }
    fe.search_path = vec![root.join("stdlib"), root.join("selfcheck")];
    fe.mark_loaded(&root.join("stdlib/Prelude.lean"));
    let src = "import Selfcheck.Checker\nimport Selfcheck.Fast\n";
    let msgs = fe.process_source(src);
    if let Some(m) = msgs.iter().find(|m| m.is_error()) {
        return Err(format!("Selfcheck.Checker does not elaborate: {}", m.render(&syntax::LineIndex::new(src))));
    }
    for (_, _, thm) in FAST {
        let axioms = fe.axioms_of(&Name::from_dotted(thm));
        if !axioms.is_empty() {
            return Err(format!("`{thm}` depends on axioms: {axioms:?}"));
        }
    }
    extract(&fe.env, ROOTS, DATA).map_err(|r| r.to_string())
}

/// Extract `roots` (and the inductive types `data`) from `env`.
pub fn extract(env: &Environment, roots: &[&str], data: &[&str]) -> R<String> {
    let roots: Vec<Name> = roots.iter().map(|r| Name::from_dotted(r)).collect();
    let data: Vec<Name> = data.iter().map(|r| Name::from_dotted(r)).collect();
    Extractor::new(env).run(&roots, &data)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Terms the elaborator does not leave in a definition (it expands
    /// string literals into `String.mk` and abstracts its variables) are
    /// still refused if they occur.
    #[test]
    fn refuses_terms_outside_the_subset() {
        let env = Environment::new();
        let mut x = Extractor::new(&env);
        let msg = |r: R<String>| r.expect_err("refusal").msg;
        assert!(msg(x.val(&Expr::str_lit("abc"), &mut Vec::new())).contains("string literals"));
        assert!(msg(x.val(&Expr::fvar(kernel::FVarId(1)), &mut Vec::new())).contains("free variable"));
        assert!(msg(x.val(&Expr::bvar(0), &mut Vec::new())).contains("loose"));
    }
}

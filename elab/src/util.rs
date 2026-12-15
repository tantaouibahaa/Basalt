//! Small term utilities shared by the Meta modules.

use kernel::expr::MVarId;
use kernel::level::{LMVarId, LevelKind};
use kernel::{Expr, ExprKind, FVarId, Level, Name};

/// Head beta: `(fun xs => b) as` with as many arguments consumed as there
/// are leading lambdas, repeated while the result is again a lambda applied
/// to remaining arguments.
pub fn beta(f: &Expr, args: &[Expr]) -> Expr {
    let mut f = f.clone();
    let mut args = args;
    loop {
        let mut body = &f;
        let mut m = 0;
        while m < args.len() {
            match body.kind() {
                ExprKind::Lam(_, _, _, b) => {
                    body = b;
                    m += 1;
                }
                _ => break,
            }
        }
        if m == 0 {
            return Expr::apps(f, args.iter().cloned());
        }
        let r = body.instantiate_rev(&args[..m]);
        args = &args[m..];
        if args.is_empty() || !r.is_lambda() {
            return Expr::apps(r, args.iter().cloned());
        }
        f = r;
    }
}

/// `head_beta(e)`: beta-reduce `e` if it is a lambda applied to arguments.
pub fn head_beta(e: &Expr) -> Expr {
    if !e.is_app() || !e.get_app_fn().is_lambda() {
        return e.clone();
    }
    let (f, args) = e.get_app_fn_args();
    beta(f, &args)
}

/// Instantiate a telescope of `fun` and `let` binders with `args`: each
/// `fun` consumes one argument, each `let` is replaced by its value. Stops
/// when the arguments run out (remaining `let`s are kept) or the body is
/// neither; leftover arguments are applied.
pub fn instantiate_lambda_lets(e: &Expr, args: &[Expr]) -> Expr {
    let mut subst: Vec<Expr> = Vec::new();
    let mut body = e;
    let mut k = 0;
    loop {
        match body.kind() {
            ExprKind::Lam(_, _, _, b) if k < args.len() => {
                subst.push(args[k].clone());
                k += 1;
                body = b;
            }
            ExprKind::Let(_, _, v, b) if k < args.len() => {
                subst.push(v.instantiate_rev(&subst));
                body = b;
            }
            _ => break,
        }
    }
    let r = body.instantiate_rev(&subst);
    beta(&r, &args[k..])
}

/// Does `e` contain an expression metavariable (not just level ones)?
pub fn has_expr_mvar(e: &Expr) -> bool {
    if !e.has_mvar() {
        return false;
    }
    let mut found = false;
    e.for_each(&mut |s, _| {
        if found || !s.has_mvar() {
            return false;
        }
        if s.as_mvar().is_some() {
            found = true;
        }
        true
    });
    found
}

/// Expression metavariables occurring in `e`, in first-occurrence order.
pub fn collect_mvars(e: &Expr) -> Vec<MVarId> {
    let mut out = Vec::new();
    if !e.has_mvar() {
        return out;
    }
    e.for_each(&mut |s, _| {
        if !s.has_mvar() {
            return false;
        }
        if let Some(m) = s.as_mvar()
            && !out.contains(&m)
        {
            out.push(m);
        }
        true
    });
    out
}

/// Level metavariables occurring in `l`.
pub fn collect_level_mvars_in(l: &Level, out: &mut Vec<LMVarId>) {
    match l.kind() {
        LevelKind::MVar(m) => {
            if !out.contains(m) {
                out.push(*m);
            }
        }
        LevelKind::Succ(a) => collect_level_mvars_in(a, out),
        LevelKind::Max(a, b) | LevelKind::IMax(a, b) => {
            collect_level_mvars_in(a, out);
            collect_level_mvars_in(b, out);
        }
        LevelKind::Zero | LevelKind::Param(_) => {}
    }
}

/// Level metavariables occurring anywhere in `e`.
pub fn collect_level_mvars(e: &Expr) -> Vec<LMVarId> {
    let mut out = Vec::new();
    if !e.has_mvar() {
        return out;
    }
    e.for_each(&mut |s, _| {
        if !s.has_mvar() {
            return false;
        }
        match s.kind() {
            ExprKind::Sort(l) => collect_level_mvars_in(l, &mut out),
            ExprKind::Const(_, ls) => ls.iter().for_each(|l| collect_level_mvars_in(l, &mut out)),
            _ => {}
        }
        true
    });
    out
}

/// Free variables occurring in `e`, in first-occurrence order.
pub fn collect_fvars(e: &Expr) -> Vec<FVarId> {
    let mut out = Vec::new();
    if !e.has_fvar() {
        return out;
    }
    e.for_each(&mut |s, _| {
        if !s.has_fvar() {
            return false;
        }
        if let Some(x) = s.as_fvar()
            && !out.contains(&x)
        {
            out.push(x);
        }
        true
    });
    out
}

/// Does any of `xs` occur in `e`?
pub fn has_any_fvar(e: &Expr, xs: &[FVarId]) -> bool {
    if xs.is_empty() || !e.has_fvar() {
        return false;
    }
    let mut found = false;
    e.for_each(&mut |s, _| {
        if found || !s.has_fvar() {
            return false;
        }
        if let Some(x) = s.as_fvar()
            && xs.contains(&x)
        {
            found = true;
        }
        true
    });
    found
}

/// Does level metavariable `u` occur in `l`?
pub fn level_occurs(u: LMVarId, l: &Level) -> bool {
    match l.kind() {
        LevelKind::MVar(m) => *m == u,
        LevelKind::Succ(a) => level_occurs(u, a),
        LevelKind::Max(a, b) | LevelKind::IMax(a, b) => level_occurs(u, a) || level_occurs(u, b),
        LevelKind::Zero | LevelKind::Param(_) => false,
    }
}

// ----------------------------------------------------------------------
// `Nat` arithmetic through the standard instances

fn is_const_str(e: &Expr, n: &str) -> bool {
    matches!(e.kind(), ExprKind::Const(c, _) if c.to_string() == n)
}

/// `@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a b` ↦ `(a, b)`.
pub fn nat_hadd(e: &Expr) -> Option<(Expr, Expr)> {
    let (f, args) = e.get_app_fn_args();
    if !is_const_str(f, "HAdd.hAdd") || args.len() != 6 {
        return None;
    }
    if !(0..3).all(|i| is_const_str(&args[i], "Nat")) {
        return None;
    }
    let (g, gargs) = args[3].get_app_fn_args();
    if !is_const_str(g, "instHAdd") || gargs.len() != 2 || !is_const_str(&gargs[0], "Nat") || !is_const_str(&gargs[1], "instAddNat") {
        return None;
    }
    Some((args[4].clone(), args[5].clone()))
}

/// `@OfNat.ofNat Nat n (instOfNatNat n)` ↦ the literal `n`.
pub fn nat_ofnat(e: &Expr) -> Option<Expr> {
    let (f, args) = e.get_app_fn_args();
    if !is_const_str(f, "OfNat.ofNat") || args.len() != 3 || !is_const_str(&args[0], "Nat") {
        return None;
    }
    if !matches!(args[1].kind(), ExprKind::Lit(_)) {
        return None;
    }
    let (g, gargs) = args[2].get_app_fn_args();
    (is_const_str(g, "instOfNatNat") && gargs.len() == 1).then(|| args[1].clone())
}

/// `a + b` at `Nat` through the standard instances (as elaborated from
/// surface syntax), if they are declared.
pub fn mk_nat_hadd(env: &kernel::Environment, a: Expr, b: Expr) -> Option<Expr> {
    let n = |s: &str| kernel::Name::from_dotted(s);
    if !env.contains(&n("HAdd.hAdd")) || !env.contains(&n("instHAdd")) || !env.contains(&n("instAddNat")) {
        return None;
    }
    let z = Level::zero();
    let nat = Expr::cnst(n("Nat"), Vec::new());
    let inst = Expr::apps(Expr::cnst(n("instHAdd"), vec![z.clone()]), [nat.clone(), Expr::cnst(n("instAddNat"), Vec::new())]);
    Some(Expr::apps(Expr::cnst(n("HAdd.hAdd"), vec![z.clone(), z.clone(), z]), [nat.clone(), nat.clone(), nat, inst, a, b]))
}

/// Head-beta the codomain of a telescope of `Π`s (and the type itself if it
/// is not a `Π`): `Π ys, (fun x => b) a` becomes `Π ys, b[x := a]`.
pub fn head_beta_pis(d: &Expr) -> Expr {
    match d.kind() {
        ExprKind::Pi(n, bi, a, b) => Expr::pi(n.clone(), *bi, a.clone(), head_beta_pis(b)),
        _ => head_beta(d),
    }
}

/// How the minor premises of a recursor map to its motives (a mutual or
/// nested inductive has one motive per type of the block and per nested
/// occurrence).
pub struct RecLayout {
    /// Per minor premise: the motive it proves and its constructor.
    pub minors: Vec<(usize, Name)>,
    /// The motive of the major premise.
    pub own: usize,
    /// The binder names of the motives (`motive`, or `motive_1`, …).
    pub motive_names: Vec<Name>,
}

/// The [`RecLayout`] of `rv`, read off its type: the conclusion of each
/// minor premise is `motive_j … (c …)`.
pub fn rec_layout(rv: &kernel::env::RecursorVal) -> Option<RecLayout> {
    let (np, nm) = (rv.nparams as usize, rv.nmotives as usize);
    let mut t = &rv.cval.ty;
    for _ in 0..np {
        let ExprKind::Pi(_, _, _, b) = t.kind() else { return None };
        t = b;
    }
    let base = np;
    let mut depth = np;
    let mut motive_names = Vec::new();
    for _ in 0..nm {
        let ExprKind::Pi(n, _, _, b) = t.kind() else { return None };
        motive_names.push(n.clone());
        t = b;
        depth += 1;
    }
    // The motive bound at level `base + j` is `BVar(d - 1 - base - j)` under `d` binders.
    let motive_of = |head: &Expr, d: usize| -> Option<usize> {
        let ExprKind::BVar(i) = head.kind() else { return None };
        let j = d.checked_sub(1 + *i as usize)?.checked_sub(base)?;
        (j < nm).then_some(j)
    };
    let conclusion = |mut u: &Expr, mut d: usize| -> (Expr, usize) {
        while let ExprKind::Pi(_, _, _, b) = u.kind() {
            u = b;
            d += 1;
        }
        (u.clone(), d)
    };
    let mut minors = Vec::new();
    for _ in 0..rv.nminors {
        let ExprKind::Pi(_, _, dom, b) = t.kind() else { return None };
        let (c, d) = conclusion(dom, depth);
        let j = motive_of(c.get_app_fn(), d)?;
        let ctor = c.get_app_args().last()?.get_app_fn().as_const()?.0.clone();
        minors.push((j, ctor));
        t = b;
        depth += 1;
    }
    let (c, d) = conclusion(t, depth);
    let own = motive_of(c.get_app_fn(), d)?;
    Some(RecLayout { minors, own, motive_names })
}

/// `fun is x => PUnit.{u}` for a motive type `Π is x, Sort u`.
pub fn const_motive(ty: &Expr) -> Option<Expr> {
    match ty.kind() {
        ExprKind::Pi(n, bi, d, b) => Some(Expr::lam(n.clone(), *bi, d.clone(), const_motive(b)?)),
        ExprKind::Sort(u) => Some(Expr::cnst(Name::from("PUnit"), vec![u.clone()])),
        _ => None,
    }
}

/// `fun fields ihs => PUnit.unit.{u}` for a minor premise type
/// `Π fields ihs, PUnit.{u}` with `n` binders.
pub fn const_minor(ty: &Expr, n: usize) -> Option<Expr> {
    if n == 0 {
        let ty = head_beta(ty);
        let (n, ls) = ty.as_const()?;
        return (*n == Name::from("PUnit")).then(|| Expr::cnst(Name::from_dotted("PUnit.unit"), ls.to_vec()));
    }
    let ExprKind::Pi(nm, bi, d, b) = ty.kind() else { return None };
    Some(Expr::lam(nm.clone(), *bi, d.clone(), const_minor(b, n - 1)?))
}

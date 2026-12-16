//! `T.below` and `T.brecOn` (Lean's `mkBelow` / `mkBRecOn`), the
//! course-of-values recursor used by structural recursion on strict
//! subterms (`fib (n+2) = fib n + fib (n+1)`).
//!
//! For a non-mutual, non-nested, non-reflexive recursive inductive `T ps is`
//! whose recursor eliminates into any `Sort u`:
//!
//! ```text
//! T.below.{u} ps {motive : (is) → T ps is → Sort u} {is} (t : T ps is) : Sort (max 1 u) :=
//!   T.rec (motive := fun is t => Sort (max 1 u))
//!     (fun fields ihs => PProd (PProd (motive js₁ a₁) ih₁) (… (PProd (PProd (motive jsₖ aₖ) ihₖ) PUnit)))
//!     … is t
//! ```
//!
//! where `a₁ … aₖ : T ps jsᵢ` are the constructor's recursive fields: the
//! `below` of a value is the tuple of the motive at every strict subterm
//! (each recursive field, then recursively its own `below`). And
//!
//! ```text
//! T.brecOn.{u} ps {motive} {is} (t : T ps is)
//!     (F : (is) → (t : T ps is) → T.below ps motive is t → motive is t) : motive is t :=
//!   (T.rec (motive := fun is t => PProd (motive is t) (T.below ps motive is t))
//!     (fun fields ihs => let b := ⟨ih₁, ⟨…, ⟨ihₖ, PUnit.unit⟩⟩⟩; ⟨F js (c ps fields) b, b⟩) … is t).1
//! ```
//!
//! Each induction hypothesis `ihᵢ : PProd (motive jsᵢ aᵢ) (T.below … aᵢ)` is
//! exactly the `i`-th component of `below (c ps fields)` after unfolding, so
//! the tuple is built from the hypotheses directly. Both are definitions
//! (reducible), checked by the kernel like any other declaration, and
//! reduce by iota: `brecOn` on a constructor computes.

use crate::meta::Meta;
use crate::util::head_beta;
use kernel::env::{ConstantInfo, Declaration, Environment, ReducibilityHint};
use kernel::{BinderInfo, Expr, ExprKind, Level, Name};

/// The universe parameter of the motive, and the inductive's levels.
struct Shape {
    lparams: Vec<Name>,
    u: Level,
    one_u: Level,
    ilv: Vec<Level>,
    np: usize,
    ni: usize,
}

fn shape(env: &Environment, ind: &Name) -> Option<Shape> {
    let Some(ConstantInfo::Inductive(iv)) = env.get(ind) else { return None };
    if iv.all.len() != 1 || iv.nnested > 0 || !iv.is_rec || iv.is_reflexive {
        return None;
    }
    let Some(ConstantInfo::Recursor(rv)) = env.get(&ind.str("rec")) else { return None };
    if rv.cval.lparams.len() != iv.cval.lparams.len() + 1 {
        return None;
    }
    // `PProd.{u, v} (α : Sort u) (β : Sort v)` with `PProd.mk`, and `PUnit.{u}` with `PUnit.unit`.
    match env.get(&Name::from("PProd")) {
        Some(ConstantInfo::Inductive(p))
            if p.nparams == 2 && p.nindices == 0 && p.ctors.len() == 1 && p.cval.lparams.len() == 2 => {}
        _ => return None,
    }
    match env.get(&Name::from_dotted("PProd.mk")) {
        Some(ConstantInfo::Constructor(c)) if c.nfields == 2 => {}
        _ => return None,
    }
    match env.get(&Name::from("PUnit")) {
        Some(ConstantInfo::Inductive(p))
            if p.nparams == 0 && p.nindices == 0 && p.ctors.len() == 1 && p.cval.lparams.len() == 1 => {}
        _ => return None,
    }
    match env.get(&Name::from_dotted("PUnit.unit")) {
        Some(ConstantInfo::Constructor(c)) if c.nfields == 0 => {}
        _ => return None,
    }
    let mut k = 0;
    let uname = loop {
        let n = if k == 0 { Name::from("u") } else { Name::from(format!("u_{k}").as_str()) };
        if !iv.cval.lparams.contains(&n) {
            break n;
        }
        k += 1;
    };
    let mut lparams = vec![uname.clone()];
    lparams.extend(iv.cval.lparams.iter().cloned());
    let u = Level::param(uname);
    let one_u = Level::max(&Level::one(), &u);
    let ilv = iv.cval.lparams.iter().map(|n| Level::param(n.clone())).collect();
    Some(Shape { lparams, u, one_u, ilv, np: iv.nparams as usize, ni: iv.nindices as usize })
}

fn pprod(l1: Level, l2: Level, a: Expr, b: Expr) -> Expr {
    Expr::apps(Expr::cnst(Name::from("PProd"), vec![l1, l2]), [a, b])
}

fn punit(l: Level) -> Expr {
    Expr::cnst(Name::from("PUnit"), vec![l])
}

/// Locals for `ps`, the motive and `is`, `t` (in `m`'s context).
struct Opened {
    ps: Vec<Expr>,
    motive: Expr,
    is: Vec<Expr>,
    t: Expr,
    /// The recursor's type after the parameters, as `Π motive, rest`.
    after_params: Expr,
}

fn open(m: &mut Meta, env: &Environment, ind: &Name, sh: &Shape) -> Option<Opened> {
    let ConstantInfo::Recursor(rv) = env.get(&ind.str("rec"))? else { return None };
    let ConstantInfo::Inductive(iv) = env.get(ind)? else { return None };
    let mut lv = vec![sh.u.clone()];
    lv.extend(sh.ilv.iter().cloned());
    let mut rty = rv.cval.ty.instantiate_lparams(&rv.cval.lparams, &lv);
    let mut ps = Vec::new();
    for _ in 0..sh.np {
        let ExprKind::Pi(n, _, d, b) = rty.kind() else { return None };
        let x = m.push_local(n.clone(), BinderInfo::Implicit, d.clone());
        rty = b.instantiate1(&x);
        ps.push(x);
    }
    let after_params = rty.clone();
    let ExprKind::Pi(_, _, mty, _) = rty.kind() else { return None };
    let motive = m.push_local(Name::from("motive"), BinderInfo::Implicit, mty.clone());
    let mut ity = iv.cval.ty.instantiate_lparams(&iv.cval.lparams, &sh.ilv);
    for p in &ps {
        let ExprKind::Pi(_, _, _, b) = ity.kind() else { return None };
        ity = b.instantiate1(p);
    }
    let mut is = Vec::new();
    for _ in 0..sh.ni {
        let ExprKind::Pi(n, _, d, b) = ity.kind() else { return None };
        let x = m.push_local(n.clone(), BinderInfo::Implicit, d.clone());
        ity = b.instantiate1(&x);
        is.push(x);
    }
    let tty = Expr::apps(Expr::cnst(ind.clone(), sh.ilv.clone()), ps.iter().chain(&is).cloned());
    let t = m.push_local(Name::from("t"), BinderInfo::Default, tty);
    Some(Opened { ps, motive, is, t, after_params })
}

/// The minor premise types of the recursor for motive `mot`.
fn minor_types(after_params: &Expr, mot: &Expr, n: usize) -> Option<Vec<Expr>> {
    let ExprKind::Pi(_, _, _, b) = after_params.kind() else { return None };
    let mut rty = b.instantiate1(mot);
    let mut out = Vec::new();
    for _ in 0..n {
        let ExprKind::Pi(_, _, d, b) = rty.kind() else { return None };
        if d.has_loose_bvars() {
            return None;
        }
        out.push(d.clone());
        rty = b.clone();
    }
    Some(out)
}

fn beta_pis(d: &Expr) -> Expr {
    match d.kind() {
        ExprKind::Pi(n, bi, a, b) => Expr::pi(n.clone(), *bi, a.clone(), beta_pis(b)),
        _ => head_beta(d),
    }
}

/// Open a minor premise type: (fields, recursive fields with their
/// hypotheses, the conclusion's arguments).
#[allow(clippy::type_complexity)]
fn open_minor(m: &mut Meta, ind: &Name, nf: usize, ty: &Expr) -> Option<(Vec<Expr>, Vec<(Expr, Expr)>, Vec<Expr>)> {
    let mut ys = Vec::new();
    let mut t = ty.clone();
    while let ExprKind::Pi(n, bi, d, b) = t.kind() {
        let y = m.push_local(n.clone(), *bi, beta_pis(d));
        t = b.instantiate1(&y);
        ys.push(y);
    }
    let concl = t.get_app_args();
    let fields = ys[..nf.min(ys.len())].to_vec();
    let ihs = &ys[nf.min(ys.len())..];
    let mut rec = Vec::new();
    for a in &fields {
        let aty = m.infer_type(a).ok()?;
        if aty.get_app_fn().is_const_named(ind) {
            let ih = ihs.get(rec.len())?.clone();
            rec.push((a.clone(), ih));
        }
    }
    if rec.len() != ihs.len() {
        return None;
    }
    Some((ys, rec, concl))
}

/// `T.below` (to be added before [`brecon_decl`] is called).
pub(crate) fn below_decl(env: &Environment, ind: &Name) -> Option<Declaration> {
    let sh = shape(env, ind)?;
    if env.contains(&ind.str("below")) || env.contains(&ind.str("brecOn")) {
        return None;
    }
    let ConstantInfo::Inductive(iv) = env.get(ind)? else { return None };
    let ConstantInfo::Recursor(rv) = env.get(&ind.str("rec"))? else { return None };
    let mut m = Meta::with_lparams(env, sh.lparams.clone());
    let o = open(&mut m, env, ind, &sh)?;
    let mut gen_ = o.is.clone();
    gen_.push(o.t.clone());
    let sort = Expr::sort(sh.one_u.clone());
    let bm = m.mk_lambda_fvars(&gen_, &sort).ok()?;
    let mtys = minor_types(&o.after_params, &bm, rv.nminors as usize)?;
    let mut minors = Vec::new();
    for (c, mty) in iv.ctors.iter().zip(&mtys) {
        let ConstantInfo::Constructor(cv) = env.get(c)? else { return None };
        let len = m.num_locals();
        let (ys, rec, _) = open_minor(&mut m, ind, cv.nfields as usize, mty)?;
        let mut tuple = punit(sh.one_u.clone());
        for (a, ih) in rec.iter().rev() {
            let aty = m.infer_type(a).ok()?;
            let js = aty.get_app_args()[sh.np..].to_vec();
            let ma = Expr::apps(Expr::apps(o.motive.clone(), js), [a.clone()]);
            let comp = pprod(sh.u.clone(), sh.one_u.clone(), ma, ih.clone());
            tuple = pprod(sh.one_u.clone(), sh.one_u.clone(), comp, tuple);
        }
        let minor = m.mk_lambda_fvars(&ys, &tuple).ok()?;
        m.pop_locals_to(len);
        minors.push(minor);
    }
    let mut rl = vec![sh.one_u.succ()];
    rl.extend(sh.ilv.iter().cloned());
    let mut args = o.ps.clone();
    args.push(bm);
    args.extend(minors);
    args.extend(gen_.iter().cloned());
    let body = Expr::apps(Expr::cnst(ind.str("rec"), rl), args);
    let mut xs = o.ps.clone();
    xs.push(o.motive.clone());
    xs.extend(gen_);
    let value = m.mk_lambda_fvars(&xs, &body).ok()?;
    let ty = m.mk_pi_fvars(&xs, &sort).ok()?;
    Some(Declaration::Definition {
        name: ind.str("below"),
        lparams: sh.lparams,
        ty,
        value,
        hint: Some(ReducibilityHint::Abbrev),
    })
}

/// `T.brecOn` (`T.below` must be in `env`).
pub(crate) fn brecon_decl(env: &Environment, ind: &Name) -> Option<Declaration> {
    let sh = shape(env, ind)?;
    if !env.contains(&ind.str("below")) || env.contains(&ind.str("brecOn")) {
        return None;
    }
    let ConstantInfo::Inductive(iv) = env.get(ind)? else { return None };
    let ConstantInfo::Recursor(rv) = env.get(&ind.str("rec"))? else { return None };
    let mut m = Meta::with_lparams(env, sh.lparams.clone());
    let o = open(&mut m, env, ind, &sh)?;
    let mut blv = vec![sh.u.clone()];
    blv.extend(sh.ilv.iter().cloned());
    let below_c = Expr::cnst(ind.str("below"), blv);
    let below_app = |js: &[Expr], t: &Expr| {
        let mut a = o.ps.clone();
        a.push(o.motive.clone());
        a.extend(js.iter().cloned());
        a.push(t.clone());
        Expr::apps(below_c.clone(), a)
    };
    let motive_app = |js: &[Expr], t: &Expr| Expr::app(Expr::apps(o.motive.clone(), js.iter().cloned()), t.clone());
    // F : (is) → (t : T ps is) → T.below ps motive is t → motive is t
    let mut gen_ = o.is.clone();
    gen_.push(o.t.clone());
    let fty = m.mk_pi_fvars(&gen_, &Expr::arrow(below_app(&o.is, &o.t), motive_app(&o.is, &o.t))).ok()?;
    let f = m.push_local(Name::from("F"), BinderInfo::Default, fty);
    let gm_body = pprod(sh.u.clone(), sh.one_u.clone(), motive_app(&o.is, &o.t), below_app(&o.is, &o.t));
    let gm = m.mk_lambda_fvars(&gen_, &gm_body).ok()?;
    let mtys = minor_types(&o.after_params, &gm, rv.nminors as usize)?;
    let mut minors = Vec::new();
    for (c, mty) in iv.ctors.iter().zip(&mtys) {
        let ConstantInfo::Constructor(cv) = env.get(c)? else { return None };
        let len = m.num_locals();
        let (ys, rec, concl) = open_minor(&mut m, ind, cv.nfields as usize, mty)?;
        let (js, capp) = concl.split_at(concl.len().checked_sub(1)?);
        let capp = capp[0].clone();
        let mut b = Expr::cnst(Name::from_dotted("PUnit.unit"), vec![sh.one_u.clone()]);
        let mut bty = punit(sh.one_u.clone());
        for (_, ih) in rec.iter().rev() {
            let ihty = m.infer_type(ih).ok()?;
            b = Expr::apps(
                Expr::cnst(Name::from_dotted("PProd.mk"), vec![sh.one_u.clone(), sh.one_u.clone()]),
                [ihty.clone(), bty.clone(), ih.clone(), b],
            );
            bty = pprod(sh.one_u.clone(), sh.one_u.clone(), ihty, bty);
        }
        let fapp = Expr::apps(f.clone(), js.iter().cloned().chain([capp.clone(), b.clone()]));
        let pair = Expr::apps(
            Expr::cnst(Name::from_dotted("PProd.mk"), vec![sh.u.clone(), sh.one_u.clone()]),
            [motive_app(js, &capp), below_app(js, &capp), fapp, b],
        );
        let minor = m.mk_lambda_fvars(&ys, &pair).ok()?;
        m.pop_locals_to(len);
        minors.push(minor);
    }
    let mut rl = vec![sh.one_u.clone()];
    rl.extend(sh.ilv.iter().cloned());
    let mut args = o.ps.clone();
    args.push(gm);
    args.extend(minors);
    args.extend(gen_.iter().cloned());
    let body = Expr::proj(Name::from("PProd"), 0, Expr::apps(Expr::cnst(ind.str("rec"), rl), args));
    let mut xs = o.ps.clone();
    xs.push(o.motive.clone());
    xs.extend(gen_.iter().cloned());
    xs.push(f);
    let value = m.mk_lambda_fvars(&xs, &body).ok()?;
    let ty = m.mk_pi_fvars(&xs, &motive_app(&o.is, &o.t)).ok()?;
    Some(Declaration::Definition {
        name: ind.str("brecOn"),
        lparams: sh.lparams,
        ty,
        value,
        hint: Some(ReducibilityHint::Abbrev),
    })
}

// ---------------------------------------------------------------------------
// Mutual and nested blocks
//
// For a block with motives `motive_1 … motive_n` (one per type of the block,
// then one per auxiliary type of a nested occurrence, e.g. `List Tree`),
// each recursor `R_k` (`T.rec`, …, `T₁.rec_1`, …) eliminates the values of
// motive `k`'s domain and takes every motive and every minor premise. As in
// Lean 4 (`mkBelow`/`mkBRecOn` on the multi-motive recursor):
//
// ```text
// B_k.{u} ps {motives} {is} (t : D_k ps is) : Sort (max 1 u) :=
//   R_k ps (fun is t => Sort (max 1 u))… (fun fields ihs => PProd (PProd (motive_j js₁ a₁) ih₁) (… PUnit)) … is t
// brecOn_k.{u} ps {motives} {is} (t : D_k ps is) (F_1 : (is) → (t : D_1 ps is) → B_1 ps motives is t → motive_1 is t) … F_n
//     : motive_k is t :=
//   (R_k ps (fun is t => PProd (motive_j is t) (B_j ps motives is t))…
//     (fun fields ihs => let b := ⟨ih₁, ⟨…, PUnit.unit⟩⟩; ⟨F_j js (c ps fields) b, b⟩) … is t).1
// ```
//
// where each minor premise belongs to the motive `j` of its constructor's
// type and `aᵢ` are the fields with an induction hypothesis (whose motive is
// read off the hypothesis's type). `B_k` is `T.below` for `R_k = T.rec` and
// `T₁.below_i` for `R_k = T₁.rec_i`; likewise `brecOn`.

/// The shape of a mutual or nested block: per motive, the names of its
/// recursor, `below` and `brecOn`.
struct BlockShape {
    lparams: Vec<Name>,
    u: Level,
    one_u: Level,
    ilv: Vec<Level>,
    np: usize,
    names: Vec<(Name, Name, Name)>,
    nminors: usize,
}

fn aux_name(rec: &Name, what: &str) -> Option<Name> {
    match rec.last()? {
        kernel::name::NamePart::Str(s) => Some(rec.prefix().str(&s.replacen("rec", what, 1))),
        kernel::name::NamePart::Num(_) => None,
    }
}

fn pprod_punit_ok(env: &Environment) -> bool {
    matches!(env.get(&Name::from("PProd")), Some(ConstantInfo::Inductive(p))
            if p.nparams == 2 && p.nindices == 0 && p.ctors.len() == 1 && p.cval.lparams.len() == 2)
        && matches!(env.get(&Name::from_dotted("PProd.mk")), Some(ConstantInfo::Constructor(c)) if c.nfields == 2)
        && matches!(env.get(&Name::from("PUnit")), Some(ConstantInfo::Inductive(p))
            if p.nparams == 0 && p.nindices == 0 && p.ctors.len() == 1 && p.cval.lparams.len() == 1)
        && matches!(env.get(&Name::from_dotted("PUnit.unit")), Some(ConstantInfo::Constructor(c)) if c.nfields == 0)
}

/// The recursors of the block of `ind` (the types' `rec`, then the
/// auxiliary `rec_i`), in no particular order.
pub(crate) fn block_recursors(env: &Environment, ind: &Name) -> Option<Vec<Name>> {
    let ConstantInfo::Inductive(iv) = env.get(ind)? else { return None };
    let first = iv.all.first()?.clone();
    let mut recs: Vec<Name> = iv.all.iter().map(|t| t.str("rec")).collect();
    for i in 1..=iv.nnested {
        recs.push(first.str(&format!("rec_{i}")));
    }
    Some(recs)
}

/// Per motive of the mutual or nested block of `ind`: its recursor.
pub(crate) fn block_rec_names(env: &Environment, ind: &Name) -> Option<Vec<Name>> {
    let recs = block_recursors(env, ind)?;
    let mut names: Vec<Option<Name>> = vec![None; recs.len()];
    for r in &recs {
        let ConstantInfo::Recursor(rv) = env.get(r)? else { return None };
        if rv.nmotives as usize != recs.len() {
            return None;
        }
        let own = crate::util::rec_layout(rv)?.own;
        let slot = names.get_mut(own)?;
        if slot.is_some() {
            return None;
        }
        *slot = Some(r.clone());
    }
    names.into_iter().collect()
}

/// Per motive of the mutual or nested block of `ind`: its recursor,
/// `below` and `brecOn` (`None` for a block without them).
pub(crate) fn block_names(env: &Environment, ind: &Name) -> Option<Vec<(Name, Name, Name)>> {
    block_shape(env, ind).map(|s| s.names)
}

fn block_shape(env: &Environment, ind: &Name) -> Option<BlockShape> {
    let ConstantInfo::Inductive(iv) = env.get(ind)? else { return None };
    if iv.all.len() == 1 && iv.nnested == 0 {
        return None;
    }
    for t in &iv.all {
        let ConstantInfo::Inductive(tv) = env.get(t)? else { return None };
        if tv.is_reflexive {
            return None;
        }
    }
    if !pprod_punit_ok(env) {
        return None;
    }
    let recs = block_recursors(env, ind)?;
    let nm = recs.len();
    let mut names: Vec<Option<(Name, Name, Name)>> = vec![None; nm];
    let mut nminors = None;
    for r in &recs {
        let ConstantInfo::Recursor(rv) = env.get(r)? else { return None };
        if rv.nmotives as usize != nm || rv.cval.lparams.len() != iv.cval.lparams.len() + 1 {
            return None;
        }
        if *nminors.get_or_insert(rv.nminors as usize) != rv.nminors as usize {
            return None;
        }
        let own = crate::util::rec_layout(rv)?.own;
        let slot = names.get_mut(own)?;
        if slot.is_some() {
            return None;
        }
        *slot = Some((r.clone(), aux_name(r, "below")?, aux_name(r, "brecOn")?));
    }
    let names = names.into_iter().collect::<Option<Vec<_>>>()?;
    let mut k = 0;
    let uname = loop {
        let n = if k == 0 { Name::from("u") } else { Name::from(format!("u_{k}").as_str()) };
        if !iv.cval.lparams.contains(&n) {
            break n;
        }
        k += 1;
    };
    let mut lparams = vec![uname.clone()];
    lparams.extend(iv.cval.lparams.iter().cloned());
    let u = Level::param(uname);
    let one_u = Level::max(&Level::one(), &u);
    let ilv = iv.cval.lparams.iter().map(|n| Level::param(n.clone())).collect();
    Some(BlockShape { lparams, u, one_u, ilv, np: iv.nparams as usize, names, nminors: nminors? })
}

/// The block's parameters and motives as locals, and the recursor's type
/// after them (starting at the minor premises, over the motive locals).
struct BlockOpened {
    ps: Vec<Expr>,
    motives: Vec<Expr>,
    /// Per motive: its index locals and major local (pushed on demand by
    /// [`open_domain`]); here just the motive types.
    motive_tys: Vec<Expr>,
    /// Minor premise types over `ps` and `motives`.
    minors: Vec<Expr>,
}

fn block_open(m: &mut Meta, env: &Environment, sh: &BlockShape) -> Option<BlockOpened> {
    let ConstantInfo::Recursor(rv) = env.get(&sh.names[0].0)? else { return None };
    let mut lv = vec![sh.u.clone()];
    lv.extend(sh.ilv.iter().cloned());
    let mut rty = rv.cval.ty.instantiate_lparams(&rv.cval.lparams, &lv);
    let mut ps = Vec::new();
    for _ in 0..sh.np {
        let ExprKind::Pi(n, _, d, b) = rty.kind() else { return None };
        let x = m.push_local(n.clone(), BinderInfo::Implicit, d.clone());
        rty = b.instantiate1(&x);
        ps.push(x);
    }
    let mut motives = Vec::new();
    let mut motive_tys = Vec::new();
    for _ in 0..sh.names.len() {
        let ExprKind::Pi(n, _, d, b) = rty.kind() else { return None };
        let x = m.push_local(n.clone(), BinderInfo::Implicit, d.clone());
        motive_tys.push(d.clone());
        rty = b.instantiate1(&x);
        motives.push(x);
    }
    let mut minors = Vec::new();
    for _ in 0..sh.nminors {
        let ExprKind::Pi(_, _, d, b) = rty.kind() else { return None };
        if b.has_loose_bvar(0) {
            return None;
        }
        minors.push(d.clone());
        rty = b.instantiate1(&Expr::sort(Level::zero()));
    }
    Some(BlockOpened { ps, motives, motive_tys, minors })
}

/// Open motive `k`'s domain `(is) → (t : D) → Sort u`: the index locals and
/// the major local (implicit indices, explicit major).
fn open_domain(m: &mut Meta, mty: &Expr) -> Option<(Vec<Expr>, Expr)> {
    let mut is = Vec::new();
    let mut t = mty.clone();
    loop {
        let ExprKind::Pi(n, _, d, b) = t.kind() else { return None };
        if !b.is_pi() {
            let x = m.push_local(Name::from("t"), BinderInfo::Default, d.clone());
            return Some((is, x));
        }
        let x = m.push_local(n.clone(), BinderInfo::Implicit, d.clone());
        t = b.instantiate1(&x);
        is.push(x);
    }
}

/// One binder of a minor premise: a field, or an induction hypothesis
/// `motive_j js a` (`j`, `js`, `a`, over the minor's locals).
pub(crate) enum MinorBinder {
    Field,
    Ih(usize, Vec<Expr>, Expr),
}

/// Open the minor premise type `orig` (over the motive locals) and, in
/// parallel, its instance `inst` for other motives: the locals of `inst`,
/// the classification of each binder, and `orig`'s conclusion
/// `motive_j js (c ps fields)` as `(j, js, c ps fields)` over those locals.
#[allow(clippy::type_complexity)]
pub(crate) fn open_minor_pair(
    m: &mut Meta,
    motives: &[Expr],
    orig: &Expr,
    inst: &Expr,
) -> Option<(Vec<Expr>, Vec<MinorBinder>, (usize, Vec<Expr>, Expr))> {
    let motive_idx = |e: &Expr| motives.iter().position(|x| x == e);
    let mut zs: Vec<Expr> = Vec::new();
    let mut kinds = Vec::new();
    let (mut o, mut t) = (orig.clone(), inst.clone());
    while let (ExprKind::Pi(_, _, od, ob), ExprKind::Pi(n, bi, d, b)) = (o.kind(), t.kind()) {
        let od = beta_pis(od);
        if od.is_pi() {
            // A reflexive field or hypothesis.
            return None;
        }
        let (h, a) = od.get_app_fn_args();
        let kind = match motive_idx(h) {
            Some(j) => {
                let (js, x) = a.split_at(a.len().checked_sub(1)?);
                MinorBinder::Ih(j, js.to_vec(), x[0].clone())
            }
            None => MinorBinder::Field,
        };
        let z = m.push_local(n.clone(), *bi, beta_pis(d));
        o = ob.instantiate1(&z);
        t = b.instantiate1(&z);
        zs.push(z);
        kinds.push(kind);
    }
    if o.is_pi() || t.is_pi() {
        return None;
    }
    let o = head_beta(&o);
    let (h, a) = o.get_app_fn_args();
    let j = motive_idx(h)?;
    let (js, c) = a.split_at(a.len().checked_sub(1)?);
    Some((zs, kinds, (j, js.to_vec(), c[0].clone())))
}

pub(crate) fn instantiate_minor(after_motives_minor: &Expr, motives: &[Expr], new: &[Expr]) -> Expr {
    let ids: Vec<kernel::FVarId> = motives.iter().filter_map(|x| x.as_fvar()).collect();
    after_motives_minor.abstract_fvars(&ids).instantiate_rev(new)
}

/// `below` for every motive of the mutual or nested block of `ind` (to be
/// added before [`block_brecon_decls`] is called). `None` if the block is
/// not mutual or nested, is reflexive, eliminates only into `Prop`, or
/// already has them.
pub(crate) fn block_below_decls(env: &Environment, ind: &Name) -> Option<Vec<Declaration>> {
    let sh = block_shape(env, ind)?;
    if sh.names.iter().any(|(_, b, r)| env.contains(b) || env.contains(r)) {
        return None;
    }
    let mut m = Meta::with_lparams(env, sh.lparams.clone());
    let o = block_open(&mut m, env, &sh)?;
    let sort = Expr::sort(sh.one_u.clone());
    // The motives `fun is t => Sort (max 1 u)`.
    let mut bms = Vec::new();
    for mty in &o.motive_tys {
        let len = m.num_locals();
        let (is, t) = open_domain(&mut m, mty)?;
        let mut gen_ = is;
        gen_.push(t);
        bms.push(m.mk_lambda_fvars(&gen_, &sort).ok()?);
        m.pop_locals_to(len);
    }
    let mut minors = Vec::new();
    for mty in &o.minors {
        let len = m.num_locals();
        let inst = instantiate_minor(mty, &o.motives, &bms);
        let (zs, kinds, _) = open_minor_pair(&mut m, &o.motives, mty, &inst)?;
        let mut tuple = punit(sh.one_u.clone());
        for (z, k) in zs.iter().zip(&kinds).rev() {
            if let MinorBinder::Ih(j, js, a) = k {
                let ma = Expr::app(Expr::apps(o.motives[*j].clone(), js.iter().cloned()), a.clone());
                let comp = pprod(sh.u.clone(), sh.one_u.clone(), ma, z.clone());
                tuple = pprod(sh.one_u.clone(), sh.one_u.clone(), comp, tuple);
            }
        }
        minors.push(m.mk_lambda_fvars(&zs, &tuple).ok()?);
        m.pop_locals_to(len);
    }
    let mut out = Vec::new();
    for (k, (rec, below, _)) in sh.names.iter().enumerate() {
        let len = m.num_locals();
        let (is, t) = open_domain(&mut m, &o.motive_tys[k])?;
        let mut gen_ = is;
        gen_.push(t);
        let mut rl = vec![sh.one_u.succ()];
        rl.extend(sh.ilv.iter().cloned());
        let mut args = o.ps.clone();
        args.extend(bms.iter().cloned());
        args.extend(minors.iter().cloned());
        args.extend(gen_.iter().cloned());
        let body = Expr::apps(Expr::cnst(rec.clone(), rl), args);
        let mut xs = o.ps.clone();
        xs.extend(o.motives.iter().cloned());
        xs.extend(gen_);
        let value = m.mk_lambda_fvars(&xs, &body).ok()?;
        let ty = m.mk_pi_fvars(&xs, &sort).ok()?;
        m.pop_locals_to(len);
        out.push(Declaration::Definition {
            name: below.clone(),
            lparams: sh.lparams.clone(),
            ty,
            value,
            hint: Some(ReducibilityHint::Abbrev),
        });
    }
    Some(out)
}

/// `brecOn` for every motive of the mutual or nested block of `ind` (its
/// `below`s must be in `env`).
pub(crate) fn block_brecon_decls(env: &Environment, ind: &Name) -> Option<Vec<Declaration>> {
    let sh = block_shape(env, ind)?;
    if sh.names.iter().any(|(_, b, r)| !env.contains(b) || env.contains(r)) {
        return None;
    }
    let mut m = Meta::with_lparams(env, sh.lparams.clone());
    let o = block_open(&mut m, env, &sh)?;
    let mut blv = vec![sh.u.clone()];
    blv.extend(sh.ilv.iter().cloned());
    let below_app = |k: usize, js: &[Expr], t: &Expr| {
        let mut a = o.ps.clone();
        a.extend(o.motives.iter().cloned());
        a.extend(js.iter().cloned());
        a.push(t.clone());
        Expr::apps(Expr::cnst(sh.names[k].1.clone(), blv.clone()), a)
    };
    let motive_app =
        |k: usize, js: &[Expr], t: &Expr| Expr::app(Expr::apps(o.motives[k].clone(), js.iter().cloned()), t.clone());
    // F_k : (is) → (t : D_k) → B_k ps motives is t → motive_k is t, and the
    // recursion's motives `fun is t => PProd (motive_k is t) (B_k … is t)`.
    let mut fs = Vec::new();
    let mut gms = Vec::new();
    for (k, mty) in o.motive_tys.iter().enumerate() {
        let len = m.num_locals();
        let (is, t) = open_domain(&mut m, mty)?;
        let mut gen_ = is.clone();
        gen_.push(t.clone());
        let fty = m.mk_pi_fvars(&gen_, &Expr::arrow(below_app(k, &is, &t), motive_app(k, &is, &t))).ok()?;
        let gm_body = pprod(sh.u.clone(), sh.one_u.clone(), motive_app(k, &is, &t), below_app(k, &is, &t));
        gms.push(m.mk_lambda_fvars(&gen_, &gm_body).ok()?);
        m.pop_locals_to(len);
        let name = if o.motive_tys.len() == 1 { Name::from("F") } else { Name::from(format!("F_{}", k + 1).as_str()) };
        fs.push((name, fty));
    }
    let mut minors = Vec::new();
    {
        let len = m.num_locals();
        let f_locals: Vec<Expr> =
            fs.iter().map(|(n, t)| m.push_local(n.clone(), BinderInfo::Default, t.clone())).collect();
        for mty in &o.minors {
            let len2 = m.num_locals();
            let inst = instantiate_minor(mty, &o.motives, &gms);
            let (zs, kinds, (j, js, capp)) = open_minor_pair(&mut m, &o.motives, mty, &inst)?;
            let mut b = Expr::cnst(Name::from_dotted("PUnit.unit"), vec![sh.one_u.clone()]);
            let mut bty = punit(sh.one_u.clone());
            for (z, k) in zs.iter().zip(&kinds).rev() {
                if let MinorBinder::Ih(..) = k {
                    let ihty = m.infer_type(z).ok()?;
                    b = Expr::apps(
                        Expr::cnst(Name::from_dotted("PProd.mk"), vec![sh.one_u.clone(), sh.one_u.clone()]),
                        [ihty.clone(), bty.clone(), z.clone(), b],
                    );
                    bty = pprod(sh.one_u.clone(), sh.one_u.clone(), ihty, bty);
                }
            }
            let fapp = Expr::apps(f_locals[j].clone(), js.iter().cloned().chain([capp.clone(), b.clone()]));
            let pair = Expr::apps(
                Expr::cnst(Name::from_dotted("PProd.mk"), vec![sh.u.clone(), sh.one_u.clone()]),
                [motive_app(j, &js, &capp), below_app(j, &js, &capp), fapp, b],
            );
            let minor = m.mk_lambda_fvars(&zs, &pair).ok()?;
            m.pop_locals_to(len2);
            // Over the `F` locals, abstracted below.
            minors.push(minor);
        }
        let mut out = Vec::new();
        for (k, (rec, _, brec)) in sh.names.iter().enumerate() {
            let len2 = m.num_locals();
            let (is, t) = open_domain(&mut m, &o.motive_tys[k])?;
            let mut gen_ = is.clone();
            gen_.push(t.clone());
            let mut rl = vec![sh.one_u.clone()];
            rl.extend(sh.ilv.iter().cloned());
            let mut args = o.ps.clone();
            args.extend(gms.iter().cloned());
            args.extend(minors.iter().cloned());
            args.extend(gen_.iter().cloned());
            let body = Expr::proj(Name::from("PProd"), 0, Expr::apps(Expr::cnst(rec.clone(), rl), args));
            // ps motives is t F_1 … F_n (the `F`s were pushed before `is t`,
            // so abstract them in this order explicitly).
            let mut xs = o.ps.clone();
            xs.extend(o.motives.iter().cloned());
            xs.extend(gen_);
            xs.extend(f_locals.iter().cloned());
            let value = m.mk_lambda_fvars(&xs, &body).ok()?;
            let ty = m.mk_pi_fvars(&xs, &motive_app(k, &is, &t)).ok()?;
            m.pop_locals_to(len2);
            out.push(Declaration::Definition {
                name: brec.clone(),
                lparams: sh.lparams.clone(),
                ty,
                value,
                hint: Some(ReducibilityHint::Abbrev),
            });
        }
        m.pop_locals_to(len);
        Some(out)
    }
}

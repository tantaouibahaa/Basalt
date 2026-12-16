//! Inductive blocks: validation and recursor generation (Lean 4 conventions).
//!
//! Telescopes are handled with de Bruijn *levels*: every piece of a
//! constructor (field types, recursive-field shapes, result indices) is kept
//! relative to its own context `[params, fields so far, ...]`, and `remap`
//! moves it into the context of the recursor type or rule being built,
//! where motives and minor premises sit between the parameters and fields.

use crate::env::{Const, Env, Kind as CK, Rule};
use crate::expr::*;
use crate::level::{self, Level};
use crate::name::Name;
use crate::tc::{R, TC, fail};
use std::collections::HashSet;

pub struct IndType {
    pub name: Name,
    pub ty: Expr,
    pub ctors: Vec<(Name, Expr)>,
}

struct Field {
    /// Valid at depth `np + i`.
    ty: Expr,
    sort: Level,
}

/// A recursive field `(ys) → T_target params idx`.
struct RecField {
    pos: usize,
    /// `ys[j]` valid at depth `np + pos + j`.
    ys: Vec<Expr>,
    target: usize,
    /// Valid at depth `np + pos + ys.len()`.
    idx: Vec<Expr>,
}

struct CtorData {
    name: Name,
    fields: Vec<Field>,
    /// All result arguments, valid at depth `np + nfields`.
    ret_args: Vec<Expr>,
    recs: Vec<RecField>,
}

struct Block<'a> {
    names: Vec<Name>,
    lv: Vec<Level>,
    np: usize,
    nidx: Vec<usize>,
    input: &'a [IndType],
}

impl Block<'_> {
    fn in_block(&self, n: &Name) -> bool {
        self.names.contains(n)
    }

    /// `T_k params idx` with the declared levels, the parameters as the
    /// outermost `np` variables and indices free of the block.
    fn valid_app(&self, t: &Expr, depth: usize) -> Option<usize> {
        let (h, args) = head_args(t);
        let Kind::Const(n, ls) = &h.kind else {
            return None;
        };
        let k = self.names.iter().position(|m| m == n)?;
        if **ls != *self.lv || args.len() != self.np + self.nidx[k] || depth < self.np {
            return None;
        }
        for (p, a) in args[..self.np].iter().enumerate() {
            if !eq(a, &var(depth, p)) {
                return None;
            }
        }
        if args[self.np..].iter().any(|a| mentions(a, &|n| self.in_block(n))) {
            return None;
        }
        Some(k)
    }

    /// Lean's `check_uniform_ind_occs`: every syntactic occurrence of a block
    /// type is applied to the block's levels and the parameters.
    fn uniform(&self, e: &Expr, off: usize) -> R<()> {
        match &e.kind {
            Kind::App(..) | Kind::Const(..) => {
                let (h, args) = head_args(e);
                if let Kind::Const(n, ls) = &h.kind
                    && self.in_block(n)
                {
                    let ok = args.len() >= self.np
                        && off >= self.np
                        && **ls == *self.lv
                        && (0..self.np).all(|p| matches!(args[p].kind, Kind::BVar(i) if i as usize == off - 1 - p));
                    if !ok {
                        return fail(format!(
                            "invalid occurrence of {n}: it must be applied to the block's levels and parameters"
                        ));
                    }
                    for a in &args[self.np..] {
                        self.uniform(a, off)?;
                    }
                    return Ok(());
                }
                if !args.is_empty() {
                    self.uniform(&h, off)?;
                }
                for a in &args {
                    self.uniform(a, off)?;
                }
                Ok(())
            }
            Kind::Lam(d, b) | Kind::Pi(d, b) => {
                self.uniform(d, off)?;
                self.uniform(b, off + 1)
            }
            Kind::Let(t, v, b) => {
                self.uniform(t, off)?;
                self.uniform(v, off)?;
                self.uniform(b, off + 1)
            }
            Kind::Proj(_, _, x) => self.uniform(x, off),
            _ => Ok(()),
        }
    }

    fn positivity(&self, tc: &mut TC, t: &Expr) -> R<()> {
        let t = tc.whnf(t)?;
        if !mentions(&t, &|n| self.in_block(n)) {
            return Ok(());
        }
        if let Kind::Pi(d, b) = &t.kind {
            if mentions(d, &|n| self.in_block(n)) {
                return fail("non-positive occurrence of a type being declared");
            }
            tc.push(d.clone());
            let r = self.positivity(tc, b);
            tc.pop();
            return r;
        }
        if self.valid_app(&t, tc.ctx_len()).is_some() {
            return Ok(());
        }
        fail("invalid occurrence of a type being declared")
    }

    fn rec_field(&self, tc: &mut TC, d: &Expr, pos: usize) -> R<Option<RecField>> {
        let mut t = tc.whnf(d)?;
        let mut ys = Vec::new();
        while let Kind::Pi(y, b) = &t.kind {
            let (y, b) = (y.clone(), b.clone());
            ys.push(y.clone());
            tc.push(y);
            t = match tc.whnf(&b) {
                Ok(t) => t,
                Err(e) => {
                    tc.truncate_ctx(tc.ctx_len() - ys.len());
                    return Err(e);
                }
            };
        }
        let r = self.valid_app(&t, tc.ctx_len()).map(|target| RecField {
            pos,
            idx: head_args(&t).1[self.np..].to_vec(),
            ys: ys.clone(),
            target,
        });
        tc.truncate_ctx(tc.ctx_len() - ys.len());
        Ok(r)
    }
}

fn rec_name(n: &Name) -> Name {
    n.str("rec")
}

/// Check an inductive block and add its types, constructors and recursors.
/// With `nested` (the file declares `FEAT nested-inductive`), a block with
/// nested occurrences goes through `nested::add_nested`; every other block
/// is checked exactly as without the feature.
pub fn add_block(env: &mut Env, lparams: &[Name], np: usize, input: &[IndType], nested: bool) -> R<()> {
    if nested && crate::nested::has_nested_occurrence(env, np, input) {
        return crate::nested::add_nested(env, lparams, np, input);
    }
    add_inductive(env, lparams, np, input)
}

/// Check an ordinary (possibly mutual) block and add its constants.
pub fn add_inductive(env: &mut Env, lparams: &[Name], np: usize, input: &[IndType]) -> R<()> {
    admit(env, lparams, np, input)?;
    let nat = cnst(Name::of("Nat"), vec![]);
    if is_standard(lparams, np, input, "Nat", &[("Nat.zero", nat.clone()), ("Nat.succ", pi(nat.clone(), nat))]) {
        env.nat = true;
    }
    let b = cnst(Name::of("Bool"), vec![]);
    if is_standard(lparams, np, input, "Bool", &[("Bool.false", b.clone()), ("Bool.true", b)]) {
        env.bool = true;
    }
    Ok(())
}

/// What admitting a block leaves for a caller that re-checks its constants
/// after renaming them (nested blocks): the recursors' universe parameters
/// and one iota case per constructor.
pub(crate) struct Admitted {
    pub rec_lparams: Vec<Name>,
    pub cases: Vec<IotaCase>,
}

/// `rec params motives minors indices (c params fields)` in the context
/// `[params, motives, minors, fields]` (each type valid at its own depth).
pub(crate) struct IotaCase {
    pub ctor: Name,
    pub ctx: Vec<Expr>,
    pub lhs: Expr,
}

/// The parameter types of a block, as `admit` reads them: the first `np`
/// binders of the first type, with the spine put in whnf. The types must
/// already be known to be well typed.
pub(crate) fn param_types(env: &Env, lparams: &[Name], np: usize, ty: &Expr) -> R<Vec<Expr>> {
    let mut tc = TC::new(env, lparams.to_vec());
    let mut ty = tc.whnf(ty)?;
    let mut out = Vec::new();
    while out.len() < np {
        let Kind::Pi(d, b) = &ty.kind else {
            return fail("the type has fewer binders than the declared number of parameters");
        };
        out.push(d.clone());
        tc.push(d.clone());
        let b = b.clone();
        ty = tc.whnf(&b)?;
    }
    Ok(out)
}

/// Lean's `check_uniform_ind_occs` on the constructor types of `input`.
pub(crate) fn check_uniform(lparams: &[Name], np: usize, input: &[IndType]) -> R<()> {
    let block = Block {
        names: input.iter().map(|t| t.name.clone()).collect(),
        lv: lparams.iter().map(|p| Level::Param(p.clone())).collect(),
        np,
        nidx: vec![],
        input,
    };
    for t in input {
        for (_, cty) in &t.ctors {
            block.uniform(cty, 0)?;
        }
    }
    Ok(())
}

/// Check a block and add its types, constructors and recursors, then
/// re-check the recursors and iota rules (`check_iota`).
pub(crate) fn admit(env: &mut Env, lparams: &[Name], np: usize, input: &[IndType]) -> R<Admitted> {
    if input.is_empty() {
        return fail("empty inductive block");
    }
    let mut seen = HashSet::new();
    for t in input {
        let mut names = vec![t.name.clone(), rec_name(&t.name)];
        names.extend(t.ctors.iter().map(|c| c.0.clone()));
        for n in names {
            if env.contains(&n) || !seen.insert(n.clone()) {
                return fail(format!("{n} is already declared"));
            }
        }
        if t.ty.lbr > 0 || t.ctors.iter().any(|c| c.1.lbr > 0) {
            return fail("declaration has loose bound variables");
        }
    }
    let lv: Vec<Level> = lparams.iter().map(|p| Level::Param(p.clone())).collect();
    let mut block =
        Block { names: input.iter().map(|t| t.name.clone()).collect(), lv: lv.clone(), np, nidx: vec![], input };
    for t in input {
        for (_, cty) in &t.ctors {
            block.uniform(cty, 0)?;
        }
    }

    // The types: shared parameters, indices, a common result sort.
    let mut param_tys: Vec<Expr> = Vec::new();
    let mut idx_tys: Vec<Vec<Expr>> = Vec::new();
    let mut rl = Level::Zero;
    {
        let mut tc = TC::new(env, lparams.to_vec());
        for (j, t) in input.iter().enumerate() {
            tc.sort_of(&t.ty, true)?;
            let mut ty = tc.whnf(&t.ty)?;
            let mut idx = Vec::new();
            let mut i = 0;
            while let Kind::Pi(d, b) = &ty.kind {
                if i < np {
                    if j == 0 {
                        param_tys.push(d.clone());
                    } else if !tc.defeq(d, &param_tys[i])? {
                        return fail("the types of a mutual block must have the same parameters");
                    }
                    tc.push(param_tys[i].clone());
                } else {
                    idx.push(d.clone());
                    tc.push(d.clone());
                }
                let b = b.clone();
                ty = tc.whnf(&b)?;
                i += 1;
            }
            if i < np {
                return fail("the type has fewer binders than the declared number of parameters");
            }
            let Kind::Sort(l) = &ty.kind else {
                return fail("the type does not end in a sort");
            };
            if j == 0 {
                rl = l.clone();
            } else if !level::equiv(l, &rl) {
                return fail("the types of a mutual block must live in the same universe");
            }
            tc.truncate_ctx(0);
            idx_tys.push(idx);
        }
    }
    block.nidx = idx_tys.iter().map(|v| v.len()).collect();

    // Constructors are checked with the types present as axioms.
    for t in input {
        env.insert(Const { name: t.name.clone(), lparams: lparams.to_vec(), ty: t.ty.clone(), kind: CK::Axiom });
    }
    let ctors = check_ctors(env, lparams, &block, &param_tys, &rl);
    let ctors = match ctors {
        Ok(c) => c,
        Err(e) => {
            for t in input {
                env.remove(&t.name);
            }
            return Err(e);
        }
    };

    // Metadata.
    let mut is_rec = false;
    let mut is_reflexive = false;
    for t in input {
        for (_, cty) in &t.ctors {
            let mut ty = cty;
            while let Kind::Pi(d, b) = &ty.kind {
                if mentions(d, &|n| block.in_block(n)) {
                    is_rec = true;
                    if matches!(d.kind, Kind::Pi(..)) {
                        is_reflexive = true;
                    }
                }
                ty = b;
            }
        }
    }
    let is_prop = level::is_zero(&rl);
    let large = if level::is_nonzero(&rl) {
        true
    } else if input.len() > 1 {
        false
    } else {
        match ctors[0].as_slice() {
            [] => true,
            [c] => {
                let depth = np + c.fields.len();
                c.fields
                    .iter()
                    .enumerate()
                    .all(|(i, f)| level::is_zero(&f.sort) || c.ret_args.iter().any(|a| eq(a, &var(depth, np + i))))
            }
            _ => false,
        }
    };
    let k = input.len() == 1 && is_prop && ctors[0].len() == 1 && ctors[0][0].fields.is_empty();
    let mut rec_lparams = lparams.to_vec();
    let elim = if large {
        let mut u = Name::of("u");
        let mut i = 1;
        while lparams.contains(&u) {
            u = Name::of(&format!("u_{i}"));
            i += 1;
        }
        rec_lparams.insert(0, u.clone());
        Level::Param(u)
    } else {
        Level::Zero
    };
    let rec_lv: Vec<Level> = rec_lparams.iter().map(|p| Level::Param(p.clone())).collect();

    let built = build_recursors(&block, &param_tys, &idx_tys, &ctors, &elim, &rec_lv);

    // Install.
    let all: Vec<Name> = block.names.clone();
    for (j, t) in input.iter().enumerate() {
        env.insert(Const {
            name: t.name.clone(),
            lparams: lparams.to_vec(),
            ty: t.ty.clone(),
            kind: CK::Induct {
                nparams: np,
                nindices: idx_tys[j].len(),
                all: all.clone(),
                ctors: t.ctors.iter().map(|c| c.0.clone()).collect(),
                is_rec,
                is_reflexive,
                is_prop,
            },
        });
    }
    for (j, t) in input.iter().enumerate() {
        for (ci, (cn, cty)) in t.ctors.iter().enumerate() {
            env.insert(Const {
                name: cn.clone(),
                lparams: lparams.to_vec(),
                ty: cty.clone(),
                kind: CK::Ctor { induct: t.name.clone(), cidx: ci, nparams: np, nfields: ctors[j][ci].fields.len() },
            });
        }
    }
    let nminors: usize = ctors.iter().map(|c| c.len()).sum();
    for (j, (ty, rules)) in built.recs.into_iter().enumerate() {
        env.insert(Const {
            name: rec_name(&input[j].name),
            lparams: rec_lparams.clone(),
            ty,
            kind: CK::Rec {
                all: all.clone(),
                induct: input[j].name.clone(),
                nparams: np,
                nindices: idx_tys[j].len(),
                nmotives: input.len(),
                nminors,
                k,
                rules,
            },
        });
    }

    let cases = iota_cases(&block, &rec_lparams, &built.prefix, &ctors);
    let recs: Vec<Name> = block.names.iter().map(rec_name).collect();
    check_iota(env, &rec_lparams, &recs, &cases, &|e| Ok(e.clone()))?;
    Ok(Admitted { rec_lparams, cases })
}

fn check_ctors(env: &Env, lparams: &[Name], block: &Block, param_tys: &[Expr], rl: &Level) -> R<Vec<Vec<CtorData>>> {
    let np = block.np;
    let mut tc = TC::new(env, lparams.to_vec());
    let mut out = Vec::new();
    for (j, t) in block.input.iter().enumerate() {
        let mut cs = Vec::new();
        for (cn, cty) in &t.ctors {
            tc.truncate_ctx(0);
            tc.infer(cty, true)?;
            let mut ty = cty.clone();
            let mut i = 0;
            let mut fields: Vec<Field> = Vec::new();
            let mut recs = Vec::new();
            while let Kind::Pi(d, b) = &ty.kind {
                if i < np {
                    if !tc.defeq(d, &param_tys[i])? {
                        return fail(format!("{cn}: parameter {i} does not match the block's parameters"));
                    }
                    tc.push(param_tys[i].clone());
                } else {
                    let s = tc.sort_of(d, false)?;
                    if !(level::is_zero(rl) || level::geq(rl, &s)) {
                        return fail(format!("{cn}: universe level of field {} is too big", i - np));
                    }
                    block.positivity(&mut tc, d)?;
                    if let Some(r) = block.rec_field(&mut tc, d, i - np)? {
                        recs.push(r);
                    }
                    fields.push(Field { ty: d.clone(), sort: s });
                    tc.push(d.clone());
                }
                let b = b.clone();
                ty = b;
                i += 1;
            }
            if i < np || block.valid_app(&ty, tc.ctx_len()) != Some(j) {
                return fail(format!("{cn}: invalid result type"));
            }
            cs.push(CtorData { name: cn.clone(), fields, ret_args: head_args(&ty).1, recs });
        }
        out.push(cs);
    }
    Ok(out)
}

struct Built {
    /// Per type: recursor type and rules.
    recs: Vec<(Expr, Vec<Rule>)>,
    /// Parameter, motive and minor types (each valid at its own depth).
    prefix: Vec<Expr>,
}

fn build_recursors(
    block: &Block,
    param_tys: &[Expr],
    idx_tys: &[Vec<Expr>],
    ctors: &[Vec<CtorData>],
    elim: &Level,
    rec_lv: &[Level],
) -> Built {
    let np = block.np;
    let m = block.names.len();
    let lv = &block.lv;
    let ind = |k: usize| cnst(block.names[k].clone(), lv.clone());
    let flat: Vec<(usize, &CtorData)> =
        ctors.iter().enumerate().flat_map(|(j, cs)| cs.iter().map(move |c| (j, c))).collect();
    let nminors = flat.len();

    // Motive j at depth np + j: (indices) → (t : T_j params indices) → Sort elim.
    let mut motives = Vec::new();
    for (j, idx) in idx_tys.iter().enumerate() {
        let base = np + j;
        let ni = idx.len();
        let map = |l: usize| if l < np { l } else { l + j };
        let mut doms: Vec<Expr> = (0..ni).map(|i| remap(&idx[i], np + i, base + i, &map)).collect();
        let d = base + ni;
        doms.push(apps(ind(j), (0..np).map(|p| var(d, p)).chain((0..ni).map(|i| var(d, base + i)))));
        motives.push(pis(doms, sort(elim.clone())));
    }

    // Minor q at depth np + m + q: fields, then IHs, → motive idx (c params fields).
    let mut minors = Vec::new();
    for (q, (j, c)) in flat.iter().enumerate() {
        let b0 = np + m + q;
        let nf = c.fields.len();
        let fmap = |l: usize| if l < np { l } else { b0 + (l - np) };
        let mut doms: Vec<Expr> =
            c.fields.iter().enumerate().map(|(i, f)| remap(&f.ty, np + i, b0 + i, &fmap)).collect();
        for (r, rf) in c.recs.iter().enumerate() {
            let base = b0 + nf + r;
            let ymap = |l: usize| {
                if l < np {
                    l
                } else if l < np + rf.pos {
                    b0 + (l - np)
                } else {
                    base + (l - np - rf.pos)
                }
            };
            let ny = rf.ys.len();
            let ydoms: Vec<Expr> =
                rf.ys.iter().enumerate().map(|(jj, y)| remap(y, np + rf.pos + jj, base + jj, &ymap)).collect();
            let d = base + ny;
            let idx = rf.idx.iter().map(|x| remap(x, np + rf.pos + ny, d, &ymap));
            let fapp = apps(var(d, b0 + rf.pos), (0..ny).map(|jj| var(d, base + jj)));
            doms.push(pis(ydoms, app(apps(var(d, np + rf.target), idx), fapp)));
        }
        let d = b0 + nf + c.recs.len();
        let idx = c.ret_args[np..].iter().map(|x| remap(x, np + nf, d, &fmap));
        let capp =
            apps(cnst(c.name.clone(), lv.clone()), (0..np).map(|p| var(d, p)).chain((0..nf).map(|i| var(d, b0 + i))));
        minors.push(pis(doms, app(apps(var(d, np + j), idx), capp)));
    }

    let prefix: Vec<Expr> = param_tys.iter().chain(&motives).chain(&minors).cloned().collect();
    let e0 = np + m + nminors;
    let mut recs = Vec::new();
    for (dj, idx) in idx_tys.iter().enumerate() {
        let ni = idx.len();
        let imap = |l: usize| if l < np { l } else { e0 + (l - np) };
        let mut doms = prefix.clone();
        doms.extend((0..ni).map(|i| remap(&idx[i], np + i, e0 + i, &imap)));
        let d = e0 + ni;
        doms.push(apps(ind(dj), (0..np).map(|p| var(d, p)).chain((0..ni).map(|i| var(d, e0 + i)))));
        let d2 = d + 1;
        let body = app(apps(var(d2, np + dj), (0..ni).map(|i| var(d2, e0 + i))), var(d2, d));
        let ty = pis(doms, body);

        // Rules: fun params motives minors fields => minor fields ihs.
        let mut rules = Vec::new();
        for (q, (j, c)) in flat.iter().enumerate() {
            if *j != dj {
                continue;
            }
            let nf = c.fields.len();
            let fmap = |l: usize| if l < np { l } else { e0 + (l - np) };
            let fdoms: Vec<Expr> =
                c.fields.iter().enumerate().map(|(i, f)| remap(&f.ty, np + i, e0 + i, &fmap)).collect();
            let f0 = e0 + nf;
            let mut args: Vec<Expr> = (0..nf).map(|i| var(f0, e0 + i)).collect();
            for rf in &c.recs {
                let ymap = |l: usize| {
                    if l < np {
                        l
                    } else if l < np + rf.pos {
                        e0 + (l - np)
                    } else {
                        f0 + (l - np - rf.pos)
                    }
                };
                let ny = rf.ys.len();
                let ydoms: Vec<Expr> =
                    rf.ys.iter().enumerate().map(|(jj, y)| remap(y, np + rf.pos + jj, f0 + jj, &ymap)).collect();
                let g = f0 + ny;
                let inner = apps(
                    cnst(rec_name(&block.names[rf.target]), rec_lv.to_vec()),
                    (0..e0)
                        .map(|l| var(g, l))
                        .chain(rf.idx.iter().map(|x| remap(x, np + rf.pos + ny, g, &ymap)))
                        .chain(std::iter::once(apps(var(g, e0 + rf.pos), (0..ny).map(|jj| var(g, f0 + jj))))),
                );
                args.push(lams(ydoms, inner));
            }
            let body = apps(var(f0, np + m + q), args);
            let mut ldoms = prefix.clone();
            ldoms.extend(fdoms);
            rules.push(Rule { ctor: c.name.clone(), nfields: nf, rhs: lams(ldoms, body) });
        }
        recs.push((ty, rules));
    }
    Built { recs, prefix }
}

/// One iota case per constructor: the recursor of its type applied to the
/// prefix variables, the constructor's indices and the constructor applied
/// to the parameters and fields.
fn iota_cases(block: &Block, rec_lparams: &[Name], prefix: &[Expr], ctors: &[Vec<CtorData>]) -> Vec<IotaCase> {
    let np = block.np;
    let e0 = prefix.len();
    let rec_lv: Vec<Level> = rec_lparams.iter().map(|p| Level::Param(p.clone())).collect();
    let mut out = Vec::new();
    for (j, cs) in ctors.iter().enumerate() {
        let rn = rec_name(&block.names[j]);
        for c in cs {
            let nf = c.fields.len();
            let mut ctx = prefix.to_vec();
            let fmap = |l: usize| if l < np { l } else { e0 + (l - np) };
            for (i, f) in c.fields.iter().enumerate() {
                ctx.push(remap(&f.ty, np + i, e0 + i, &fmap));
            }
            let f0 = e0 + nf;
            let capp = apps(
                cnst(c.name.clone(), block.lv.clone()),
                (0..np).map(|p| var(f0, p)).chain((0..nf).map(|i| var(f0, e0 + i))),
            );
            let lhs = apps(
                cnst(rn.clone(), rec_lv.clone()),
                (0..e0)
                    .map(|l| var(f0, l))
                    .chain(c.ret_args[np..].iter().map(|x| remap(x, np + nf, f0, &fmap)))
                    .chain(std::iter::once(capp)),
            );
            out.push(IotaCase { ctor: c.name.clone(), ctx, lhs });
        }
    }
    out
}

/// Defense in depth: the recursor types `recs` are well typed, and every
/// iota rule fires on its constructor and preserves types. `map` renames
/// the cases into the constants of `env` (the identity, except for nested
/// blocks, whose auxiliary constants are translated back).
pub(crate) fn check_iota(
    env: &Env,
    rec_lparams: &[Name],
    recs: &[Name],
    cases: &[IotaCase],
    map: &dyn Fn(&Expr) -> R<Expr>,
) -> R<()> {
    let mut tc = TC::new(env, rec_lparams.to_vec());
    for rn in recs {
        let Some(c) = env.get(rn) else {
            return fail(format!("internal: recursor {rn} is missing"));
        };
        let rty = c.ty.clone();
        tc.sort_of(&rty, true)?;
    }
    for case in cases {
        tc.truncate_ctx(0);
        for d in &case.ctx {
            tc.push(map(d)?);
        }
        let lhs = map(&case.lhs)?;
        let expected = tc.infer(&lhs, true)?;
        let reduct = tc.whnf_core(&lhs)?;
        if eq(&reduct, &lhs) {
            return fail(format!("internal: the iota rule for {} does not fire", case.ctor));
        }
        let actual = tc.infer(&reduct, true)?;
        if !tc.defeq(&actual, &expected)? {
            return fail(format!("internal: the iota rule for {} is not type preserving", case.ctor));
        }
    }
    Ok(())
}

/// `name : Type` alone in its block, no universe parameters or parameters,
/// with exactly the constructors `ctors` (names and types, in order).
fn is_standard(lparams: &[Name], np: usize, input: &[IndType], name: &str, ctors: &[(&str, Expr)]) -> bool {
    let [t] = input else { return false };
    lparams.is_empty()
        && np == 0
        && t.name == Name::of(name)
        && eq(&t.ty, &sort(level::one()))
        && t.ctors.len() == ctors.len()
        && t.ctors.iter().zip(ctors).all(|((n, ty), (m, uy))| *n == Name::of(m) && eq(ty, uy))
}

//! Nested inductive types (EXPORT.md §9.3, DESIGN.md §10 "Nested
//! inductives"), after Lean 4's published design: the nested occurrences
//! of a block are eliminated into auxiliary types of an ordinary mutual
//! block, that block is admitted by `induct::admit` (positivity, universes,
//! elimination level, recursors, iota self-check), and its constants are
//! translated back. Only the user's types, their constructors and the
//! recursors `T.rec` and `T.rec_1`, `T.rec_2`, ... (`T` the first type of
//! the block) are added.
//!
//! `add_nested`, in order (each failure rejects the block):
//!
//! 1. The names (types, constructors, `T.rec`) are fresh and distinct; the
//!    terms are closed.
//! 2. Every syntactic occurrence of a block type in a constructor type is
//!    applied to the block's levels and parameters (`check_uniform`).
//! 3. The types are types, and the constructor types *as written* are types
//!    with the block's types as axioms (so parameters of a nested
//!    occurrence that disappear from the auxiliary block are still checked,
//!    and the auxiliary names are not in scope).
//! 4. Elimination (`Elim`), a work queue over the constructors (the user's,
//!    then the auxiliary ones as they are added). After a constructor's
//!    parameters, the outermost application `J As is` (top-down, left to
//!    right) with `J` an inductive type of the environment applied to at
//!    least its parameters `As`, some of which mention a type of the block,
//!    is replaced by `aux params is`; `As` must not mention variables other
//!    than the block's parameters. `aux` is found by alpha-equivalence of
//!    `J`, its levels and `As`, or created, with one auxiliary type per type
//!    of `J`'s mutual block (in that block's order): type `Π params,
//!    (type of J')[As]` and constructors `Π params, (type of J'.c)[As]`.
//!    The parameters are peeled off syntactically. At most `MAX_AUX`
//!    auxiliary types.
//! 5. The auxiliary block (the user's types with replaced constructors, then
//!    the auxiliary types) is admitted by `induct::admit`: parameters,
//!    universes, positivity (after whnf, so `List (Neg T)` is caught),
//!    result types, elimination level, recursors, and the iota self-check.
//!    Its constants are then removed.
//! 6. `T.rec_k` (`T` the first type, `k` the position of the auxiliary type)
//!    is fresh and distinct from the block's names.
//! 7. Translation back (`Restore`): `aux As is` ↦ `J Ds[As] is`, `aux.c As
//!    fs` ↦ `J.c Ds[As] fs`, `aux.rec` ↦ `T.rec_k`, in recursor types and
//!    rule right-hand sides; rules of `T.rec_k` are keyed by `J`'s
//!    constructors and its `induct` is `J`; `all` lists the user's types.
//!    Each constructor type as written must be alpha-equal to the
//!    translation of its checked copy.
//! 8. No auxiliary name survives in any added constant.
//! 9. In the final environment: every recursor type is a type; for every
//!    constructor of the auxiliary block, the translated application
//!    `rec params motives minors indices (c params fields)` is well typed,
//!    iota-reduces, and its reduct has the same type; every constructor type
//!    is a type; every `fun params => J Ds` is well typed.
//!
//! Choices where the specification leaves room (all agree with
//! `basalt-replay` on the case files `nested_*.export`):
//!
//! * The user's constructors keep their own parameter binders in the
//!   auxiliary block (DESIGN.md: "every `J Ds is` is replaced"); like any
//!   block, those binders need only be defeq to the type's parameters.
//!   Auxiliary types and constructors take the first type's parameters.
//! * `J`'s parameters are peeled off its type and constructor types
//!   syntactically, without unfolding: a `J` whose type is a definition
//!   (`J : Arr`, `Arr := Type → Type`) cannot be nested in (rejected).
//! * Occurrences are matched by alpha-equivalence, not conversion: `List T`
//!   and `List ((fun X => X) T)` get two auxiliary types.
//! * The search is syntactic: it does not unfold definitions or substitute
//!   `let` values (`let X := T; List X` is not an occurrence); such hidden
//!   occurrences are then rejected by positivity.
//! * More than `MAX_AUX` auxiliary types is `REJECT`, not `RESOURCE`
//!   (DESIGN.md lists it among the accepted-set divergences).
//! * Translation uses the auxiliary application's own parameter arguments.
//! * `FEAT nested-inductive` may be repeated.
//!
//! In this module a term "at depth `d`" lives under the block's `np`
//! parameters and `d - np` further binders; the parameters are the de Bruijn
//! levels `0 .. np`.

use crate::env::{Const, Env, Kind as CK, Rule};
use crate::expr::*;
use crate::induct::{self, IndType};
use crate::level::Level;
use crate::name::{Name, Part};
use crate::tc::{R, TC, fail};
use std::collections::{HashMap, HashSet};

/// At most this many auxiliary types per block (DESIGN.md §10: the
/// elimination terminates, but the count can grow exponentially).
pub const MAX_AUX: usize = 2048;

/// One auxiliary type: a copy of `j` (a type already in the environment)
/// with its parameters instantiated by `ds`.
struct Aux {
    name: Name,
    j: Name,
    /// `j`'s universe arguments (in the block's universe parameters).
    ls: Vec<Level>,
    /// `j`'s parameter arguments, valid at depth `np`.
    ds: Vec<Expr>,
    /// (auxiliary constructor, `j`'s constructor), in order.
    ctors: Vec<(Name, Name)>,
}

/// The nested application `J As is` at `e`, if any: `J` an inductive type
/// of the environment applied to at least its parameters, some of which
/// mention a type of `block`. Returns `J`'s name, levels and parameter count.
fn nested_app(env: &Env, e: &Expr, block: &dyn Fn(&Name) -> bool) -> Option<(Name, Vec<Level>, usize, Vec<Expr>)> {
    if !matches!(e.kind, Kind::App(..)) {
        return None;
    }
    let (h, args) = head_args(e);
    let Kind::Const(jn, ls) = &h.kind else { return None };
    let CK::Induct { nparams, .. } = &env.get(jn)?.kind else { return None };
    if args.len() < *nparams || !args[..*nparams].iter().any(|a| mentions(a, block)) {
        return None;
    }
    Some((jn.clone(), ls.to_vec(), *nparams, args))
}

/// Does any constructor type of `input`, after its `np` parameters, contain
/// a nested occurrence? (Syntactic, as the elimination itself.)
pub fn has_nested_occurrence(env: &Env, np: usize, input: &[IndType]) -> bool {
    let names: HashSet<Name> = input.iter().map(|t| t.name.clone()).collect();
    let block = |n: &Name| names.contains(n);
    fn scan(env: &Env, e: &Expr, block: &dyn Fn(&Name) -> bool) -> bool {
        if nested_app(env, e, block).is_some() {
            return true;
        }
        match &e.kind {
            Kind::App(f, a) => scan(env, f, block) || scan(env, a, block),
            Kind::Lam(d, b) | Kind::Pi(d, b) => scan(env, d, block) || scan(env, b, block),
            Kind::Let(t, v, b) => scan(env, t, block) || scan(env, v, block) || scan(env, b, block),
            Kind::Proj(_, _, x) => scan(env, x, block),
            _ => false,
        }
    }
    input.iter().flat_map(|t| &t.ctors).any(|(_, cty)| match peel(cty, np) {
        Some((_, body)) => scan(env, &body, &block),
        None => false,
    })
}

/// The first `n` binders of `e` if they are (syntactically) Pis, and the rest.
fn peel(e: &Expr, n: usize) -> Option<(Vec<Expr>, Expr)> {
    let mut doms = Vec::new();
    let mut e = e.clone();
    while doms.len() < n {
        let Kind::Pi(d, b) = &e.kind else { return None };
        doms.push(d.clone());
        let b = b.clone();
        e = b;
    }
    Some((doms, e))
}

/// Does `e` have a loose variable with index `< k` (at binder offset `off`)?
fn has_var_below(e: &Expr, k: u32, off: u32) -> bool {
    if e.lbr <= off {
        return false;
    }
    match &e.kind {
        Kind::BVar(i) => *i >= off && *i - off < k,
        Kind::App(f, a) => has_var_below(f, k, off) || has_var_below(a, k, off),
        Kind::Lam(d, b) | Kind::Pi(d, b) => has_var_below(d, k, off) || has_var_below(b, k, off + 1),
        Kind::Let(t, v, b) => has_var_below(t, k, off) || has_var_below(v, k, off) || has_var_below(b, k, off + 1),
        Kind::Proj(_, _, x) => has_var_below(x, k, off),
        _ => false,
    }
}

struct Elim<'a> {
    env: &'a Env,
    np: usize,
    lv: Vec<Level>,
    param_tys: Vec<Expr>,
    /// The types of the auxiliary block: the user's, then the auxiliary ones.
    types: Vec<IndType>,
    /// Names of `types` (nested occurrences are searched for these).
    names: HashSet<Name>,
    /// Names an auxiliary constant must avoid.
    taken: HashSet<Name>,
    aux: Vec<Aux>,
}

impl Elim<'_> {
    fn is_free(&self, n: &Name) -> bool {
        !self.env.contains(n) && !self.taken.contains(n)
    }

    /// A fresh name `_nested.J_k` (with `_` appended until it, its
    /// recursor and its `nctors` constructors are all free).
    fn fresh(&mut self, j: &Name, nctors: usize) -> Name {
        let mut s = format!("{j}_{}", self.aux.len() + 1);
        loop {
            let n = Name::of("_nested").str(&s);
            let derived = (0..nctors).map(|i| n.extend(Part::Num(i as u64))).chain([n.str("rec"), n.clone()]);
            if derived.clone().all(|d| self.is_free(&d)) {
                self.taken.extend(derived);
                return n;
            }
            s.push('_');
        }
    }

    /// Replace every nested occurrence in `e` (at depth `depth`), top-down
    /// and left to right: the outermost occurrence is replaced first, and
    /// what it replaces is not visited.
    fn replace(&mut self, e: &Expr, depth: usize) -> R<Expr> {
        if let Some(r) = self.replace_here(e, depth)? {
            return Ok(r);
        }
        Ok(match &e.kind {
            Kind::App(f, a) => {
                let f = self.replace(f, depth)?;
                app(f, self.replace(a, depth)?)
            }
            Kind::Lam(d, b) => {
                let d = self.replace(d, depth)?;
                lam(d, self.replace(b, depth + 1)?)
            }
            Kind::Pi(d, b) => {
                let d = self.replace(d, depth)?;
                pi(d, self.replace(b, depth + 1)?)
            }
            Kind::Let(t, v, b) => {
                let t = self.replace(t, depth)?;
                let v = self.replace(v, depth)?;
                let_(t, v, self.replace(b, depth + 1)?)
            }
            Kind::Proj(s, i, x) => proj(s.clone(), *i, self.replace(x, depth)?),
            _ => e.clone(),
        })
    }

    /// `J As is` becomes `aux params is` (the indices `is` are kept as
    /// they are, so a block occurrence there fails positivity).
    fn replace_here(&mut self, e: &Expr, depth: usize) -> R<Option<Expr>> {
        let names = &self.names;
        let Some((jn, ls, jnp, args)) = nested_app(self.env, e, &|n| names.contains(n)) else {
            return Ok(None);
        };
        let np = self.np;
        // The parameters may mention the block's parameters only.
        if args[..jnp].iter().any(|a| has_var_below(a, (depth - np) as u32, 0)) {
            return fail(format!(
                "invalid nested occurrence of {jn}: its parameters mention local variables ({})",
                show(e)
            ));
        }
        let ds: Vec<Expr> = args[..jnp].iter().map(|a| remap(a, depth, np, &|l| l)).collect();
        let k = match self.aux.iter().position(|a| {
            a.j == jn && a.ls == ls && a.ds.len() == ds.len() && a.ds.iter().zip(&ds).all(|(x, y)| eq(x, y))
        }) {
            Some(k) => k,
            None => self.add_group(&jn, &ls, jnp, &ds)?,
        };
        let head = apps(cnst(self.aux[k].name.clone(), self.lv.clone()), (0..np).map(|p| var(depth, p)));
        Ok(Some(apps(head, args[jnp..].iter().cloned())))
    }

    /// Add one auxiliary type for every type of `jn`'s block, in that
    /// block's order; return the index of `jn`'s.
    fn add_group(&mut self, jn: &Name, ls: &[Level], jnp: usize, ds: &[Expr]) -> R<usize> {
        let env = self.env;
        let Some(CK::Induct { all, .. }) = env.get(jn).map(|c| &c.kind) else {
            return fail(format!("internal: {jn} is not an inductive type"));
        };
        let mut mine = None;
        for j2 in all {
            let Some(jc) = env.get(j2) else {
                return fail(format!("internal: {j2} is missing"));
            };
            let CK::Induct { nparams, ctors, .. } = &jc.kind else {
                return fail(format!("internal: {j2} is not an inductive type"));
            };
            if *nparams != jnp || jc.lparams.len() != ls.len() {
                return fail(format!("nested occurrence of {jn}: {j2} does not match it"));
            }
            if self.aux.len() >= MAX_AUX {
                return fail(format!("more than {MAX_AUX} auxiliary types for nested occurrences"));
            }
            let inst = |ty: &Expr, what: &Name| -> R<Expr> {
                let ty = inst_params(ty, &jc.lparams, ls);
                let Some((_, body)) = peel(&ty, jnp) else {
                    return fail(format!(
                        "nested occurrence of {jn}: the type of {what} does not start with its parameters"
                    ));
                };
                Ok(pis(self.param_tys.clone(), instantiate(&body, ds)))
            };
            let ty = inst(&jc.ty, j2)?;
            let mut ctor_tys = Vec::new();
            for c in ctors {
                let Some(cc) = env.get(c) else {
                    return fail(format!("internal: {c} is missing"));
                };
                ctor_tys.push((c.clone(), inst(&cc.ty, c)?));
            }
            let name = self.fresh(j2, ctors.len());
            let actors: Vec<(Name, Name)> =
                ctors.iter().enumerate().map(|(i, c)| (name.extend(Part::Num(i as u64)), c.clone())).collect();
            self.types.push(IndType {
                name: name.clone(),
                ty,
                ctors: actors.iter().zip(ctor_tys).map(|((a, _), (_, t))| (a.clone(), t)).collect(),
            });
            self.names.insert(name.clone());
            if j2 == jn {
                mine = Some(self.aux.len());
            }
            self.aux.push(Aux { name, j: j2.clone(), ls: ls.to_vec(), ds: ds.to_vec(), ctors: actors });
        }
        match mine {
            Some(k) => Ok(k),
            None => fail(format!("internal: {jn} is not in its own block")),
        }
    }

    /// Process the work queue: the constructors of every type, the
    /// auxiliary ones included as they are added.
    fn run(&mut self) -> R<()> {
        let np = self.np;
        let mut i = 0;
        while i < self.types.len() {
            for c in 0..self.types[i].ctors.len() {
                let cty = self.types[i].ctors[c].1.clone();
                // Too few parameter binders: left as is, the admission rejects it.
                if let Some((doms, body)) = peel(&cty, np) {
                    let body = self.replace(&body, np)?;
                    self.types[i].ctors[c].1 = pis(doms, body);
                }
            }
            i += 1;
        }
        Ok(())
    }
}

/// The translation back from the auxiliary block (DESIGN.md §10
/// "Translation back"): `aux As is` becomes `J Ds[As] is`, `aux.c As fs`
/// becomes `J.c Ds[As] fs`, `aux.rec` becomes `T.rec_k`.
struct Restore<'a> {
    np: usize,
    lparams: &'a [Name],
    aux: &'a [Aux],
    /// Auxiliary type or constructor: (index in `aux`, `J`'s constant).
    heads: HashMap<Name, (usize, Name)>,
    recs: HashMap<Name, Name>,
}

impl Restore<'_> {
    fn restore(&self, e: &Expr) -> R<Expr> {
        Ok(match &e.kind {
            Kind::App(..) | Kind::Const(..) => {
                let (h, args) = head_args(e);
                let args = args.iter().map(|a| self.restore(a)).collect::<R<Vec<_>>>()?;
                let Kind::Const(n, ls) = &h.kind else {
                    return Ok(apps(self.restore(&h)?, args));
                };
                if let Some((k, target)) = self.heads.get(n) {
                    let a = &self.aux[*k];
                    if args.len() < self.np || ls.len() != self.lparams.len() {
                        return fail(format!("internal: {n} is not applied to the block's parameters"));
                    }
                    let jls: Vec<Level> = a.ls.iter().map(|l| l.instantiate(self.lparams, ls)).collect();
                    let ds = a.ds.iter().map(|d| instantiate(&inst_params(d, self.lparams, ls), &args[..self.np]));
                    return Ok(apps(apps(cnst(target.clone(), jls), ds), args[self.np..].iter().cloned()));
                }
                let h = match self.recs.get(n) {
                    Some(r) => cnst(r.clone(), ls.to_vec()),
                    None => h,
                };
                apps(h, args)
            }
            Kind::Lam(d, b) => lam(self.restore(d)?, self.restore(b)?),
            Kind::Pi(d, b) => pi(self.restore(d)?, self.restore(b)?),
            Kind::Let(t, v, b) => let_(self.restore(t)?, self.restore(v)?, self.restore(b)?),
            Kind::Proj(s, i, x) => proj(s.clone(), *i, self.restore(x)?),
            _ => e.clone(),
        })
    }

    fn is_aux(&self, n: &Name) -> bool {
        self.heads.contains_key(n) || self.recs.contains_key(n)
    }
}

fn rec_name(n: &Name) -> Name {
    n.str("rec")
}

/// Every constructor type of `input` is a well-typed type.
fn check_ctor_types(env: &Env, lparams: &[Name], input: &[IndType]) -> R<()> {
    let mut tc = TC::new(env, lparams.to_vec());
    for t in input {
        for (cn, cty) in &t.ctors {
            tc.truncate_ctx(0);
            if let Err(e) = tc.sort_of(cty, true) {
                return Err(match e {
                    crate::tc::Error::Kernel(m) => crate::tc::Error::Kernel(format!("{cn}: {m}")),
                    e => e,
                });
            }
        }
    }
    Ok(())
}

/// Check a block with nested occurrences and add the user's types, their
/// constructors and all recursors.
pub fn add_nested(env: &mut Env, lparams: &[Name], np: usize, input: &[IndType]) -> R<()> {
    if input.iter().any(|t| t.ty.lbr > 0 || t.ctors.iter().any(|c| c.1.lbr > 0)) {
        return fail("declaration has loose bound variables");
    }
    let mut user_names = HashSet::new();
    for t in input {
        let names = [t.name.clone(), rec_name(&t.name)].into_iter().chain(t.ctors.iter().map(|c| c.0.clone()));
        for n in names {
            if env.contains(&n) || !user_names.insert(n.clone()) {
                return fail(format!("{n} is already declared"));
            }
        }
    }

    // 1. Uniform occurrences, then the types and the constructor types as
    // written are well typed (with the types as axioms). Nothing is assumed
    // of the parameters a nested occurrence passes on: some may disappear
    // from the auxiliary block.
    induct::check_uniform(lparams, np, input)?;
    {
        let mut tc = TC::new(env, lparams.to_vec());
        for t in input {
            tc.sort_of(&t.ty, true)?;
        }
    }
    let param_tys = induct::param_types(env, lparams, np, &input[0].ty)?;
    for t in input {
        env.insert(Const { name: t.name.clone(), lparams: lparams.to_vec(), ty: t.ty.clone(), kind: CK::Axiom });
    }
    let r = check_ctor_types(env, lparams, input);
    for t in input {
        env.remove(&t.name);
    }
    r?;

    // 2. Elimination.
    let lv: Vec<Level> = lparams.iter().map(|p| Level::Param(p.clone())).collect();
    let mut el = Elim {
        env,
        np,
        lv: lv.clone(),
        param_tys: param_tys.clone(),
        types: input
            .iter()
            .map(|t| IndType { name: t.name.clone(), ty: t.ty.clone(), ctors: t.ctors.clone() })
            .collect(),
        names: input.iter().map(|t| t.name.clone()).collect(),
        taken: user_names.clone(),
        aux: Vec::new(),
    };
    el.run()?;
    let Elim { types: block, aux, .. } = el;
    let m = input.len();
    if aux.is_empty() {
        return fail("internal: no nested occurrence found");
    }

    // 3. The auxiliary block is an ordinary mutual block.
    let admitted = induct::admit(env, lparams, np, &block);
    let mut generated: Vec<std::rc::Rc<Const>> = Vec::new();
    for t in &block {
        let names = [t.name.clone()].into_iter().chain(t.ctors.iter().map(|c| c.0.clone())).chain([rec_name(&t.name)]);
        for n in names {
            if let Some(c) = env.get(&n) {
                generated.push(c.clone());
            }
            env.remove(&n);
        }
    }
    let admitted = admitted?;
    let get = |n: &Name| generated.iter().find(|c| c.name == *n).cloned();

    // 4. Names of the result: the user's, and `T.rec_k` for the k-th
    // auxiliary type.
    let first = &input[0].name;
    let aux_rec = |k: usize| first.str(&format!("rec_{}", k + 1));
    for k in 0..aux.len() {
        let n = aux_rec(k);
        if env.contains(&n) || user_names.contains(&n) {
            return fail(format!("{n} is already declared"));
        }
    }
    let mut heads = HashMap::new();
    let mut recs = HashMap::new();
    for (k, a) in aux.iter().enumerate() {
        heads.insert(a.name.clone(), (k, a.j.clone()));
        for (ac, jc) in &a.ctors {
            heads.insert(ac.clone(), (k, jc.clone()));
        }
        recs.insert(rec_name(&a.name), aux_rec(k));
    }
    let rs = Restore { np, lparams, aux: &aux, heads, recs };

    // 5. Translate. The constructors keep the types the user wrote, which
    // must be the translation of the checked ones.
    let all: Vec<Name> = input.iter().map(|t| t.name.clone()).collect();
    let mut out: Vec<Const> = Vec::new();
    let mut ctor_out: Vec<Const> = Vec::new();
    for (j, t) in input.iter().enumerate() {
        let Some(c) = get(&t.name) else { return fail(format!("internal: {} is missing", t.name)) };
        let CK::Induct { nparams, nindices, ctors, is_rec, is_reflexive, is_prop, .. } = &c.kind else {
            return fail("internal: not an inductive type");
        };
        out.push(Const {
            name: t.name.clone(),
            lparams: lparams.to_vec(),
            ty: t.ty.clone(),
            kind: CK::Induct {
                nparams: *nparams,
                nindices: *nindices,
                all: all.clone(),
                ctors: ctors.clone(),
                is_rec: *is_rec,
                is_reflexive: *is_reflexive,
                is_prop: *is_prop,
            },
        });
        for (cn, cty) in &t.ctors {
            let Some(c) = get(cn) else { return fail(format!("internal: {cn} is missing")) };
            if !eq(&rs.restore(&c.ty)?, cty) {
                return fail(format!("{cn}: the constructor type is not the translation of its checked copy"));
            }
            let CK::Ctor { cidx, nparams, nfields, .. } = &c.kind else {
                return fail("internal: not a constructor");
            };
            ctor_out.push(Const {
                name: cn.clone(),
                lparams: lparams.to_vec(),
                ty: cty.clone(),
                kind: CK::Ctor { induct: block[j].name.clone(), cidx: *cidx, nparams: *nparams, nfields: *nfields },
            });
        }
    }
    let mut rec_out: Vec<Const> = Vec::new();
    for (i, t) in block.iter().enumerate() {
        let Some(c) = get(&rec_name(&t.name)) else { return fail(format!("internal: {}.rec is missing", t.name)) };
        let CK::Rec { nparams, nindices, nmotives, nminors, k, rules, .. } = &c.kind else {
            return fail("internal: not a recursor");
        };
        let (name, induct) =
            if i < m { (rec_name(&t.name), t.name.clone()) } else { (aux_rec(i - m), aux[i - m].j.clone()) };
        let mut new_rules = Vec::new();
        for r in rules {
            let ctor = match rs.heads.get(&r.ctor) {
                Some((_, jc)) => jc.clone(),
                None => r.ctor.clone(),
            };
            new_rules.push(Rule { ctor, nfields: r.nfields, rhs: rs.restore(&r.rhs)? });
        }
        rec_out.push(Const {
            name,
            lparams: c.lparams.clone(),
            ty: rs.restore(&c.ty)?,
            kind: CK::Rec {
                all: all.clone(),
                induct,
                nparams: *nparams,
                nindices: *nindices,
                nmotives: *nmotives,
                nminors: *nminors,
                k: *k,
                rules: new_rules,
            },
        });
    }

    // 6. No auxiliary constant survives.
    for c in out.iter().chain(&ctor_out).chain(&rec_out) {
        let terms = std::iter::once(&c.ty).chain(match &c.kind {
            CK::Rec { rules, .. } => rules.iter().map(|r| &r.rhs).collect::<Vec<_>>(),
            _ => vec![],
        });
        let mut leftover = false;
        for t in terms {
            for_each_const(t, &mut |n, _| leftover |= rs.is_aux(n));
        }
        if leftover {
            return fail(format!("internal: an auxiliary constant survives in {}", c.name));
        }
    }

    // 7. Install, then re-check in the final environment: the recursor
    // types, every iota rule (translated), the constructor types and every
    // `fun params => J Ds`.
    let rec_names: Vec<Name> = rec_out.iter().map(|c| c.name.clone()).collect();
    for c in out.into_iter().chain(ctor_out).chain(rec_out) {
        env.insert(c);
    }
    induct::check_iota(env, &admitted.rec_lparams, &rec_names, &admitted.cases, &|e| rs.restore(e))?;
    check_ctor_types(env, lparams, input)?;
    let mut tc = TC::new(env, lparams.to_vec());
    for a in &aux {
        let f = lams(param_tys.clone(), apps(cnst(a.j.clone(), a.ls.clone()), a.ds.iter().cloned()));
        tc.infer(&f, true)?;
    }
    Ok(())
}

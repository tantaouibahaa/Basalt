//! Nested inductive types, following Lean 4's `elim_nested_inductive`.
//!
//! A nested occurrence is an application `J Ds is` of an inductive type `J`
//! that already exists in the environment, where the parameter arguments
//! `Ds` mention a type of the block being declared (e.g. `List Tree` in
//! `Tree.node : List Tree → Tree`).
//!
//! [`eliminate`] rewrites the block into an ordinary mutual block. For each
//! distinct `J Ds` (compared up to alpha-equivalence, with the block's
//! parameters abstracted), and for every type `J'` of `J`'s own mutual block,
//! it adds an auxiliary type `aux` whose type is `Π params, J'-type[Ds]` and
//! whose constructors are `J'`'s constructors with `J'`'s parameters replaced
//! by `Ds`. Every occurrence of `J Ds is` is replaced by `aux params is`. The
//! auxiliary constructor types are processed in turn, so occurrences nested
//! several levels deep (`List (List Tree)`) get their own auxiliary types.
//!
//! The mutual block is then checked by the ordinary code, and [`Restorer`]
//! translates the generated recursors back: `aux params` becomes `J Ds`,
//! `aux.c params` becomes `J.c Ds`, and the auxiliary recursors are renamed
//! `I.rec_1`, `I.rec_2`, ... (in the order the auxiliary types were created).

use crate::env::{ConstantInfo, Constructor, Environment, InductiveDecl, InductiveType};
use crate::error::{KResult, KernelError};
use crate::expr::{BinderInfo, Expr, ExprKind, FVarId};
use crate::level::Level;
use crate::name::{Name, NamePart};
use rustc_hash::{FxHashMap, FxHashSet};

/// Upper bound on the number of auxiliary types of one declaration. The
/// elimination always terminates (every auxiliary type copies an *older*
/// inductive), but the number of copies can grow quickly; this turns a
/// pathological input into an error instead of a long computation. Lean has
/// no such bound.
const MAX_AUX: usize = 2048;

/// One auxiliary type.
pub(super) struct AuxType {
    pub name: Name,
    /// The nested occurrence `J.{ls} Ds` it stands for, with the block's
    /// parameters as loose bound variables (`BVar(np - 1 - i)` is parameter
    /// `i`, so `instantiate_rev(params)` fills them in).
    pub nested: Expr,
    /// `fun params => J.{ls} Ds` (closed): type-checked in the final
    /// environment, since `Ds` need not appear in the auxiliary block.
    pub nested_closed: Expr,
    /// The nested type `J`.
    pub j_name: Name,
    /// `(auxiliary constructor, constructor of J)`.
    pub ctors: Vec<(Name, Name)>,
}

/// Result of the elimination: the auxiliary mutual block (the original
/// types first, in order, with their constructors rewritten, then the
/// auxiliary types) and the auxiliary types.
pub(super) struct Elim {
    pub decl: InductiveDecl,
    pub aux: Vec<AuxType>,
}

fn ill_formed(block: &Name, msg: String) -> KernelError {
    KernelError::InvalidInductive { name: block.clone(), msg: format!("invalid nested inductive: {msg}") }
}

/// `n` with `_k` appended to its last string component (Lean's `append_after`).
fn append_after(n: &Name, k: u64) -> Name {
    match n.last() {
        Some(NamePart::Str(s)) => n.prefix().str(&format!("{s}_{k}")),
        _ => n.str(&format!("_{k}")),
    }
}

/// If `p` is a strict prefix of `n`, the remaining components of `n`.
fn strip_prefix(n: &Name, p: &Name) -> Option<Name> {
    let nc = n.components();
    let pc = p.components();
    if pc.len() >= nc.len() || nc[..pc.len()] != pc[..] {
        return None;
    }
    let mut r = Name::anon();
    for c in &nc[pc.len()..] {
        r = match c {
            NamePart::Str(s) => r.str(s),
            NamePart::Num(k) => r.num(*k),
        };
    }
    Some(r)
}

/// `Π binders, body` (binders outermost first, domains in de Bruijn form).
fn wrap_pis(binders: &[(Name, BinderInfo, Expr)], body: Expr) -> Expr {
    binders.iter().rev().fold(body, |acc, (n, bi, dom)| Expr::pi(n.clone(), *bi, dom.clone(), acc))
}

fn wrap_lams(binders: &[(Name, BinderInfo, Expr)], body: Expr) -> Expr {
    binders.iter().rev().fold(body, |acc, (n, bi, dom)| Expr::lam(n.clone(), *bi, dom.clone(), acc))
}

/// Strip `n` leading Pis of `e` (syntactically) and instantiate them with `ps`.
fn instantiate_pi_params(e: &Expr, n: usize, ps: &[Expr]) -> Option<Expr> {
    let mut t = e;
    for _ in 0..n {
        match t.kind() {
            ExprKind::Pi(_, _, _, body) => t = body,
            _ => return None,
        }
    }
    Some(t.instantiate_rev(ps))
}

struct Eliminator<'a> {
    env: &'a Environment,
    block: Name,
    np: usize,
    levels: Vec<Level>,
    types: Vec<InductiveType>,
    aux: Vec<AuxType>,
    /// Names the auxiliary constants must avoid (besides the environment).
    used: FxHashSet<Name>,
    next_idx: u64,
}

/// Eliminate the nested occurrences of `d`. If there are none, the result
/// has no auxiliary types and `decl` is `d` unchanged.
pub(super) fn eliminate(env: &Environment, d: &InductiveDecl, block: &Name) -> KResult<Elim> {
    let mut used = FxHashSet::default();
    for t in &d.types {
        used.insert(t.name.clone());
        used.insert(super::rec_name(&t.name));
        for c in &t.ctors {
            used.insert(c.name.clone());
        }
    }
    let mut el = Eliminator {
        env,
        block: block.clone(),
        np: d.nparams as usize,
        levels: d.lparams.iter().map(|p| Level::param(p.clone())).collect(),
        types: d.types.clone(),
        aux: Vec::new(),
        used,
        next_idx: 1,
    };
    let mut q = 0;
    while q < el.types.len() {
        let ctors = el.types[q].ctors.clone();
        let mut new_ctors = Vec::with_capacity(ctors.len());
        for c in &ctors {
            let ty = el.replace_ctor(&c.name, &c.ty)?;
            new_ctors.push(Constructor { name: c.name.clone(), ty });
        }
        el.types[q].ctors = new_ctors;
        q += 1;
    }
    Ok(Elim { decl: InductiveDecl { lparams: d.lparams.clone(), nparams: d.nparams, types: el.types }, aux: el.aux })
}

impl Eliminator<'_> {
    /// Rewrite the nested occurrences in a constructor type. The parameter
    /// binders are kept; only the part after them is rewritten (as in Lean).
    fn replace_ctor(&mut self, cname: &Name, ty: &Expr) -> KResult<Expr> {
        let mut binders = Vec::with_capacity(self.np);
        let mut t = ty;
        for _ in 0..self.np {
            match t.kind() {
                ExprKind::Pi(n, bi, dom, body) => {
                    binders.push((n.clone(), *bi, dom.clone()));
                    t = body;
                }
                _ => {
                    return Err(KernelError::BadConstructor {
                        ctor: cname.clone(),
                        msg: format!("expected at least {} parameters", self.np),
                    });
                }
            }
        }
        let ids: Vec<FVarId> = (0..self.np).map(|_| FVarId::fresh()).collect();
        let xs: Vec<Expr> = ids.iter().map(|&i| Expr::fvar(i)).collect();
        let body = t.instantiate_rev(&xs);
        let mut err: Option<KernelError> = None;
        let new_body = body.replace(&mut |e, _| {
            if err.is_some() {
                return Some(e.clone());
            }
            match self.replace_if_nested(cname, &binders, &ids, &xs, e) {
                Ok(r) => r,
                Err(x) => {
                    err = Some(x);
                    Some(e.clone())
                }
            }
        });
        if let Some(e) = err {
            return Err(e);
        }
        Ok(wrap_pis(&binders, new_body.abstract_fvars(&ids)))
    }

    fn is_block_type(&self, n: &Name) -> bool {
        self.types.iter().any(|t| &t.name == n)
    }

    /// If `e` is a nested occurrence `J Ds is`, return `aux params is`
    /// (creating the auxiliary types for `J`'s block if needed).
    fn replace_if_nested(
        &mut self,
        cname: &Name,
        binders: &[(Name, BinderInfo, Expr)],
        ids: &[FVarId],
        xs: &[Expr],
        e: &Expr,
    ) -> KResult<Option<Expr>> {
        if !e.is_app() {
            return Ok(None);
        }
        let (f, args) = e.get_app_fn_args();
        let Some((jn, ls)) = f.as_const() else { return Ok(None) };
        let Some(ConstantInfo::Inductive(iv)) = self.env.get(jn) else { return Ok(None) };
        let jnp = iv.nparams as usize;
        if jnp > args.len() {
            return Ok(None);
        }
        let ds = &args[..jnp];
        if !ds.iter().any(|a| a.find_const(&mut |n| self.is_block_type(n))) {
            return Ok(None);
        }
        if ds.iter().any(Expr::has_loose_bvars) {
            return Err(KernelError::NonPositive {
                ctor: cname.clone(),
                msg: format!(
                    "the parameters of the nested occurrence of `{jn}` in {e} depend on local variables \
                     (nested occurrences may only depend on the block's parameters)"
                ),
            });
        }
        if ls.len() != iv.cval.lparams.len() {
            return Err(KernelError::WrongNumLevels { name: jn.clone(), expected: iv.cval.lparams.len(), got: ls.len() });
        }
        let jn = jn.clone();
        let ls = ls.to_vec();
        let all = iv.all.clone();
        let rest: Vec<Expr> = args[jnp..].to_vec();
        let key = Expr::apps(f.clone(), ds.iter().cloned()).abstract_fvars(ids);
        let aux_app = |name: &Name, levels: &[Level]| {
            Expr::apps(Expr::apps(Expr::cnst(name.clone(), levels.to_vec()), xs.iter().cloned()), rest.iter().cloned())
        };
        if let Some(a) = self.aux.iter().find(|a| a.nested == key) {
            return Ok(Some(aux_app(&a.name, &self.levels)));
        }
        // Copy every type of `J`'s mutual block.
        let mut result = None;
        for jn2 in &all {
            if self.aux.len() >= MAX_AUX {
                return Err(ill_formed(&self.block, format!("more than {MAX_AUX} auxiliary types")));
            }
            let Some(ConstantInfo::Inductive(jv)) = self.env.get(jn2) else {
                return Err(ill_formed(&self.block, format!("`{jn2}` is not an inductive type")));
            };
            if jv.nparams as usize != jnp || jv.cval.lparams.len() != ls.len() {
                return Err(ill_formed(&self.block, format!("`{jn2}` does not match its mutual block")));
            }
            let jv = jv.clone();
            let aux_ty = instantiate_pi_params(&jv.cval.ty.instantiate_lparams(&jv.cval.lparams, &ls), jnp, ds)
                .ok_or_else(|| ill_formed(&self.block, format!("the type of `{jn2}` has fewer than {jnp} binders")))?;
            let aux_ty = wrap_pis(binders, aux_ty.abstract_fvars(ids));
            let mut ctor_tys = Vec::with_capacity(jv.ctors.len());
            for jc in &jv.ctors {
                let Some(ConstantInfo::Constructor(cv)) = self.env.get(jc) else {
                    return Err(ill_formed(&self.block, format!("`{jc}` is not a constructor")));
                };
                if cv.cval.lparams.len() != ls.len() {
                    return Err(ill_formed(&self.block, format!("`{jc}` does not match `{jn2}`")));
                }
                let t = instantiate_pi_params(&cv.cval.ty.instantiate_lparams(&cv.cval.lparams, &ls), jnp, ds)
                    .ok_or_else(|| ill_formed(&self.block, format!("`{jc}` has fewer than {jnp} parameters")))?;
                ctor_tys.push(wrap_pis(binders, t.abstract_fvars(ids)));
            }
            let (aux_name, aux_ctor_names) = self.fresh_aux_names(jn2, &jv.ctors);
            let nested = Expr::apps(Expr::cnst(jn2.clone(), ls.clone()), ds.iter().cloned()).abstract_fvars(ids);
            let nested_closed = wrap_lams(binders, nested.clone());
            if jn2 == &jn {
                result = Some(aux_app(&aux_name, &self.levels));
            }
            self.types.push(InductiveType {
                name: aux_name.clone(),
                ty: aux_ty,
                ctors: aux_ctor_names
                    .iter()
                    .zip(ctor_tys)
                    .map(|(n, ty)| Constructor { name: n.clone(), ty })
                    .collect(),
            });
            self.aux.push(AuxType {
                name: aux_name,
                nested,
                nested_closed,
                j_name: jn2.clone(),
                ctors: aux_ctor_names.into_iter().zip(jv.ctors.iter().cloned()).collect(),
            });
        }
        match result {
            Some(r) => Ok(Some(r)),
            None => Err(ill_formed(&self.block, format!("`{jn}` is not in its own mutual block"))),
        }
    }

    /// Fresh names for an auxiliary copy of `j` (`_nested.J_k`) and of its
    /// constructors (`_nested.J_k.c` for `J.c`). They avoid the environment,
    /// the block's names and earlier auxiliary names.
    fn fresh_aux_names(&mut self, j: &Name, ctors: &[Name]) -> (Name, Vec<Name>) {
        let base = Name::from("_nested").append(j);
        loop {
            let k = self.next_idx;
            self.next_idx += 1;
            let aux = append_after(&base, k);
            let mut cs: Vec<Name> = ctors
                .iter()
                .map(|c| match strip_prefix(c, j) {
                    Some(rel) => aux.append(&rel),
                    None => match c.last() {
                        Some(NamePart::Str(s)) => aux.str(s),
                        _ => aux.str("mk"),
                    },
                })
                .collect();
            let distinct = cs.iter().enumerate().all(|(i, c)| !cs[..i].contains(c));
            if !distinct {
                cs = (0..ctors.len()).map(|i| aux.str(&format!("c{i}"))).collect();
            }
            let mut all = cs.clone();
            all.push(aux.clone());
            all.push(super::rec_name(&aux));
            if all.iter().all(|n| !self.env.contains(n) && !self.used.contains(n)) && !cs.contains(&super::rec_name(&aux))
            {
                for n in all {
                    self.used.insert(n);
                }
                return (aux, cs);
            }
        }
    }
}

/// Translation from the auxiliary block back to nested occurrences.
pub(super) struct Restorer {
    np: usize,
    block: Name,
    /// Auxiliary type -> `J Ds` (parameters as loose bvars).
    types: FxHashMap<Name, Expr>,
    /// Auxiliary constructor -> (constructor of `J`, `J Ds`).
    ctors: FxHashMap<Name, (Name, Expr)>,
    /// Auxiliary recursor -> `I.rec_k`.
    pub recs: FxHashMap<Name, Name>,
}

impl Restorer {
    pub(super) fn new(el: &Elim, main: &Name, block: &Name) -> Restorer {
        let mut types = FxHashMap::default();
        let mut ctors = FxHashMap::default();
        let mut recs = FxHashMap::default();
        for (k, a) in el.aux.iter().enumerate() {
            types.insert(a.name.clone(), a.nested.clone());
            for (ac, jc) in &a.ctors {
                ctors.insert(ac.clone(), (jc.clone(), a.nested.clone()));
            }
            recs.insert(super::rec_name(&a.name), append_after(&super::rec_name(main), k as u64 + 1));
        }
        Restorer { np: el.decl.nparams as usize, block: block.clone(), types, ctors, recs }
    }

    fn err(&self, msg: &str) -> KernelError {
        ill_formed(&self.block, format!("failed to restore nested occurrences: {msg}"))
    }

    /// The constructor of `J` an auxiliary constructor stands for.
    pub(super) fn ctor_name(&self, n: &Name) -> Option<&Name> {
        self.ctors.get(n).map(|(jc, _)| jc)
    }

    /// Replace auxiliary types, constructors and recursors in `e`.
    pub(super) fn restore(&self, e: &Expr) -> KResult<Expr> {
        let mut err: Option<KernelError> = None;
        let r = e.replace(&mut |t, _| {
            if err.is_some() {
                return Some(t.clone());
            }
            match self.restore_node(t) {
                Ok(r) => r,
                Err(x) => {
                    err = Some(x);
                    Some(t.clone())
                }
            }
        });
        match err {
            Some(x) => Err(x),
            None => Ok(r),
        }
    }

    fn restore_node(&self, t: &Expr) -> KResult<Option<Expr>> {
        if let Some((n, ls)) = t.as_const()
            && let Some(new) = self.recs.get(n)
        {
            return Ok(Some(Expr::cnst(new.clone(), ls.to_vec())));
        }
        let Some((n, _)) = t.get_app_fn().as_const() else { return Ok(None) };
        let tpl = self.types.get(n);
        let ctor = self.ctors.get(n);
        if tpl.is_none() && ctor.is_none() {
            return Ok(None);
        }
        let args = t.get_app_args().iter().map(|a| self.restore(a)).collect::<KResult<Vec<Expr>>>()?;
        if args.len() < self.np {
            return Err(self.err(&format!("`{n}` is not applied to all parameters")));
        }
        let (ps, rest) = args.split_at(self.np);
        if let Some(tpl) = tpl {
            return Ok(Some(Expr::apps(tpl.instantiate_rev(ps), rest.iter().cloned())));
        }
        let Some((jc, tpl)) = ctor else { return Ok(None) };
        let (jf, ds) = tpl.get_app_fn_args();
        let Some((_, jls)) = jf.as_const() else { return Err(self.err("nested occurrence is not a constant application")) };
        let head = Expr::cnst(jc.clone(), jls.to_vec());
        let head = Expr::apps(head, ds.iter().map(|d| d.instantiate_rev(ps)));
        Ok(Some(Expr::apps(head, rest.iter().cloned())))
    }

    /// Does `e` still mention an auxiliary constant?
    pub(super) fn mentions_aux(&self, e: &Expr) -> bool {
        let mut found = false;
        e.for_each(&mut |s, _| {
            if found {
                return false;
            }
            match s.kind() {
                ExprKind::Const(n, _) if self.types.contains_key(n) || self.ctors.contains_key(n) || self.recs.contains_key(n) => {
                    found = true;
                }
                ExprKind::Proj(n, _, _) if self.types.contains_key(n) => found = true,
                _ => {}
            }
            !found
        });
        found
    }
}

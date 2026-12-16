//! Structural recursion over a mutual or nested inductive block
//! (`mutual def f : A → … def g : B → … end`, or `Tree`/`List Tree`), as in
//! Lean 4: through the block's `brecOn` (`brecon.rs`).
//!
//! Each function `fⱼ` recurses on one of its arguments `xⱼ`, whose type is
//! the domain of one of the block's motives `kⱼ` (a type of the block, or
//! an auxiliary type of a nested occurrence such as `List Tree`). All
//! functions share a fixed prefix of arguments (passed unchanged in every
//! call; it contains the block's parameters). With `othersⱼ` the remaining
//! arguments, the motives are
//!
//! ```text
//! motive_k := fun is x => Π othersⱼ, Rⱼ        -- the function on motive k
//! motive_k := fun is x => PProd (Π …, R₁) (…)  -- several (`And` for proofs)
//! motive_k := fun is x => PUnit                 -- none
//! ```
//!
//! and, with `F_k := fun is x below => bodyⱼ'` (the body with each case
//! split generalized over `below` and each recursive call `fᵢ … y …`
//! replaced by the component of `below` at `y`, as in `structural.rs`),
//!
//! ```text
//! fⱼ fixed … xⱼ … := (B.brecOn_kⱼ ps motives is xⱼ F_1 … F_n).j othersⱼ
//! ```
//!
//! The result types must live in the same universe (as in Lean). Every
//! definition reduces in the kernel (`rfl`, `decide`), and gets an
//! unfolding equation `fⱼ.eq_def` (used by `rw`/`simp`/`unfold`).

use crate::diag::{EResult, ElabError};
use crate::structural::{BrecCtx, BrecFn};
use crate::term::Elab;
use crate::util::{beta, has_any_fvar, head_beta};
use kernel::env::ConstantInfo;
use kernel::{BinderInfo, Expr, ExprKind, FVarId, Level, Name};
use syntax::Span;

/// A function of the block, opened: its arguments (the fixed prefix shared
/// with the others), result type and body.
pub(crate) struct Opened {
    pub args: Vec<Expr>,
    pub result: Expr,
    pub body: Expr,
}

/// The block a recursion is compiled over.
struct Shape {
    block: Name,
    /// Per motive: its recursor.
    recs: Vec<Name>,
    /// Per motive: its `below` and `brecOn`, if the block has them.
    brec: Option<Vec<(Name, Name)>>,
    /// The recursors eliminate into any `Sort`.
    large: bool,
    ps: Vec<Expr>,
    lvls: Vec<Level>,
    /// The motive types `(is) → (x : D_k ps is) → Sort 0`.
    mtys: Vec<Expr>,
}

/// The motives for a choice of structural arguments.
struct Motives {
    /// Per motive: the functions on it.
    groups: Vec<Vec<usize>>,
    /// Per function: its generalized arguments (indices, then the
    /// structural one) and the others.
    gens: Vec<Vec<Expr>>,
    others: Vec<Vec<Expr>>,
    /// Per function: `fun gen => Π others, R`.
    comps: Vec<Expr>,
    /// Per motive: its functions' results are a tuple of proofs (`And`).
    group_prop: Vec<bool>,
    motives: Vec<Expr>,
    u: Level,
}

/// Replace each recursive call `fⱼ … a …` on an immediate field `a` by the
/// field's induction hypothesis (component `j` of it).
fn direct_calls(e: &Expr, fns: &[BrecFn], fixed: &[Expr], ihs: &[(Expr, usize, Vec<Expr>, Expr)]) -> Result<Expr, String> {
    if !has_any_fvar(e, &fns.iter().map(|f| f.f).collect::<Vec<_>>()) {
        return Ok(e.clone());
    }
    Ok(match e.kind() {
        ExprKind::FVar(_) => return Err("the recursive function is used without arguments".into()),
        ExprKind::App(..) => {
            let (h, args) = e.get_app_fn_args();
            let mut new_args = Vec::new();
            for a in &args {
                new_args.push(direct_calls(a, fns, fixed, ihs)?);
            }
            match h.as_fvar().and_then(|x| fns.iter().position(|f| f.f == x)) {
                Some(j) => {
                    let fun = &fns[j];
                    if new_args.len() < fun.nargs {
                        return Err("partial application of the recursive function".into());
                    }
                    if fixed.iter().zip(&new_args).any(|(a, b)| a != b) {
                        return Err("a fixed argument changes in a recursive call".into());
                    }
                    let target = &new_args[fun.i];
                    let tidx: Vec<Expr> = fun.idx_pos.iter().map(|p| new_args[*p].clone()).collect();
                    let Some((ih, ..)) =
                        ihs.iter().find(|(_, k, js, a)| a == target && *k == fun.motive && *js == tidx)
                    else {
                        return Err("a recursive call is not on an immediate constructor field of the matched argument (course-of-values recursion needs `brecOn`, which a block that eliminates only into `Prop` or is reflexive does not have)".into());
                    };
                    let proj = crate::structural::tuple_proj(ih.clone(), fun.group.0, fun.group.1, fun.prop);
                    let n = fun.nargs;
                    let mut rest: Vec<Expr> = (fixed.len()..n)
                        .filter(|k| *k != fun.i && !fun.idx_pos.contains(k))
                        .map(|k| new_args[k].clone())
                        .collect();
                    rest.extend(new_args[n..].iter().cloned());
                    Expr::apps(proj, rest)
                }
                None => Expr::apps(direct_calls(h, fns, fixed, ihs)?, new_args),
            }
        }
        ExprKind::Lam(n, bi, t, b) => Expr::lam(n.clone(), *bi, direct_calls(t, fns, fixed, ihs)?, direct_calls(b, fns, fixed, ihs)?),
        ExprKind::Pi(n, bi, t, b) => Expr::pi(n.clone(), *bi, direct_calls(t, fns, fixed, ihs)?, direct_calls(b, fns, fixed, ihs)?),
        ExprKind::Let(n, t, v, b) => Expr::let_(
            n.clone(),
            direct_calls(t, fns, fixed, ihs)?,
            direct_calls(v, fns, fixed, ihs)?,
            direct_calls(b, fns, fixed, ihs)?,
        ),
        ExprKind::Proj(s, k, x) => Expr::proj(s.clone(), *k, direct_calls(x, fns, fixed, ihs)?),
        _ => e.clone(),
    })
}

/// A candidate structural argument: position, motive, index positions.
#[derive(Clone)]
struct Cand {
    pos: usize,
    motive: usize,
    idx_pos: Vec<usize>,
}

/// The block of the inductive type `ty` (after whnf) if it is mutual or
/// nested: its first type.
fn block_of(el: &Elab, ty: &Expr) -> Option<Name> {
    let (n, _) = ty.get_app_fn().as_const()?;
    let ConstantInfo::Inductive(iv) = el.env().get(n)? else { return None };
    (iv.all.len() > 1 || iv.nnested > 0).then(|| iv.all[0].clone())
}

/// The smallest number of arguments `f` is applied to in `vals`.
pub(crate) fn call_arity(vals: &[Expr], f: FVarId) -> Option<usize> {
    vals.iter().filter_map(|v| crate::structural::min_call_arity(v, f)).min()
}

/// The strongly connected components of the call graph of the functions
/// `fids` with values `vals`, callees first (in source order otherwise).
pub(crate) fn sccs(vals: &[Expr], fids: &[FVarId]) -> Vec<Vec<usize>> {
    let n = fids.len();
    let mut reach = vec![vec![false; n]; n];
    for (i, v) in vals.iter().enumerate() {
        for (j, f) in fids.iter().enumerate() {
            reach[i][j] = has_any_fvar(v, &[*f]);
        }
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                if reach[i][k] && reach[k][j] {
                    reach[i][j] = true;
                }
            }
        }
    }
    let mut comp: Vec<Option<usize>> = vec![None; n];
    let mut comps: Vec<Vec<usize>> = Vec::new();
    for i in 0..n {
        if comp[i].is_some() {
            continue;
        }
        let c: Vec<usize> = (0..n).filter(|j| *j == i || (reach[i][*j] && reach[*j][i])).collect();
        for j in &c {
            comp[*j] = Some(comps.len());
        }
        comps.push(c);
    }
    // Callees first.
    let mut done = vec![false; comps.len()];
    let mut out = Vec::new();
    while out.len() < comps.len() {
        let Some(c) = (0..comps.len()).find(|c| {
            !done[*c] && comps[*c].iter().all(|i| (0..n).all(|j| !reach[*i][j] || comp[j] == Some(*c) || done[comp[j].expect("comp")]))
        }) else {
            break;
        };
        done[c] = true;
        out.push(comps[c].clone());
    }
    out
}

/// All calls `fⱼ as` in `e` (with `j`), or an error on a bare occurrence.
pub(crate) fn calls(e: &Expr, fids: &[FVarId], out: &mut Vec<(usize, Vec<Expr>)>) {
    if !e.has_fvar() {
        return;
    }
    match e.kind() {
        ExprKind::FVar(x) => {
            if let Some(j) = fids.iter().position(|f| f == x) {
                out.push((j, Vec::new()));
            }
        }
        ExprKind::App(..) => {
            let (h, args) = e.get_app_fn_args();
            match h.as_fvar().and_then(|x| fids.iter().position(|f| *f == x)) {
                Some(j) => out.push((j, args.clone())),
                None => calls(h, fids, out),
            }
            for a in &args {
                calls(a, fids, out);
            }
        }
        ExprKind::Lam(_, _, t, b) | ExprKind::Pi(_, _, t, b) => {
            calls(t, fids, out);
            calls(b, fids, out);
        }
        ExprKind::Let(_, t, v, b) => {
            calls(t, fids, out);
            calls(v, fids, out);
            calls(b, fids, out);
        }
        ExprKind::Proj(_, _, x) => calls(x, fids, out),
        _ => {}
    }
}

impl<'a> Elab<'a> {
    /// Open function `j`'s type `ty` and value `val` (a closed lambda over
    /// the locals of the block's functions): up to `arity` arguments, the
    /// first ones given by `prefix`.
    pub(crate) fn open_fn(&mut self, ty: &Expr, val: &Expr, arity: Option<usize>, prefix: &[Expr]) -> Opened {
        let mut args: Vec<Expr> = Vec::new();
        let mut t = ty.clone();
        loop {
            if arity.is_some_and(|k| args.len() >= k) {
                break;
            }
            let w = self.whnf(&t);
            let ExprKind::Pi(n, bi, d, b) = w.kind() else { break };
            let x = match prefix.get(args.len()) {
                Some(p) => p.clone(),
                None => self.meta.push_local(n.clone(), *bi, d.clone()),
            };
            t = b.instantiate1(&x);
            args.push(x);
        }
        let body = head_beta(&beta(val, &args));
        Opened { args, result: t, body }
    }

    /// Compile the block's functions `fs` (locals; types `tys`, values
    /// `vals` over `fs`) by structural recursion over a mutual or nested
    /// inductive block. `Ok(None)` if no function has an argument of such a
    /// block. On success, the functions' values (closed) and their
    /// opened forms (for the unfolding equations), whose locals stay in
    /// scope until the caller pops them.
    pub(crate) fn block_structural(
        &mut self,
        fs: &[Expr],
        tys: &[Expr],
        vals: &[Expr],
        span: Span,
    ) -> EResult<Option<(Vec<Expr>, Vec<Opened>)>> {
        let fids: Vec<FVarId> = fs.iter().map(|f| f.as_fvar().expect("local")).collect();
        let n = fs.len();
        // The arity of each function's recursion: its smallest call.
        let arity: Vec<Option<usize>> = (0..n).map(|j| call_arity(vals, fids[j])).collect();
        // First pass, with distinct locals: the fixed prefix.
        let len0 = self.meta.num_locals();
        let mut opened = Vec::new();
        for j in 0..n {
            let o = self.open_fn(&tys[j], &vals[j], arity[j], &[]);
            opened.push(o);
        }
        let mut nfixed = opened.iter().map(|o| o.args.len()).min().unwrap_or(0);
        for o in &opened {
            let mut cs = Vec::new();
            calls(&o.body, &fids, &mut cs);
            for (_, args) in cs {
                let k = args.iter().zip(&o.args).take_while(|(a, b)| a == b).count();
                nfixed = nfixed.min(k);
            }
        }
        // Each function's last argument of an inductive type (a candidate
        // structural argument) is not fixed, even without calls fixing it.
        for o in &opened {
            for (p, a) in o.args.iter().enumerate().rev() {
                let t = self.infer(a, span)?;
                let t = self.whnf(&t);
                let np = match t.get_app_fn().as_const().and_then(|(c, _)| self.env().get(c)) {
                    Some(ConstantInfo::Inductive(iv)) => iv.nparams as usize,
                    _ => continue,
                };
                nfixed = nfixed.min(p);
                // Nor are its indices.
                for ix in t.get_app_args().iter().skip(np) {
                    if let Some(q) = o.args.iter().position(|a| a == ix) {
                        nfixed = nfixed.min(q);
                    }
                }
                break;
            }
        }
        // The prefix types must agree.
        'outer: for p in 0..nfixed {
            for j in 1..n {
                let tj = self.infer(&opened[j].args[p], span)?;
                let ids: Vec<FVarId> = opened[j].args[..p].iter().filter_map(|a| a.as_fvar()).collect();
                let tj = tj.abstract_fvars(&ids).instantiate_rev(&opened[0].args[..p]);
                let t0 = self.infer(&opened[0].args[p], span)?;
                if !self.is_def_eq(&t0, &tj, span)? {
                    nfixed = p;
                    break 'outer;
                }
            }
        }
        // Is there a mutual or nested block at all?
        let mut block: Option<Name> = None;
        for o in &opened {
            for a in &o.args[nfixed..] {
                let t = self.infer(a, span)?;
                let t = self.whnf(&t);
                if let Some(b) = block_of(self, &t) {
                    block.get_or_insert(b);
                }
            }
        }
        self.meta.pop_locals_to(len0);
        let Some(block) = block else { return Ok(None) };
        // Second pass: the shared prefix.
        let mut opened: Vec<Opened> = Vec::new();
        for j in 0..n {
            let prefix: Vec<Expr> = match opened.first() {
                Some(o) => o.args[..nfixed].to_vec(),
                None => Vec::new(),
            };
            let o = self.open_fn(&tys[j], &vals[j], arity[j], &prefix);
            opened.push(o);
        }
        match self.block_compile(&block, &fids, &opened, nfixed, span) {
            Ok(vs) => Ok(Some((vs, opened))),
            Err(e) => {
                self.meta.pop_locals_to(len0);
                Err(e)
            }
        }
    }

    fn block_compile(
        &mut self,
        block: &Name,
        fids: &[FVarId],
        opened: &[Opened],
        nfixed: usize,
        span: Span,
    ) -> EResult<Vec<Expr>> {
        let env = self.env();
        let Some(recs) = crate::brecon::block_rec_names(env, block) else {
            return Err(ElabError::new(span, format!("structural recursion over `{block}`: unexpected recursors")));
        };
        // Course-of-values recursion through `brecOn` if the block has it
        // (it eliminates into any `Sort` and is not reflexive); else
        // the recursor directly (calls on immediate fields only).
        let brec: Option<Vec<(Name, Name)>> = crate::brecon::block_names(env, block)
            .filter(|ns| ns.iter().all(|(_, b, r)| env.contains(b) && env.contains(r)))
            .map(|ns| ns.into_iter().map(|(_, b, r)| (b, r)).collect());
        let Some(ConstantInfo::Inductive(iv)) = env.get(block) else { unreachable!("block_of") };
        let np = iv.nparams as usize;
        let nm = recs.len();
        // The block's parameters and levels, from an argument of a type of the block.
        let mut inst: Option<(Vec<Expr>, Vec<Level>)> = None;
        'find: for o in opened {
            for a in &o.args[nfixed..] {
                let t = self.infer(a, span)?;
                let t = self.whnf(&t);
                if block_of(self, &t).as_ref() == Some(block) {
                    let (h, targs) = t.get_app_fn_args();
                    let (_, ls) = h.as_const().expect("inductive");
                    inst = Some((targs[..np].to_vec(), ls.to_vec()));
                    break 'find;
                }
            }
        }
        let Some((ps, lvls)) = inst else { unreachable!("block found") };
        let nonfixed: Vec<FVarId> =
            opened.iter().flat_map(|o| o.args[nfixed..].iter().filter_map(|a| a.as_fvar())).collect();
        if ps.iter().any(|p| has_any_fvar(p, &nonfixed)) {
            return Err(ElabError::new(
                span,
                format!("structural recursion over `{block}`: the parameters of the type must be fixed arguments, passed unchanged in every recursive call"),
            ));
        }
        // The motive types `(is) → (x : D_k ps is) → Sort 0`.
        let Some(ConstantInfo::Recursor(rv)) = env.get(&recs[0]) else { unreachable!("block_rec_names") };
        let large = rv.cval.lparams.len() > iv.cval.lparams.len();
        let mut rl = if large { vec![Level::zero()] } else { Vec::new() };
        rl.extend(lvls.iter().cloned());
        let mut rty = rv.cval.ty.instantiate_lparams(&rv.cval.lparams, &rl);
        for p in &ps {
            let ExprKind::Pi(_, _, _, b) = rty.kind() else { unreachable!("recursor type") };
            rty = b.instantiate1(p);
        }
        let mut mtys = Vec::new();
        for _ in 0..nm {
            let ExprKind::Pi(_, _, d, b) = rty.kind() else { unreachable!("recursor type") };
            mtys.push(d.clone());
            rty = b.instantiate1(&Expr::sort(Level::zero()));
        }
        let shape = Shape { block: block.clone(), recs, brec, large, ps, lvls, mtys };
        // Candidates per function.
        let mut cands: Vec<Vec<Cand>> = Vec::new();
        for o in opened {
            let mut cs = Vec::new();
            for pos in nfixed..o.args.len() {
                let t = self.infer(&o.args[pos], span)?;
                let t = self.whnf(&t);
                for (k, mty) in shape.mtys.iter().enumerate() {
                    if let Some(idx) = self.match_domain(mty, &t, span)? {
                        let mut idx_pos = Vec::new();
                        let ok = idx.iter().all(|ix| match (nfixed..pos).find(|p| o.args[*p] == *ix) {
                            Some(p) if !idx_pos.contains(&p) => {
                                idx_pos.push(p);
                                true
                            }
                            _ => false,
                        });
                        if ok {
                            cs.push(Cand { pos, motive: k, idx_pos });
                        }
                        break;
                    }
                }
            }
            cands.push(cs);
        }
        for (j, cs) in cands.iter().enumerate() {
            if cs.is_empty() {
                let f = self.meta.lctx().get(fids[j]).map(|d| d.name.to_string()).unwrap_or_default();
                return Err(ElabError::new(
                    span,
                    format!("mutual structural recursion over `{block}`: `{f}` has no argument of a type of the block (with distinct variables as indices) to recurse on"),
                ));
            }
        }
        // Try the combinations of candidates, the first ones first.
        let mut choice = vec![0usize; opened.len()];
        let mut first_err: Option<String> = None;
        for _ in 0..64 {
            let pick: Vec<Cand> = choice.iter().zip(&cands).map(|(c, cs)| cs[*c].clone()).collect();
            match self.block_try(&shape, fids, opened, nfixed, &pick, span)? {
                Ok(vs) => return Ok(vs),
                Err(why) => {
                    first_err.get_or_insert(why);
                }
            }
            // Next combination.
            let mut j = 0;
            loop {
                if j == choice.len() {
                    let why = first_err.unwrap_or_default();
                    return Err(ElabError::new(
                        span,
                        format!("fail to show termination: structural recursion over `{block}` cannot be used\n{why}"),
                    ));
                }
                choice[j] += 1;
                if choice[j] < cands[j].len() {
                    break;
                }
                choice[j] = 0;
                j += 1;
            }
        }
        Err(ElabError::new(
            span,
            format!("fail to show termination: structural recursion over `{block}` cannot be used\n{}", first_err.unwrap_or_default()),
        ))
    }

    /// If `t` is (defeq to) the domain of the motive type `mty`, its index
    /// arguments.
    fn match_domain(&mut self, mty: &Expr, t: &Expr, span: Span) -> EResult<Option<Vec<Expr>>> {
        let mut d = mty.clone();
        let mut ni = 0;
        loop {
            let ExprKind::Pi(_, _, dom, b) = d.kind() else { return Ok(None) };
            if !b.is_pi() {
                d = dom.clone();
                break;
            }
            ni += 1;
            d = b.clone();
        }
        // `d` may mention the indices (loose); its head and parameters do not.
        let (dh, dargs) = d.get_app_fn_args();
        let (th, targs) = t.get_app_fn_args();
        let (Some((dn, _)), Some((tn, _))) = (dh.as_const(), th.as_const()) else { return Ok(None) };
        if dn != tn || dargs.len() != targs.len() || targs.len() < ni {
            return Ok(None);
        }
        let jp = targs.len() - ni;
        for (a, b) in dargs[..jp].iter().zip(&targs[..jp]) {
            if a.has_loose_bvars() || !self.is_def_eq(a, b, span)? {
                return Ok(None);
            }
        }
        if !self.is_def_eq(dh, th, span)? {
            return Ok(None);
        }
        Ok(Some(targs[jp..].to_vec()))
    }

    /// One combination of structural arguments: `Ok(Err(reason))` if it
    /// does not work.
    fn block_try(
        &mut self,
        sh: &Shape,
        fids: &[FVarId],
        opened: &[Opened],
        nfixed: usize,
        pick: &[Cand],
        span: Span,
    ) -> EResult<Result<Vec<Expr>, String>> {
        let len = self.meta.num_locals();
        let r = match self.block_motives(sh, opened, nfixed, pick, span) {
            Ok(Ok(m)) => match &sh.brec {
                Some(names) => self.block_brecon(sh, names, fids, opened, nfixed, pick, &m, span),
                None => self.block_direct(sh, fids, opened, nfixed, pick, &m, span),
            },
            r => r.map(|r| r.map(|_| Vec::new())),
        };
        self.meta.pop_locals_to(len);
        r
    }

    /// The motives for a combination of structural arguments.
    fn block_motives(
        &mut self,
        sh: &Shape,
        opened: &[Opened],
        nfixed: usize,
        pick: &[Cand],
        span: Span,
    ) -> EResult<Result<Motives, String>> {
        let nm = sh.mtys.len();
        let mut groups: Vec<Vec<usize>> = vec![Vec::new(); nm];
        for (j, c) in pick.iter().enumerate() {
            groups[c.motive].push(j);
        }
        // Per function: its generalized arguments (indices, x), the others,
        // and `fun gen => Π others, R`.
        let mut gens = Vec::new();
        let mut others = Vec::new();
        let mut comps = Vec::new();
        let mut props = Vec::new();
        for (o, c) in opened.iter().zip(pick) {
            let mut g: Vec<Expr> = c.idx_pos.iter().map(|p| o.args[*p].clone()).collect();
            g.push(o.args[c.pos].clone());
            let oth: Vec<Expr> = (nfixed..o.args.len())
                .filter(|k| *k != c.pos && !c.idx_pos.contains(k))
                .map(|k| o.args[k].clone())
                .collect();
            let result = self.instantiate(&o.result);
            let cty = self.meta.mk_pi_fvars(&oth, &result).map_err(|e| self.merr(span, e))?;
            props.push(self.meta.is_prop(&cty).unwrap_or(false));
            comps.push(self.meta.mk_lambda_fvars(&g, &cty).map_err(|e| self.merr(span, e))?);
            gens.push(g);
            others.push(oth);
        }
        let mut motives: Vec<Option<Expr>> = vec![None; nm];
        let mut u: Option<Level> = None;
        let mut group_prop = vec![false; nm];
        for k in 0..nm {
            if groups[k].is_empty() {
                continue;
            }
            let len = self.meta.num_locals();
            let (is, t) = open_domain(self, &sh.mtys[k]);
            let mut gen_ = is.clone();
            gen_.push(t);
            let members: Vec<Expr> = groups[k].iter().map(|j| head_beta(&beta(&comps[*j], &gen_))).collect();
            let all_prop = groups[k].iter().all(|j| props[*j]);
            group_prop[k] = all_prop && groups[k].len() > 1;
            let body = self.tuple_ty(&members, all_prop, span)?;
            let lvl = self.get_level(&body, span)?;
            let lvl = self.meta.instantiate_level_mvars(&lvl);
            match &u {
                None => u = Some(lvl),
                Some(u0) => {
                    if !self.meta.is_level_def_eq(u0, &lvl).map_err(|e| self.merr(span, e))? {
                        self.meta.pop_locals_to(len);
                        return Ok(Err("invalid mutual definition: the result types must be in the same universe level".into()));
                    }
                }
            }
            motives[k] = Some(self.meta.mk_lambda_fvars(&gen_, &body).map_err(|e| self.merr(span, e))?);
            self.meta.pop_locals_to(len);
        }
        let u = u.expect("some function");
        if !sh.large && !self.meta.is_level_def_eq(&u, &Level::zero()).map_err(|e| self.merr(span, e))? {
            return Ok(Err(format!("`{}` only eliminates into Prop", sh.block)));
        }
        for k in 0..nm {
            if motives[k].is_none() {
                let len = self.meta.num_locals();
                let (is, t) = open_domain(self, &sh.mtys[k]);
                let mut gen_ = is;
                gen_.push(t);
                let body = Expr::cnst(Name::from("PUnit"), vec![u.clone()]);
                motives[k] = Some(self.meta.mk_lambda_fvars(&gen_, &body).map_err(|e| self.merr(span, e))?);
                self.meta.pop_locals_to(len);
            }
        }
        let motives: Vec<Expr> = motives.into_iter().map(|m| m.expect("motive")).collect();
        Ok(Ok(Motives { groups, gens, others, comps, group_prop, motives, u }))
    }

    fn brec_fns(&self, fids: &[FVarId], opened: &[Opened], pick: &[Cand], m: &Motives) -> Vec<BrecFn> {
        (0..opened.len())
            .map(|j| {
                let k = pick[j].motive;
                BrecFn {
                    f: fids[j],
                    nargs: opened[j].args.len(),
                    i: pick[j].pos,
                    idx_pos: pick[j].idx_pos.clone(),
                    motive: k,
                    group: (m.groups[k].iter().position(|x| *x == j).expect("member"), m.groups[k].len()),
                    prop: m.group_prop[k],
                }
            })
            .collect()
    }

    /// Compilation through the block's `brecOn`.
    #[allow(clippy::too_many_arguments)]
    fn block_brecon(
        &mut self,
        sh: &Shape,
        names: &[(Name, Name)],
        fids: &[FVarId],
        opened: &[Opened],
        nfixed: usize,
        pick: &[Cand],
        m: &Motives,
        span: Span,
    ) -> EResult<Result<Vec<Expr>, String>> {
        let n = opened.len();
        let nm = sh.mtys.len();
        let u = m.u.clone();
        let mut blv = vec![u.clone()];
        blv.extend(sh.lvls.iter().cloned());
        let cx = BrecCtx {
            fns: self.brec_fns(fids, opened, pick, m),
            fixed_args: opened[0].args[..nfixed].to_vec(),
            motives: m.motives.clone(),
            span,
        };
        let below_app = |k: usize, gen_: &[Expr]| {
            let mut a = sh.ps.to_vec();
            a.extend(m.motives.iter().cloned());
            a.extend(gen_.iter().cloned());
            Expr::apps(Expr::cnst(names[k].0.clone(), blv.clone()), a)
        };
        // Each function's part of its `F`: `fun gen below others => body'`.
        let mut parts = Vec::new();
        for j in 0..n {
            let k = pick[j].motive;
            let len = self.meta.num_locals();
            let b = self.meta.push_local(Name::from("below✝"), BinderInfo::Default, below_app(k, &m.gens[j]));
            let walked = self.brec_walk(&cx, &opened[j].body, &b);
            let r = match walked {
                Ok(w) => {
                    if has_any_fvar(&w, fids) {
                        Err("unsupported occurrence of a function of the block".to_string())
                    } else {
                        let mut xs = m.gens[j].clone();
                        xs.push(b);
                        xs.extend(m.others[j].iter().cloned());
                        Ok(self.meta.mk_lambda_fvars(&xs, &w).map_err(|e| self.merr(span, e))?)
                    }
                }
                Err(why) => Err(self.fn_reason(fids[j], pick[j].pos, &why)),
            };
            self.meta.pop_locals_to(len);
            match r {
                Ok(p) => parts.push(p),
                Err(why) => return Ok(Err(why)),
            }
        }
        // F_k := fun is x below => ⟨part₁ is x below, …⟩.
        let mut ffs = Vec::new();
        for k in 0..nm {
            let len = self.meta.num_locals();
            let (is, t) = open_domain(self, &sh.mtys[k]);
            let mut gen_ = is;
            gen_.push(t);
            let b = self.meta.push_local(Name::from("below"), BinderInfo::Default, below_app(k, &gen_));
            let mut xs = gen_.clone();
            xs.push(b.clone());
            let body = if m.groups[k].is_empty() {
                Expr::cnst(Name::from_dotted("PUnit.unit"), vec![u.clone()])
            } else {
                let vals: Vec<Expr> = m.groups[k].iter().map(|j| head_beta(&beta(&parts[*j], &xs))).collect();
                let tys: Vec<Expr> = m.groups[k].iter().map(|j| head_beta(&beta(&m.comps[*j], &gen_))).collect();
                self.tuple_val(&vals, &tys, m.group_prop[k], span)?
            };
            ffs.push(self.meta.mk_lambda_fvars(&xs, &body).map_err(|e| self.merr(span, e))?);
            self.meta.pop_locals_to(len);
        }
        // fⱼ := fun args => (brecOn_k ps motives gen F…).j others.
        let mut out = Vec::new();
        for j in 0..n {
            let k = pick[j].motive;
            let mut a = sh.ps.to_vec();
            a.extend(m.motives.iter().cloned());
            a.extend(m.gens[j].iter().cloned());
            a.extend(ffs.iter().cloned());
            let app = Expr::apps(Expr::cnst(names[k].1.clone(), blv.clone()), a);
            let (pos, size) = cx.fns[j].group;
            let app = crate::structural::tuple_proj(app, pos, size, m.group_prop[k]);
            let body = Expr::apps(app, m.others[j].iter().cloned());
            out.push(self.meta.mk_lambda_fvars(&opened[j].args, &body).map_err(|e| self.merr(span, e))?);
        }
        Ok(Ok(out))
    }

    fn fn_reason(&self, f: FVarId, pos: usize, why: &str) -> String {
        let f = self.meta.lctx().get(f).map(|d| d.name.to_string()).unwrap_or_default();
        format!("`{f}`, on argument #{}: {why}", pos + 1)
    }

    /// Compilation through the block's recursors directly (a block that
    /// eliminates only into `Prop`, or is reflexive): every recursive call
    /// must be on an immediate field of the matched argument, and becomes
    /// that field's induction hypothesis.
    #[allow(clippy::too_many_arguments)]
    fn block_direct(
        &mut self,
        sh: &Shape,
        fids: &[FVarId],
        opened: &[Opened],
        nfixed: usize,
        pick: &[Cand],
        m: &Motives,
        span: Span,
    ) -> EResult<Result<Vec<Expr>, String>> {
        let env = self.env();
        let n = opened.len();
        let fns = self.brec_fns(fids, opened, pick, m);
        let fixed_args = opened[0].args[..nfixed].to_vec();
        let mut rl = if sh.large { vec![m.u.clone()] } else { Vec::new() };
        rl.extend(sh.lvls.iter().cloned());
        let Some(ConstantInfo::Recursor(rv)) = env.get(&sh.recs[0]) else { unreachable!("recursor") };
        // The recursor's minor premises over motive locals, and instantiated.
        let mut rty = rv.cval.ty.instantiate_lparams(&rv.cval.lparams, &rl);
        for p in &sh.ps {
            let ExprKind::Pi(_, _, _, b) = rty.kind() else { unreachable!("recursor type") };
            rty = b.instantiate1(p);
        }
        let mut mlocals = Vec::new();
        for _ in 0..sh.mtys.len() {
            let ExprKind::Pi(nm, bi, d, b) = rty.kind() else { unreachable!("recursor type") };
            let x = self.meta.push_local(nm.clone(), *bi, d.clone());
            rty = b.instantiate1(&x);
            mlocals.push(x);
        }
        let mut orig_minors = Vec::new();
        for _ in 0..rv.nminors {
            let ExprKind::Pi(_, _, d, b) = rty.kind() else { unreachable!("recursor type") };
            orig_minors.push(d.clone());
            rty = b.instantiate1(&Expr::sort(Level::zero()));
        }
        // fun gen others => body, per function.
        let mut fulls = Vec::new();
        for j in 0..n {
            let mut xs = m.gens[j].clone();
            xs.extend(m.others[j].iter().cloned());
            fulls.push(self.meta.mk_lambda_fvars(&xs, &opened[j].body).map_err(|e| self.merr(span, e))?);
        }
        let mut minors = Vec::new();
        for orig in &orig_minors {
            let len = self.meta.num_locals();
            let inst = crate::brecon::instantiate_minor(orig, &mlocals, &m.motives);
            let Some((zs, kinds, (k, js, capp))) = crate::brecon::open_minor_pair(&mut self.meta, &mlocals, orig, &inst)
            else {
                self.meta.pop_locals_to(len);
                return Ok(Err(format!("`{}` is reflexive", sh.block)));
            };
            let ihs: Vec<(Expr, usize, Vec<Expr>, Expr)> = zs
                .iter()
                .zip(&kinds)
                .filter_map(|(z, kd)| match kd {
                    crate::brecon::MinorBinder::Ih(k, js, a) => Some((z.clone(), *k, js.clone(), a.clone())),
                    crate::brecon::MinorBinder::Field => None,
                })
                .collect();
            let mut gen_ = js.clone();
            gen_.push(capp.clone());
            let body = if m.groups[k].is_empty() {
                Expr::cnst(Name::from_dotted("PUnit.unit"), vec![m.u.clone()])
            } else {
                let mut vals = Vec::new();
                let mut tys = Vec::new();
                for &j in &m.groups[k] {
                    let part = head_beta(&beta(&fulls[j], &gen_));
                    // Open `others`, eliminate the case split on `capp` and
                    // the recursive calls.
                    let len2 = self.meta.num_locals();
                    let mut ov = Vec::new();
                    let mut cur = part;
                    for _ in 0..m.others[j].len() {
                        let ExprKind::Lam(nm, bi, d, b) = cur.kind() else { break };
                        let x = self.meta.push_local(nm.clone(), *bi, d.clone());
                        cur = b.instantiate1(&x);
                        ov.push(x);
                    }
                    let cur = self.iota_on(&cur, &capp);
                    let r = direct_calls(&cur, &fns, &fixed_args, &ihs);
                    let r = match r {
                        Ok(b) if !has_any_fvar(&b, fids) => self.meta.mk_lambda_fvars(&ov, &b).map_err(|e| self.merr(span, e)),
                        Ok(_) => {
                            self.meta.pop_locals_to(len);
                            return Ok(Err(self.fn_reason(fids[j], pick[j].pos, "unsupported occurrence of a function of the block")));
                        }
                        Err(why) => {
                            let why = self.fn_reason(fids[j], pick[j].pos, &why);
                            self.meta.pop_locals_to(len);
                            return Ok(Err(why));
                        }
                    };
                    self.meta.pop_locals_to(len2);
                    vals.push(r?);
                    tys.push(head_beta(&beta(&m.comps[j], &gen_)));
                }
                self.tuple_val(&vals, &tys, m.group_prop[k], span)?
            };
            let minor = self.meta.mk_lambda_fvars(&zs, &body).map_err(|e| self.merr(span, e))?;
            self.meta.pop_locals_to(len);
            minors.push(minor);
        }
        let mut out = Vec::new();
        for j in 0..n {
            let k = pick[j].motive;
            let mut a = sh.ps.to_vec();
            a.extend(m.motives.iter().cloned());
            a.extend(minors.iter().cloned());
            a.extend(m.gens[j].iter().cloned());
            let app = Expr::apps(Expr::cnst(sh.recs[k].clone(), rl.clone()), a);
            let (pos, size) = fns[j].group;
            let app = crate::structural::tuple_proj(app, pos, size, m.group_prop[k]);
            let body = Expr::apps(app, m.others[j].iter().cloned());
            out.push(self.meta.mk_lambda_fvars(&opened[j].args, &body).map_err(|e| self.merr(span, e))?);
        }
        Ok(Ok(out))
    }

    /// `PProd a (PProd b …)` (`And` for propositions), or `a` alone.
    fn tuple_ty(&mut self, xs: &[Expr], prop: bool, span: Span) -> EResult<Expr> {
        let mut t = xs.last().expect("nonempty").clone();
        for x in xs[..xs.len() - 1].iter().rev() {
            t = if prop {
                Expr::apps(Expr::cnst(Name::from("And"), vec![]), [x.clone(), t])
            } else {
                let l1 = self.get_level(x, span)?;
                let l2 = self.get_level(&t, span)?;
                Expr::apps(Expr::cnst(Name::from("PProd"), vec![l1, l2]), [x.clone(), t])
            };
        }
        Ok(t)
    }

    /// The tuple of `vals` (of types `tys`), as [`Self::tuple_ty`].
    fn tuple_val(&mut self, vals: &[Expr], tys: &[Expr], prop: bool, span: Span) -> EResult<Expr> {
        let k = vals.len();
        let mut v = vals[k - 1].clone();
        for i in (0..k - 1).rev() {
            let rest_ty = self.tuple_ty(&tys[i + 1..], prop, span)?;
            v = if prop {
                Expr::apps(Expr::cnst(Name::from_dotted("And.intro"), vec![]), [tys[i].clone(), rest_ty, vals[i].clone(), v])
            } else {
                let l1 = self.get_level(&tys[i], span)?;
                let l2 = self.get_level(&rest_ty, span)?;
                Expr::apps(
                    Expr::cnst(Name::from_dotted("PProd.mk"), vec![l1, l2]),
                    [tys[i].clone(), rest_ty, vals[i].clone(), v],
                )
            };
        }
        Ok(v)
    }
}

/// Open a motive type `(is) → (x : D) → Sort u` with locals.
fn open_domain(el: &mut Elab, mty: &Expr) -> (Vec<Expr>, Expr) {
    let mut is = Vec::new();
    let mut t = mty.clone();
    loop {
        let ExprKind::Pi(nm, bi, d, b) = t.kind() else { unreachable!("motive type") };
        if !b.is_pi() {
            let x = el.meta.push_local(Name::from("x"), BinderInfo::Default, d.clone());
            return (is, x);
        }
        let x = el.meta.push_local(nm.clone(), *bi, d.clone());
        t = b.instantiate1(&x);
        is.push(x);
    }
}

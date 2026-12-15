//! Canonical forms of `Nat` arithmetic for the decision procedures.
//!
//! Surface syntax elaborates `a + b` at `Nat` to
//! `@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a b`, `a ≤ b` to
//! `@LE.le Nat instLENat a b`, and so on (Lean's classes). `omega`, the
//! linear normalizer and `simp`'s literal evaluation work on the primitive
//! operations (`Nat.add a b`, `Nat.le a b`, literals). [`canon`] rewrites the
//! standard instance forms into them; the two are definitionally equal
//! (by unfolding the instances), so proofs about the canonical form are
//! accepted for the original statement. Only the standard instances are
//! recognized (syntactically), so a user instance with another meaning is
//! never confused with the primitive.

use kernel::{Expr, ExprKind, Name};

fn is_const(e: &Expr, n: &str) -> bool {
    matches!(e.kind(), ExprKind::Const(c, _) if c.to_string() == n)
}

fn is_nat(e: &Expr) -> bool {
    is_const(e, "Nat")
}

/// `@instHX Nat inst` with `inst` the constant `base`.
fn is_hinst(e: &Expr, hinst: &str, base: &str) -> bool {
    let (f, args) = e.get_app_fn_args();
    if !is_const(f, hinst) {
        return false;
    }
    match args.len() {
        // `instHAdd Nat instAddNat`
        2 => is_nat(&args[0]) && is_const(&args[1], base),
        // `instHPow Nat Nat instPowNat`
        3 => is_nat(&args[0]) && is_nat(&args[1]) && is_const(&args[2], base),
        _ => false,
    }
}

/// The heterogeneous operators: (projection, default instance, `Nat`
/// instance, primitive).
const HOPS: &[(&str, &str, &str, &str)] = &[
    ("HAdd.hAdd", "instHAdd", "instAddNat", "Nat.add"),
    ("HSub.hSub", "instHSub", "instSubNat", "Nat.sub"),
    ("HMul.hMul", "instHMul", "instMulNat", "Nat.mul"),
    ("HDiv.hDiv", "instHDiv", "instDivNat", "Nat.div"),
    ("HMod.hMod", "instHMod", "instModNat", "Nat.mod"),
    ("HPow.hPow", "instHPow", "instPowNat", "Nat.pow"),
    ("HAnd.hAnd", "instHAnd", "instAndOpNat", "Nat.land"),
    ("HOr.hOr", "instHOr", "instOrOpNat", "Nat.lor"),
    ("HXor.hXor", "instHXor", "instXorNat", "Nat.xor"),
    ("HShiftLeft.hShiftLeft", "instHShiftLeft", "instShiftLeftNat", "Nat.shiftLeft"),
    ("HShiftRight.hShiftRight", "instHShiftRight", "instShiftRightNat", "Nat.shiftRight"),
];

/// The homogeneous operators and relations: (projection, `Nat` instance,
/// primitive).
const OPS: &[(&str, &str, &str)] = &[
    ("Add.add", "instAddNat", "Nat.add"),
    ("Sub.sub", "instSubNat", "Nat.sub"),
    ("Mul.mul", "instMulNat", "Nat.mul"),
    ("Div.div", "instDivNat", "Nat.div"),
    ("Mod.mod", "instModNat", "Nat.mod"),
    ("LE.le", "instLENat", "Nat.le"),
    ("LT.lt", "instLTNat", "Nat.lt"),
    ("BEq.beq", "instBEqNat", "Nat.beq"),
];

fn prim(n: &str) -> Expr {
    Expr::cnst(Name::from_dotted(n), Vec::new())
}

/// The primitive form of `e` at its head, if `e` is a standard `Nat`
/// instance application (arguments are left as they are).
pub fn nat_prim(e: &Expr) -> Option<Expr> {
    let (f, args) = e.get_app_fn_args();
    let ExprKind::Const(c, _) = f.kind() else { return None };
    let c = c.to_string();
    if c == "OfNat.ofNat" && args.len() == 3 && is_nat(&args[0]) {
        if let ExprKind::Lit(_) = args[1].kind() {
            let (g, gargs) = args[2].get_app_fn_args();
            if is_const(g, "instOfNatNat") && gargs.len() == 1 && gargs[0] == args[1] {
                return Some(args[1].clone());
            }
        }
        return None;
    }
    for (proj, hinst, base, p) in HOPS {
        if c == *proj
            && args.len() == 6
            && is_nat(&args[0])
            && is_nat(&args[1])
            && is_nat(&args[2])
            && is_hinst(&args[3], hinst, base)
        {
            return Some(Expr::apps(prim(p), [args[4].clone(), args[5].clone()]));
        }
    }
    for (proj, inst, p) in OPS {
        if c == *proj && args.len() == 4 && is_nat(&args[0]) && is_const(&args[1], inst) {
            return Some(Expr::apps(prim(p), [args[2].clone(), args[3].clone()]));
        }
    }
    None
}

/// `e` with every standard `Nat` instance application replaced by its
/// primitive form.
pub fn canon(e: &Expr) -> Expr {
    e.replace(&mut |s, _| {
        let p = nat_prim(s)?;
        Some(canon_args(&p))
    })
}

fn canon_args(e: &Expr) -> Expr {
    let (f, args) = e.get_app_fn_args();
    if args.is_empty() {
        return e.clone();
    }
    Expr::apps(f.clone(), args.iter().map(canon))
}

/// The inverse of [`canon`] on the arithmetic of the decision procedures:
/// `Nat.add a b` becomes `@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
/// a b`, `Nat.le a b` becomes `@LE.le Nat instLENat a b`, and so on (partial
/// applications are eta-expanded). Certificates built over the primitive
/// forms apply lemmas stated with the classes; writing them back in the
/// class forms makes those applications match syntactically, so a checker
/// never has to relate `a + 0` to `Nat.add a 0` by unfolding (where its
/// lazy delta may unfold `Nat.add` on a literal first and explore a
/// failing path exponential in the literal). `level_count` gives the number
/// of universe parameters of a constant, `None` if it is not declared (the
/// primitive is then kept).
pub fn uncanon(e: &Expr, level_count: &dyn Fn(&Name) -> Option<usize>) -> Expr {
    let z = kernel::Level::zero;
    let cnst = |n: &str| -> Option<Expr> {
        let n = Name::from_dotted(n);
        let k = level_count(&n)?;
        Some(Expr::cnst(n, vec![z(); k]))
    };
    let nat = prim("Nat");
    // The class form of each primitive: a function of its two arguments.
    let class_form = |p: &str| -> Option<Box<dyn Fn(Expr, Expr) -> Expr>> {
        if let Some((proj, hinst, base, _)) = HOPS.iter().find(|(.., q)| *q == p) {
            let (proj, hinst, base) = (cnst(proj)?, cnst(hinst)?, cnst(base)?);
            let inst = if p == "Nat.pow" {
                Expr::apps(hinst, [nat.clone(), nat.clone(), base])
            } else {
                Expr::apps(hinst, [nat.clone(), base])
            };
            let head = Expr::apps(proj, [nat.clone(), nat.clone(), nat.clone(), inst]);
            return Some(Box::new(move |a, b| Expr::apps(head.clone(), [a, b])));
        }
        let (proj, inst, _) = OPS.iter().find(|(proj, _, q)| *q == p && (proj.starts_with("LE.") || proj.starts_with("LT.")))?;
        let head = Expr::apps(cnst(proj)?, [nat.clone(), cnst(inst)?]);
        Some(Box::new(move |a, b| Expr::apps(head.clone(), [a, b])))
    };
    const PRIMS: [&str; 8] = ["Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.pow", "Nat.le", "Nat.lt"];
    type Form = Box<dyn Fn(Expr, Expr) -> Expr>;
    let forms: Vec<(&str, Form)> = PRIMS.iter().filter_map(|p| Some((*p, class_form(p)?))).collect();
    // Certificates share subterms heavily: one memo (by node) for the
    // whole traversal. The result of a node does not depend on the binders
    // above it.
    struct Un<'a> {
        forms: &'a [(&'a str, Form)],
        memo: std::collections::HashMap<usize, Expr>,
    }
    impl Un<'_> {
        fn go(&mut self, e: &Expr) -> Expr {
            let shared = e.is_shared();
            if shared && let Some(r) = self.memo.get(&e.ptr_id()) {
                return r.clone();
            }
            let r = self.node(e);
            if shared {
                self.memo.insert(e.ptr_id(), r.clone());
            }
            r
        }
        fn node(&mut self, e: &Expr) -> Expr {
            match e.kind() {
                ExprKind::App(..) | ExprKind::Const(..) => {
                    let (f, args) = e.get_app_fn_args();
                    let form = match f.kind() {
                        ExprKind::Const(c, ls) if ls.is_empty() && args.len() <= 2 => {
                            let c = c.to_string();
                            self.forms.iter().position(|(p, _)| *p == c)
                        }
                        _ => None,
                    };
                    let Some(k) = form else {
                        let ExprKind::App(a, b) = e.kind() else { return e.clone() };
                        let (a2, b2) = (self.go(a), self.go(b));
                        return if a2.ptr_eq(a) && b2.ptr_eq(b) { e.clone() } else { Expr::app(a2, b2) };
                    };
                    let args: Vec<Expr> = args.iter().map(|a| self.go(a)).collect();
                    let form = &self.forms[k].1;
                    let lam = |n: &str, body: Expr| Expr::lam(Name::from(n), kernel::BinderInfo::Default, prim("Nat"), body);
                    match args.len() {
                        2 => form(args[0].clone(), args[1].clone()),
                        1 => lam("b", form(args[0].lift_loose_bvars(0, 1), Expr::bvar(0))),
                        _ => lam("a", lam("b", form(Expr::bvar(1), Expr::bvar(0)))),
                    }
                }
                ExprKind::Lam(n, bi, t, b) | ExprKind::Pi(n, bi, t, b) => {
                    let (t2, b2) = (self.go(t), self.go(b));
                    if t2.ptr_eq(t) && b2.ptr_eq(b) {
                        e.clone()
                    } else if e.is_lambda() {
                        Expr::lam(n.clone(), *bi, t2, b2)
                    } else {
                        Expr::pi(n.clone(), *bi, t2, b2)
                    }
                }
                ExprKind::Let(n, t, v, b) => Expr::let_(n.clone(), self.go(t), self.go(v), self.go(b)),
                ExprKind::Proj(s, i, x) => Expr::proj(s.clone(), *i, self.go(x)),
                _ => e.clone(),
            }
        }
    }
    Un { forms: &forms, memo: Default::default() }.go(e)
}

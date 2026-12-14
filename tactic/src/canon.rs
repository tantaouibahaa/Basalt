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

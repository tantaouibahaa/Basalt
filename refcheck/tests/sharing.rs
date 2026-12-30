//! The extracted checker walks a shared subterm once. `extract::MEMO` lists
//! the functions this rests on.

use kernel::{BinderInfo, Constructor, Declaration, Expr, InductiveDecl, InductiveType, Level, Name};

fn c(s: &str) -> Expr {
    Expr::cnst(Name::from(s), Vec::<Level>::new())
}

/// `fun x => tₙ` with `t₀ = x` and `tₖ₊₁ = add tₖ tₖ`, applied to `zero`:
/// `n` shared nodes and `2ⁿ` paths, which inference and beta reduction
/// substitute into.
#[test]
fn shared_terms_are_not_unfolded_into_trees() {
    let nat = c("Nat");
    let arrow = |a: Expr, b: Expr| Expr::pi(Name::from("x"), BinderInfo::Default, a, b);
    let fun = |b: Expr| Expr::lam(Name::from("x"), BinderInfo::Default, c("Nat"), b);
    let ctor = |s: &str, ty: Expr| Constructor { name: Name::from(s), ty };
    let mut t = Expr::bvar(0);
    for _ in 0..60 {
        t = Expr::app(Expr::app(c("add"), t.clone()), t);
    }
    let decls = [
        Declaration::Inductive(InductiveDecl {
            lparams: vec![],
            nparams: 0,
            types: vec![InductiveType {
                name: Name::from("Nat"),
                ty: Expr::sort(Level::zero().succ()),
                ctors: vec![ctor("Nat.zero", nat.clone()), ctor("Nat.succ", arrow(nat.clone(), nat.clone()))],
            }],
        }),
        Declaration::Axiom {
            name: Name::from("add"),
            lparams: vec![],
            ty: arrow(nat.clone(), arrow(nat.clone(), nat.clone())),
        },
        Declaration::Axiom {
            name: Name::from("P"),
            lparams: vec![],
            ty: arrow(nat, Expr::sort(Level::zero())),
        },
        Declaration::Axiom {
            name: Name::from("h"),
            lparams: vec![],
            ty: Expr::app(c("P"), t.instantiate1(&c("Nat.zero"))),
        },
        Declaration::Theorem {
            name: Name::from("t"),
            lparams: vec![],
            ty: Expr::app(c("P"), Expr::app(fun(t), c("Nat.zero"))),
            value: c("h"),
        },
    ];
    let text = export::write(&decls, None);
    assert_eq!(refcheck::with_stack(move || refcheck::check(&text, refcheck::FUEL)), refcheck::Verdict::Accept);
}

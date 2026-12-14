//! Reference shapes: `Eq`, `Iff`, `Nonempty`, the quotient constants and the
//! three standard axioms (EXPORT.md §7.3, §8.2). All are written in de Bruijn
//! form with the caller's universe parameter names, so "alpha-equal after
//! renaming level parameters by position" is plain `eq`.

use crate::env::{Env, Kind as CK, QuotKind};
use crate::expr::*;
use crate::level::{self, Level};
use crate::name::Name;

fn prop() -> Expr {
    sort(Level::Zero)
}

fn c(n: &str, ls: Vec<Level>) -> Expr {
    cnst(Name::of(n), ls)
}

/// `{α : Sort u} → α → α → Prop`
pub fn eq_type(u: &Level) -> Expr {
    pi(sort(u.clone()), pi(bvar(0), pi(bvar(1), prop())))
}

/// `{α : Sort u} → (a : α) → @Eq.{u} α a a`
pub fn eq_refl_type(u: &Level) -> Expr {
    pi(sort(u.clone()), pi(bvar(0), apps(c("Eq", vec![u.clone()]), [bvar(1), bvar(0), bvar(0)])))
}

/// A shape, given the declaration's own universe parameters.
type Shape<'a> = &'a dyn Fn(&[Level]) -> Expr;

/// Is `n` an inductive with exactly this many level parameters and
/// parameters, this type and these constructors?
fn ref_inductive(env: &Env, n: &str, nlp: usize, np: usize, ty: Shape, ctors: &[(&str, Shape)]) -> bool {
    let Some(i) = env.get(&Name::of(n)) else {
        return false;
    };
    let CK::Induct { nparams, ctors: cs, .. } = &i.kind else {
        return false;
    };
    if i.lparams.len() != nlp || *nparams != np || cs.len() != ctors.len() {
        return false;
    }
    let ls: Vec<Level> = i.lparams.iter().map(|p| Level::Param(p.clone())).collect();
    if !eq(&i.ty, &ty(&ls)) {
        return false;
    }
    cs.iter().zip(ctors).all(|(cn, (rn, rty))| *cn == Name::of(rn) && env.get(cn).is_some_and(|k| eq(&k.ty, &rty(&ls))))
}

pub fn eq_is_reference(env: &Env) -> bool {
    ref_inductive(env, "Eq", 1, 2, &|ls| eq_type(&ls[0]), &[("Eq.refl", &|ls| eq_refl_type(&ls[0]))])
}

fn iff_is_reference(env: &Env) -> bool {
    let iff = |a: Expr, b: Expr| apps(c("Iff", vec![]), [a, b]);
    ref_inductive(
        env,
        "Iff",
        0,
        2,
        &|_| pi(prop(), pi(prop(), prop())),
        &[("Iff.intro", &|_| {
            pi(prop(), pi(prop(), pi(pi(bvar(1), bvar(1)), pi(pi(bvar(1), bvar(3)), iff(bvar(3), bvar(2))))))
        })],
    )
}

fn nonempty_is_reference(env: &Env) -> bool {
    ref_inductive(
        env,
        "Nonempty",
        1,
        1,
        &|ls| pi(sort(ls[0].clone()), prop()),
        &[("Nonempty.intro", &|ls| {
            pi(sort(ls[0].clone()), pi(bvar(0), app(c("Nonempty", vec![ls[0].clone()]), bvar(1))))
        })],
    )
}

/// The four constants added by `QUOT`, with level parameters `u` (and `v`).
pub fn quot_consts() -> Vec<(Name, Vec<Name>, Expr, QuotKind)> {
    let un = Name::of("u");
    let vn = Name::of("v");
    let u = Level::Param(un.clone());
    let v = Level::Param(vn.clone());
    let rel = |a: u32| pi(bvar(a), pi(bvar(a + 1), prop()));
    let quot = |a: u32, r: u32| apps(c("Quot", vec![u.clone()]), [bvar(a), bvar(r)]);
    let ty = pi(sort(u.clone()), pi(rel(0), sort(level::max(&level::one(), &u))));
    let mk = pi(sort(u.clone()), pi(rel(0), pi(bvar(1), quot(2, 1))));
    // α r β f h q ⊢ β
    let h = pi(
        bvar(3),
        pi(
            bvar(4),
            pi(
                apps(bvar(4), [bvar(1), bvar(0)]),
                apps(c("Eq", vec![v.clone()]), [bvar(4), app(bvar(3), bvar(2)), app(bvar(3), bvar(1))]),
            ),
        ),
    );
    let lift =
        pi(sort(u.clone()), pi(rel(0), pi(sort(v.clone()), pi(pi(bvar(2), bvar(1)), pi(h, pi(quot(4, 3), bvar(3)))))));
    let mk_app = apps(c("Quot.mk", vec![u.clone()]), [bvar(3), bvar(2), bvar(0)]);
    let ind = pi(
        sort(u.clone()),
        pi(
            rel(0),
            pi(pi(quot(1, 0), prop()), pi(pi(bvar(2), app(bvar(1), mk_app)), pi(quot(3, 2), app(bvar(2), bvar(0))))),
        ),
    );
    vec![
        (Name::of("Quot"), vec![un.clone()], ty, QuotKind::Type),
        (Name::of("Quot.mk"), vec![un.clone()], mk, QuotKind::Mk),
        (Name::of("Quot.lift"), vec![un.clone(), vn], lift, QuotKind::Lift),
        (Name::of("Quot.ind"), vec![un], ind, QuotKind::Ind),
    ]
}

/// Is `AX name lps ty` one of the three standard axioms (§8.2)?
pub fn is_standard_axiom(env: &Env, name: &Name, lps: &[Name], ty: &Expr) -> bool {
    let ls: Vec<Level> = lps.iter().map(|p| Level::Param(p.clone())).collect();
    match name.to_string().as_str() {
        "propext" if ls.is_empty() => {
            let r = pi(
                prop(),
                pi(
                    prop(),
                    pi(
                        apps(c("Iff", vec![]), [bvar(1), bvar(0)]),
                        apps(c("Eq", vec![level::one()]), [prop(), bvar(2), bvar(1)]),
                    ),
                ),
            );
            eq(ty, &r) && iff_is_reference(env) && eq_is_reference(env)
        }
        "Classical.choice" if ls.len() == 1 => {
            let u = &ls[0];
            let r = pi(sort(u.clone()), pi(app(c("Nonempty", vec![u.clone()]), bvar(0)), bvar(1)));
            eq(ty, &r) && nonempty_is_reference(env)
        }
        "Quot.sound" if ls.len() == 1 && env.quot => {
            let u = &ls[0];
            let quot = |a: u32, r: u32| apps(c("Quot", vec![u.clone()]), [bvar(a), bvar(r)]);
            let mk = |x: u32| apps(c("Quot.mk", vec![u.clone()]), [bvar(4), bvar(3), bvar(x)]);
            let r = pi(
                sort(u.clone()),
                pi(
                    pi(bvar(0), pi(bvar(1), prop())),
                    pi(
                        bvar(1),
                        pi(
                            bvar(2),
                            pi(
                                apps(bvar(2), [bvar(1), bvar(0)]),
                                apps(c("Eq", vec![level::max(&level::one(), u)]), [quot(4, 3), mk(2), mk(1)]),
                            ),
                        ),
                    ),
                ),
            );
            eq(ty, &r) && eq_is_reference(env)
        }
        _ => false,
    }
}

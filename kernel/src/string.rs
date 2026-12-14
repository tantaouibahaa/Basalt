//! String literals (DESIGN.md §9b).
//!
//! A string literal `"s"` has type `String` and stands for
//! `String.mk [Char.mk c₁ h₁, …, Char.mk cₙ hₙ]`, where `cᵢ` are the Unicode
//! scalar values of `s` as Nat literals and each `hᵢ` is
//! `@Eq.refl.{1} Bool Bool.true`. Literals are typed and expanded only once
//! every constant involved has exactly the shape below (`string_shape_ok`),
//! mirroring the Nat and Bool gates:
//! ```text
//! List.{u}      : Type u → Type u
//! List.nil.{u}  : {α : Type u} → List.{u} α
//! List.cons.{u} : {α : Type u} → α → List.{u} α → List.{u} α
//! Nat.isValidChar : Nat → Prop := fun n =>
//!   @Eq.{1} Bool
//!     (Bool.rec.{1} (fun _ => Bool)
//!        (Bool.rec.{1} (fun _ => Bool) Bool.false (Nat.ble (Nat.succ n) 1114112) (Nat.ble 57344 n))
//!        Bool.true
//!        (Nat.ble (Nat.succ n) 55296))
//!     Bool.true
//! Char          : Type,  Char.mk   : (val : Nat) → Nat.isValidChar val → Char
//! String        : Type,  String.mk : List.{0} Char → String
//! ```
//! plus `Nat` and `Bool` with their standard shapes, `Eq` with Lean's shape
//! (constructor `Eq.refl`) and `Nat.ble` accelerated (i.e. its body is the
//! reference body of §9a). `Nat.isValidChar n` says
//! `n < 0xD800 ∨ (0xE000 ≤ n ∧ n < 0x110000)` (Lean's `Nat.isValidChar`), as
//! a Boolean equation, so its proofs for literal code points are `Eq.refl`.
//!
//! **[soundness]** The expansion is well-typed by construction: every `char`
//! of a Rust `str` is a Unicode scalar value, i.e. valid, and for valid `c`
//! the reference body of `Nat.isValidChar c` reduces (by the reference
//! `Nat.ble`, whose acceleration is exact) to `@Eq Bool Bool.true Bool.true`,
//! the type of `Eq.refl Bool.true`. Tests type-check expansions, including
//! the boundary code points.

use crate::env::{ConstantInfo, Environment, names};
use crate::expr::{BinderInfo, Expr};
use crate::level::Level;
use crate::name::Name;
use crate::nat::NatOp;
use num_bigint::BigUint;

pub fn list() -> Name {
    Name::from("List")
}
pub fn list_nil() -> Name {
    Name::from("List.nil")
}
pub fn list_cons() -> Name {
    Name::from("List.cons")
}
pub fn char_() -> Name {
    Name::from("Char")
}
pub fn char_mk() -> Name {
    Name::from("Char.mk")
}
pub fn is_valid_char() -> Name {
    Name::from("Nat.isValidChar")
}

fn cnst(n: Name) -> Expr {
    Expr::cnst(n, Vec::<Level>::new())
}
fn lit(k: u32) -> Expr {
    Expr::nat_lit(BigUint::from(k))
}

/// Type of `Nat.isValidChar`: `Nat → Prop`.
pub fn is_valid_char_type() -> Expr {
    Expr::arrow(cnst(names::nat()), Expr::prop())
}

/// Reference body of `Nat.isValidChar` (see the module documentation).
pub fn is_valid_char_value() -> Expr {
    let boolean = cnst(names::bool());
    let motive = Expr::lam(Name::from("_"), BinderInfo::Default, boolean.clone(), boolean.clone());
    let brec = |f: Expr, t: Expr, c: Expr| {
        Expr::apps(Expr::cnst(names::bool_rec(), vec![Level::one()]), [motive.clone(), f, t, c])
    };
    let ble = |a: Expr, b: Expr| Expr::apps(cnst(NatOp::Ble.name()), [a, b]);
    let n = Expr::bvar(0);
    let succ_n = Expr::app(cnst(names::nat_succ()), n.clone());
    let inner = brec(cnst(names::bool_false()), ble(succ_n.clone(), lit(0x11_0000)), ble(lit(0xE000), n));
    let outer = brec(inner, cnst(names::bool_true()), ble(succ_n, lit(0xD800)));
    let body = Expr::apps(Expr::cnst(names::eq(), vec![Level::one()]), [boolean, outer, cnst(names::bool_true())]);
    Expr::lam(Name::from("n"), BinderInfo::Default, cnst(names::nat()), body)
}

/// `Π (val : Nat), Nat.isValidChar val → Char`.
fn char_mk_type() -> Expr {
    Expr::pi(
        Name::from("val"),
        BinderInfo::Default,
        cnst(names::nat()),
        Expr::pi(
            Name::from("valid"),
            BinderInfo::Default,
            Expr::app(cnst(is_valid_char()), Expr::bvar(0)),
            cnst(char_()),
        ),
    )
}

/// A single-type, non-nested, non-indexed inductive `name` with no level
/// params, `Sort 1`, one constructor `ctor : ctor_ty`.
fn simple_structure_ok(env: &Environment, name: &Name, ctor: &Name, ctor_ty: &Expr) -> bool {
    let Some(ConstantInfo::Inductive(iv)) = env.get(name) else { return false };
    iv.cval.lparams.is_empty()
        && iv.nparams == 0
        && iv.nindices == 0
        && iv.all.len() == 1
        && iv.nnested == 0
        && iv.cval.ty == Expr::sort(Level::one())
        && iv.ctors == std::slice::from_ref(ctor)
        && matches!(env.get(ctor), Some(ConstantInfo::Constructor(cv)) if cv.cval.ty == *ctor_ty && cv.cval.lparams.is_empty())
}

/// Lean 4's `List`: one level param `u`, one param `α : Type u`.
fn list_shape_ok(env: &Environment) -> bool {
    let Some(ConstantInfo::Inductive(iv)) = env.get(&list()) else { return false };
    let [u] = iv.cval.lparams.as_slice() else { return false };
    let u = Level::param(u.clone());
    let ty_u = Expr::sort(u.succ());
    let list_of = |a: Expr| Expr::app(Expr::cnst(list(), vec![u.clone()]), a);
    let ok_ind = iv.nparams == 1
        && iv.nindices == 0
        && iv.all.len() == 1
        && iv.nnested == 0
        && iv.cval.ty == Expr::arrow(ty_u.clone(), ty_u.clone())
        && iv.ctors == [list_nil(), list_cons()];
    if !ok_ind {
        return false;
    }
    let imp = BinderInfo::Implicit;
    let nil_ty = Expr::pi(Name::from("α"), imp, ty_u.clone(), list_of(Expr::bvar(0)));
    // {α : Type u} → (head : α) → (tail : List α) → List α
    let cons_ty = Expr::pi(
        Name::from("α"),
        imp,
        ty_u,
        Expr::pi(
            Name::from("head"),
            BinderInfo::Default,
            Expr::bvar(0),
            Expr::pi(Name::from("tail"), BinderInfo::Default, list_of(Expr::bvar(1)), list_of(Expr::bvar(2))),
        ),
    );
    let ctor_ok = |c: &Name, t: &Expr| {
        matches!(env.get(c), Some(ConstantInfo::Constructor(cv)) if cv.cval.ty == *t && cv.cval.lparams == iv.cval.lparams)
    };
    ctor_ok(&list_nil(), &nil_ty) && ctor_ok(&list_cons(), &cons_ty)
}

/// Every prerequisite of string literals has its standard shape.
pub(crate) fn string_shape_ok(env: &Environment) -> bool {
    let ext = env.extensions();
    if !(ext.nat && ext.bool && ext.nat_op(NatOp::Ble)) || !env.contains(&names::string()) {
        return false;
    }
    let eq_ok = crate::quot::check_eq_shape(env).is_ok()
        && matches!(env.get(&names::eq()), Some(ConstantInfo::Inductive(iv)) if iv.ctors == [names::eq_refl()]);
    let valid_ok = matches!(
        env.get(&is_valid_char()),
        Some(ConstantInfo::Definition { cval, value, .. })
            if cval.lparams.is_empty() && cval.ty == is_valid_char_type() && *value == is_valid_char_value()
    );
    let string_ty = Expr::arrow(Expr::app(Expr::cnst(list(), vec![Level::zero()]), cnst(char_())), cnst(names::string()));
    eq_ok
        && valid_ok
        && list_shape_ok(env)
        && simple_structure_ok(env, &char_(), &char_mk(), &char_mk_type())
        && simple_structure_ok(env, &names::string(), &names::string_mk(), &string_ty)
}

/// The constructor form of a string literal (built from the end, so long
/// strings are no deep recursion here).
pub fn str_lit_to_ctor(s: &str) -> Expr {
    let ch = cnst(char_());
    let lz = || vec![Level::zero()];
    let proof = Expr::apps(Expr::cnst(names::eq_refl(), vec![Level::one()]), [cnst(names::bool()), cnst(names::bool_true())]);
    let nil = Expr::app(Expr::cnst(list_nil(), lz()), ch.clone());
    let cons = Expr::app(Expr::cnst(list_cons(), lz()), ch);
    let char_mk = cnst(char_mk());
    let list = s.chars().rev().fold(nil, |tail, c| {
        let c = Expr::apps(char_mk.clone(), [lit(c as u32), proof.clone()]);
        Expr::apps(cons.clone(), [c, tail])
    });
    Expr::app(cnst(names::string_mk()), list)
}

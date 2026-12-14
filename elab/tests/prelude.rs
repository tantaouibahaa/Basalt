//! `stdlib/Prelude.lean`: the Nat operations elaborate to the kernel's
//! reference bodies (so they are GMP-accelerated), and the basic theorems
//! are present and kernel-checked.

mod front;

use front::{accepts, big_stack, with_prelude};
use kernel::env::ConstantInfo;
use kernel::nat::NatOp;
use kernel::{Expr, Name};

#[test]
fn nat_ops_are_reference_bodies_and_accelerated() {
    big_stack(|| {
        let fe = with_prelude();
        for op in NatOp::ALL {
            let Some(ConstantInfo::Definition { value, .. }) = fe.env.get(&op.name()) else {
                panic!("{} missing", op.name());
            };
            assert!(*value == op.ref_value(), "{}:\n  got {}\n  ref {}", op.name(), value, op.ref_value());
            assert!(fe.env.extensions().nat_op(op), "{} not accelerated", op.name());
        }
    });
}

#[test]
fn theorems_are_present() {
    big_stack(|| {
        let fe = with_prelude();
        for n in [
            "Eq.symm",
            "Eq.trans",
            "Eq.subst",
            "congrArg",
            "Nat.add_zero",
            "Nat.zero_add",
            "Nat.add_succ",
            "Nat.succ_add",
            "Nat.add_comm",
            "Nat.add_assoc",
            "List.append_nil",
            "List.length_append",
            "List.append_assoc",
        ] {
            match fe.env.get(&Name::from_dotted(n)) {
                Some(ConstantInfo::Theorem { .. }) => {}
                other => panic!("{n}: {:?}", other.map(|c| c.name().clone())),
            }
        }
    });
}

/// The kernel's whnf of `@OfNat.ofNat Nat 5 (instOfNatNat 5)` is the literal
/// `5`, and class-based arithmetic on literals is accelerated.
#[test]
fn ofnat_nat_reduces_to_literal() {
    big_stack(|| {
        let fe = with_prelude();
        let n = |s: &str| Name::from_dotted(s);
        let z = kernel::Level::zero();
        let nat = Expr::cnst(n("Nat"), Vec::new());
        let five = Expr::nat_lit(5u32.into());
        let inst = Expr::app(Expr::cnst(n("instOfNatNat"), Vec::new()), five.clone());
        let e = Expr::apps(Expr::cnst(n("OfNat.ofNat"), vec![z]), [nat, five.clone(), inst]);
        let mut tc = kernel::tc::TypeChecker::new(&fe.env, &[]);
        assert_eq!(tc.whnf(&e).expect("whnf"), five);
    });
    accepts("example : 2 ^ 64 + 1 = 18446744073709551617 := rfl");
    accepts("example : (2 ^ 200) % 7 = 4 := rfl");
    accepts("example : (2 ^ 100) / (2 ^ 98) = 4 := rfl");
}

#[test]
fn big_literals_compute() {
    accepts("example : 100000 * 100000 = 10000000000 := rfl");
    accepts("example : 2 ^ 100 = 1267650600228229401496703205376 := rfl");
    accepts("example : 123456789 - 123456788 = 1 := rfl");
    accepts("theorem t : 99999999 + 1 = 100000000 := rfl");
}

#[test]
fn add_comm_statement() {
    big_stack(|| {
        let fe = with_prelude();
        let c = fe.env.get(&Name::from_dotted("Nat.add_comm")).expect("add_comm");
        // ∀ (n m : Nat), Nat.add n m = Nat.add m n — two binders, then Eq.
        let mut t: &Expr = c.ty();
        let mut n = 0;
        while let kernel::ExprKind::Pi(_, _, _, b) = t.kind() {
            n += 1;
            t = b;
        }
        assert_eq!(n, 2);
        assert!(t.get_app_fn().is_const_named(&Name::from("Eq")));
    });
}

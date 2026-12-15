//! Nat operations on arguments that mention a local but reduce to numerals
//! (`Nat.ble 0x40080000 (q b).pc` with `q b := ⟨0x40080004, b⟩`).
//!
//! The elaborator evaluates them with big integers (`elab/src/whnf.rs`,
//! `reduce_nat`); both kernels only evaluate closed applications (DESIGN.md
//! §9a) and check such a proof by unary reduction. These tests pin both
//! sides: what the elaborator now accepts, that the kernels still do not
//! evaluate open applications (so a big numeral is out of their reach),
//! and that small ones are checked by both kernels and round trip.

mod common;

use common::{big_stack, errors, render_errors, round_trip, with_prelude};
use kernel::{BinderInfo, Expr, ExprKind, Level, Name, TypeChecker};

fn is_lit(e: &Expr) -> bool {
    matches!(e.kind(), ExprKind::Lit(_))
}

const Q: &str = "structure P where\n  pc : Nat\n  b : Bool\n\
                 def q (b : Bool) : P := ⟨0x40080004, b⟩\n";

fn nat() -> Expr {
    Expr::cnst(Name::from("Nat"), Vec::<Level>::new())
}

fn cnst(n: &str) -> Expr {
    Expr::cnst(Name::from_dotted(n), Vec::<Level>::new())
}

/// `(fun _ : Nat => k) x`: a numeral behind a local that does not matter.
fn behind(k: u64, x: &Expr) -> Expr {
    Expr::app(Expr::lam(Name::from("y"), BinderInfo::Default, nat(), Expr::nat_lit(k.into())), x.clone())
}

/// The elaborator accepts the propositions of the report (`#check` does
/// not run the kernel): the numeral is reached by unfolding a definition,
/// a projection or a beta-redex that mention a local, also under `+`.
#[test]
fn elaborator_evaluates_open_applications() {
    let src = format!(
        "{Q}#check fun (b : Bool) => (rfl : Nat.ble 0x40080000 (q b).pc = true)\n\
         #check fun (n : Nat) => (rfl : Nat.ble 0x40080000 ((fun _ => 0x40080004) n) = true)\n\
         #check fun (b : Bool) => (rfl : Nat.ble 0x40080000 ((q b).pc + 4) = true)\n\
         #check fun (b : Bool) => (rfl : (q b).pc + 4 = 0x40080008)\n\
         #check fun (b : Bool) => (rfl : (q b).pc % 4096 = 4)\n\
         #check fun (b : Bool) => (rfl : Nat.beq ((q b).pc >>> 12) 0x40080 = true)\n"
    );
    let errs = errors(&src);
    assert!(errs.is_empty(), "{}", errs.join("\n"));
    // Still false when false.
    let src = format!("{Q}#check fun (b : Bool) => (rfl : Nat.ble 0x40080008 (q b).pc = true)\n");
    let errs = errors(&src);
    assert!(errs.iter().any(|e| e.contains("type mismatch")), "{errs:?}");
}

/// A local that matters is not a numeral: the application is left to
/// unfolding, and the budget for open evaluation (`elab::depth`) stops the
/// chain `y * 1000000 = y * 999999 + y = …` early instead of the general
/// recursion budget aborting the command.
#[test]
fn open_applications_on_real_locals_stay_cheap() {
    big_stack(|| {
        let fe = with_prelude();
        let mut m = elab::Meta::new(&fe.env);
        m.with_local_decl(Name::from("y"), BinderInfo::Default, nat(), |m, y| {
            let e = Expr::apps(cnst("Nat.mul"), [y.clone(), Expr::nat_lit(1_000_000u32.into())]);
            let before = elab::depth::trips();
            let t = std::time::Instant::now();
            let w = m.whnf(&e);
            assert_eq!(elab::depth::trips(), before, "the recursion budget was hit");
            assert!(!is_lit(&w), "{w:?}");
            assert!(t.elapsed().as_secs_f64() < 5.0);
            // The same with the argument behind a beta-redex: evaluated.
            let e = Expr::apps(cnst("Nat.mul"), [behind(3, &y), Expr::nat_lit(1_000_000u32.into())]);
            assert_eq!(m.whnf(&e), Expr::nat_lit(3_000_000u32.into()));
            let e = Expr::app(cnst("Nat.succ"), behind(5, &y));
            assert_eq!(m.whnf(&e), Expr::nat_lit(6u32.into()));
        });
    });
}

/// Pins the kernel's side (DESIGN.md §9a): its `whnf` does not evaluate an
/// application with a free variable even when the argument reduces to a
/// numeral, while the elaborator's does.
#[test]
fn kernel_does_not_evaluate_open_applications() {
    big_stack(|| {
        let fe = with_prelude();
        let lps: Vec<Name> = Vec::new();
        let mut tc = TypeChecker::new(&fe.env, &lps);
        let x = tc.mk_local(Name::from("x"), BinderInfo::Default, nat());
        let succ = Expr::app(cnst("Nat.succ"), behind(5, &x));
        let add = Expr::apps(cnst("Nat.add"), [behind(3, &x), Expr::nat_lit(4u32.into())]);
        let closed_add = Expr::apps(cnst("Nat.add"), [Expr::nat_lit(3u32.into()), Expr::nat_lit(4u32.into())]);
        // Closed: evaluated.
        assert_eq!(tc.whnf(&closed_add).unwrap(), Expr::nat_lit(7u32.into()));
        // Open: unfolded, not evaluated (`Nat.succ (…)`, not `6` / `7`).
        for e in [&succ, &add] {
            let w = tc.whnf(e).unwrap();
            assert!(!is_lit(&w), "the kernel evaluated an open application: {w:?}");
            assert!(w.get_app_fn().is_const_named(&Name::from_dotted("Nat.succ")), "{w:?}");
            // Still definitionally a numeral, by unary reduction.
            assert!(tc.is_def_eq(e, &w).unwrap());
        }
        assert!(tc.is_def_eq(&add, &Expr::nat_lit(7u32.into())).unwrap());

        let mut m = elab::Meta::new(&fe.env);
        m.with_local_decl(Name::from("x"), BinderInfo::Default, nat(), |m, x| {
            assert_eq!(m.whnf(&Expr::app(cnst("Nat.succ"), behind(5, &x))), Expr::nat_lit(6u32.into()));
            let add = Expr::apps(cnst("Nat.add"), [behind(3, &x), Expr::nat_lit(4u32.into())]);
            assert_eq!(m.whnf(&add), Expr::nat_lit(7u32.into()));
        });
    });
}

/// With small numerals the kernels' unary reduction is affordable: the
/// proofs are accepted by `export::replay` and `checker2`. (With the
/// report's `0x40080000` it is not: about 5 KB and 15 µs per unit in the
/// kernel, so this file uses `0x4000`.) `t5` is the unification problem of
/// the report, `(applySys (f s0).sysw s0.sys).SCTLR_EL1 =?= s0.sys.SCTLR_EL1`
/// (the register key `0xC100` is compared through a list behind a
/// projection of a definition applied to `s0`), which used to exhaust the
/// elaborator's recursion budget.
#[test]
fn small_open_numerals_round_trip() {
    let src = "structure P where\n  pc : Nat\n  b : Bool\n\
               def q (b : Bool) : P := ⟨0x4004, b⟩\n\
               example : Nat.ble 0x4000 (q true).pc = true := rfl\n\
               theorem t1 (b : Bool) : Nat.ble 0x4000 (q b).pc = true := rfl\n\
               theorem t2 (n : Nat) : Nat.ble 0x4000 ((fun _ => 0x4004) n) = true := rfl\n\
               theorem t3 (n : Nat) : Nat.ble 4 ((fun _ => 5) n) = true := rfl\n\
               theorem t4 (b : Bool) : Nat.ble 0x4000 ((q b).pc + 4) = true := rfl\n\
               structure Sys where\n  SCTLR_EL1 : Nat\n  TCR_EL1 : Nat\n\
               def applySys : List (Nat × Nat) → Sys → Sys\n  | [], s => s\n  \
               | w :: l, s => applySys l (if w.1 == 0xC100 then { s with TCR_EL1 := w.2 } else s)\n\
               structure Pt where\n  pc : Nat\n  sysw : List (Nat × Nat)\n\
               def g (s : Sys) (x : Nat × Nat) : Pt := ⟨0, [x, (0xC102, s.SCTLR_EL1)]⟩\n\
               theorem t5 (s0 : Sys) : (applySys (g s0 (0xC100, s0.TCR_EL1)).sysw s0).SCTLR_EL1 = s0.SCTLR_EL1 := rfl\n"
        .to_string();
    big_stack(move || {
        let mut fe = with_prelude();
        let errs = render_errors(&src, &fe.process_source(&src));
        assert!(errs.is_empty(), "{}", errs.join("\n"));
        round_trip(&fe, "open numerals");
    });
}

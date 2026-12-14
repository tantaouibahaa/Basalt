//! decls → text → decls is exact (binder names and infos included), and
//! text → decls → text is byte-identical for canonical output.

mod common;
use common::*;
use export::{read, write, write_parts};
use kernel::env::ReducibilityHint;
use kernel::expr::BinderInfo;
use kernel::{Declaration, Expr, Level, Name};

fn roundtrip(decls: &[Declaration], env: Option<&kernel::Environment>) -> String {
    let text = write(decls, env);
    let e = read(&text).unwrap_or_else(|err| panic!("{err}\n{text}"));
    assert!(decls_identical(&e.decls, decls), "decls differ after round trip\n{text}");
    let infos: Vec<_> = e.expected.iter().map(|x| x.info.clone()).collect();
    let again = write_parts(&e.decls, e.has_expected.then_some(&infos[..])).unwrap();
    assert_eq!(again, text, "text → decls → text is not byte-identical");
    text
}

#[test]
fn library_roundtrips() {
    let lib = library();
    roundtrip(&lib, None);
    let env = kernel_env(&lib);
    let text = roundtrip(&lib, Some(&env));
    assert!(text.contains("\nEXPECTED\n"));
    assert!(text.contains("\nXQUOT "));
    assert!(text.contains("\nQUOT\n"));
}

#[test]
fn worked_example_roundtrips() {
    let decls = worked_example();
    let env = kernel_env(&decls);
    roundtrip(&decls, None);
    roundtrip(&decls, Some(&env));
}

/// Things the kernel would not accept but the format must carry exactly.
#[test]
fn unusual_terms_roundtrip() {
    let weird = Name::anon().str("we ird\"\\").num(18446744073709551615).str("α→β\n\t\r\u{0}\u{7f}\u{85}").num(0).str("");
    let bis = [BinderInfo::Default, BinderInfo::Implicit, BinderInfo::StrictImplicit, BinderInfo::InstImplicit];
    let mut body = Expr::proj(n("S"), 4294967295, b(4294967294));
    for (i, bi) in bis.iter().enumerate() {
        body = Expr::lam(Name::anon().num(i as u64), *bi, Expr::str_lit("hi there\n\\\""), body);
        body = Expr::pi(Name::anon(), *bi, body.clone(), body);
    }
    let (u, v) = (lp("u"), lp("v"));
    let lvl = Level::imax_core(&Level::max_core(&u, &u), &Level::max_core(&v.succ().succ(), &Level::zero()));
    let big: num_bigint::BigUint = "123456789012345678901234567890123456789".parse().unwrap();
    let decls = vec![
        Declaration::Axiom { name: weird.clone(), lparams: vec![n("u"), n("v")], ty: Expr::sort(lvl.clone()) },
        Declaration::Definition {
            name: n("d"),
            lparams: vec![],
            ty: Expr::let_(Name::anon(), Expr::nat_lit(big), cl("c", &[lvl.clone(), Level::max(&u, &u)]), b(0)),
            value: body,
            hint: Some(ReducibilityHint::Opaque),
        },
        Declaration::Definition {
            name: n("e"),
            lparams: vec![],
            ty: Expr::prop(),
            value: Expr::prop(),
            hint: Some(ReducibilityHint::Regular(7)),
        },
        Declaration::Opaque { name: n("o"), lparams: vec![], ty: Expr::prop(), value: Expr::prop() },
        ind(&[], 0, vec![]),
        ind(&["u"], 3, vec![("A", Expr::prop(), vec![]), ("B", Expr::prop(), vec![("B.x", c("A")), ("B.y", c("B"))])]),
        Declaration::QuotInit,
        Declaration::QuotInit,
    ];
    let text = roundtrip(&decls, None);
    assert!(text.contains(r#"NS 1 0 "we\sird\"\\""#), "{text}");
    assert!(text.contains(r#""α→β\n\t\r\u{0}\u{7f}\u{85}""#), "{text}");
    assert!(text.contains(" 18446744073709551615\n"), "{text}");
    assert!(text.lines().any(|l| l.starts_with("EV ") && l.ends_with(" 4294967294")), "{text}");
    assert!(text.lines().any(|l| l.starts_with("EJ ") && l.contains(" 4294967295 ")), "{text}");
    assert!(text.contains(" O\n") && text.contains(" R\n"), "{text}");
}

/// Hash-consing is by exact structure: alpha-equivalent terms with different
/// binder names get different entries; identical terms share one.
#[test]
fn hash_consing_keys_on_binder_names() {
    let id_x = lam("x", D, Expr::prop(), b(0));
    let id_y = lam("y", D, Expr::prop(), b(0));
    let id_x_imp = lam("x", I, Expr::prop(), b(0));
    let id_x2 = lam("x", D, Expr::prop(), b(0)); // a distinct Arc, same structure
    assert_eq!(id_x, id_y); // the kernel's `==` is alpha-equivalence
    let decls = vec![
        axiom("a", &[], app(c("f"), &[id_x.clone(), id_y.clone()])),
        axiom("b", &[], app(c("f"), &[id_x2, id_x_imp])),
    ];
    let text = write(&decls, None);
    let count = |k: &str| text.lines().filter(|l| l.starts_with(k)).count();
    assert_eq!(count("EL "), 3, "{text}"); // x/d, y/d, x/i
    assert_eq!(count("ES "), 1, "{text}");
    assert_eq!(count("EV "), 1, "{text}");
    assert_eq!(count("EC "), 1, "{text}");
    let e = read(&text).unwrap();
    assert!(decls_identical(&e.decls, &decls));
}

/// Deep terms are written without recursion.
#[test]
fn deep_term_writes() {
    // Dropping a deep `Expr` recurses, so build it on a big stack.
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(|| {
            let mut e = Expr::prop();
            for _ in 0..100_000 {
                e = Expr::app(c("f"), e);
            }
            let text = write(&[axiom("deep", &[], e)], None);
            assert_eq!(text.lines().filter(|l| l.starts_with("EA ")).count(), 100_000);
            // The reader refuses terms nested deeper than its limit (RESOURCE).
            let err = read(&text).unwrap_err();
            assert_eq!(err.kind, export::ReadErrorKind::Resource);
            assert_eq!(err.line, 5 + export::MAX_EXPR_DEPTH as usize); // header, NS, NS, EC, then ES at depth 1
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn free_variables_are_not_exported() {
    let fv = Expr::fvar(kernel::FVarId::fresh());
    let err = export::try_write(&[axiom("bad", &[], fv)], None).unwrap_err();
    assert_eq!(err, export::WriteError::FreeVariable { decl: n("bad") });
}

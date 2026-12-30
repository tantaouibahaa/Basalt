//! Arithmetic on closed numbers is evaluated, also when the operation is
//! reached through type class instances.

fn accepts(theorem: &str) {
    let mut fe = tactic::frontend();
    for src in [include_str!("../../stdlib/Prelude.lean"), theorem] {
        let errors: Vec<_> =
            fe.process_source(src).into_iter().filter(elab::Message::is_error).map(|m| m.text).collect();
        assert!(errors.is_empty(), "{errors:?}");
    }
    let text = export::write(&fe.decls, None);
    assert_eq!(refcheck::with_stack(move || refcheck::check(&text, refcheck::FUEL)), refcheck::Verdict::Accept);
}

/// `4 * 2 ^ 36` is a projection of the `Mul Nat` instance applied to two
/// arguments. If the projection is reduced without them, `Nat.mul` unfolds
/// to its recursion and the check counts down from `2 ^ 36`.
#[test]
fn instance_arithmetic_is_not_unfolded() {
    accepts("theorem e : 4 * 2 ^ 36 = 4 * 2 ^ 36 := Eq.refl (4 * 68719476736)\n");
}

/// `Nat.succ (2 ^ 64)` is no numeral until its argument is evaluated.
#[test]
fn succ_of_a_closed_term_is_evaluated() {
    accepts("theorem e : 1 + Nat.succ (2 ^ 64) = 2 ^ 64 + 2 := rfl\n");
}

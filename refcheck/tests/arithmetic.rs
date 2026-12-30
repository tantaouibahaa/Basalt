//! Arithmetic on closed numbers is evaluated, also when the operation is
//! reached through type class instances.

/// `4 * 2 ^ 36` is a projection of the `Mul Nat` instance applied to two
/// arguments. If the projection is reduced without them, `Nat.mul` unfolds
/// to its recursion and the check counts down from `2 ^ 36`.
#[test]
fn instance_arithmetic_is_not_unfolded() {
    let prelude = include_str!("../../stdlib/Prelude.lean");
    let mut fe = tactic::frontend();
    for src in [prelude, "theorem e : 4 * 2 ^ 36 = 4 * 2 ^ 36 := Eq.refl (4 * 68719476736)\n"] {
        let errors: Vec<_> =
            fe.process_source(src).into_iter().filter(elab::Message::is_error).map(|m| m.text).collect();
        assert!(errors.is_empty(), "{errors:?}");
    }
    let text = export::write(&fe.decls, None);
    assert_eq!(refcheck::with_stack(move || refcheck::check(&text, refcheck::FUEL)), refcheck::Verdict::Accept);
}

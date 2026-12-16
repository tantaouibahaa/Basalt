//! Export test cases. Each case is written with the test-only `Builder`
//! (tests/common) and stored in `tests/cases/<name>.export`; the stored
//! files must stay in sync with the builder (regenerate them with
//! `CHECKER2_REGEN=1 cargo test -p basalt-checker2 --test cases`).
//! Hand-written files in the same directory (lexical cases, the worked
//! example of EXPORT.md) are checked too. Line 2 of every file states the
//! expected verdict: `# expect: ACCEPT`, `# expect: REJECT <line>` or
//! `# expect: UNSUPPORTED <line>`; an optional `# expect-mismatches: <n>`
//! line states the number of EXPECTED-section mismatches.

mod common;

use checker2::{Verdict, check_export_bytes};
use common::Builder;
use std::path::PathBuf;

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/cases")
}

// ------------------------------------------------------------ prelude pieces

const EQ_TYPE: &str = "(pi ((α (Sort u))) (-> α α Prop))";
const EQ_REFL: &str = "(pi ((α (Sort u)) (a α)) (Eq.{u} α a a))";

fn eq(b: &mut Builder) {
    b.ind(&["u"], 2, &[("Eq", EQ_TYPE, &[("Eq.refl", EQ_REFL)])]);
}

fn nat(b: &mut Builder) {
    b.ind(&[], 0, &[("Nat", "Type", &[("Nat.zero", "Nat"), ("Nat.succ", "(-> Nat Nat)")])]);
}

fn true_false(b: &mut Builder) {
    b.ind(&[], 0, &[("True", "Prop", &[("True.intro", "True")])]);
    b.ind(&[], 0, &[("False", "Prop", &[])]);
}

/// `add` recursing on the first argument: `0 + n = n` by computation.
fn nat_add(b: &mut Builder) {
    b.def(
        "add",
        &[],
        "(-> Nat Nat Nat)",
        "(fun ((n Nat) (m Nat)) (Nat.rec.{1} (fun ((_ Nat)) Nat) m (fun ((k Nat) (ih Nat)) (Nat.succ ih)) n))",
    );
}

fn congr_succ(b: &mut Builder) {
    b.thm(
        "congr_succ",
        &[],
        "(pi ((a Nat) (b Nat)) (-> (Eq.{1} Nat a b) (Eq.{1} Nat (Nat.succ a) (Nat.succ b))))",
        "(fun ((a Nat) (b Nat) (h (Eq.{1} Nat a b))) \
           (Eq.rec.{0,1} Nat a (fun ((x Nat) (_ (Eq.{1} Nat a x))) (Eq.{1} Nat (Nat.succ a) (Nat.succ x))) \
              (Eq.refl.{1} Nat (Nat.succ a)) b h))",
    );
}

fn or(b: &mut Builder) {
    b.ind(
        &[],
        2,
        &[(
            "Or",
            "(-> Prop Prop Prop)",
            &[
                ("Or.inl", "(pi ((a Prop) (b Prop)) (-> a (Or a b)))"),
                ("Or.inr", "(pi ((a Prop) (b Prop)) (-> b (Or a b)))"),
            ],
        )],
    );
}

const QUOT_SOUND: &str = "(pi ((α (Sort u)) (r (-> α α Prop)) (a α) (b α)) \
    (-> (r a b) (Eq.{max(1,u)} (Quot.{u} α r) (Quot.mk.{u} α r a) (Quot.mk.{u} α r b))))";

// ------------------------------------------------------------ cases

type Case = (&'static str, fn() -> String);

fn accept(b: Builder) -> String {
    b.finish("ACCEPT")
}

fn reject_at(b: Builder, decl: &str) -> String {
    let l = b.line_of(decl);
    b.finish(&format!("REJECT {l}"))
}

fn resource_at(b: Builder, decl: &str) -> String {
    let l = b.line_of(decl);
    b.finish(&format!("RESOURCE {l}"))
}

fn id_const_compose() -> String {
    let mut b = Builder::new();
    eq(&mut b);
    nat(&mut b);
    b.def("id", &["u"], "(pi ((α (Sort u))) (-> α α))", "(fun ((α (Sort u)) (a α)) a)");
    b.def(
        "const",
        &["u", "v"],
        "(pi ((α (Sort u)) (β (Sort v))) (-> α β α))",
        "(fun ((α (Sort u)) (β (Sort v)) (a α) (b β)) a)",
    );
    b.def(
        "compose",
        &["u", "v", "w"],
        "(pi ((α (Sort u)) (β (Sort v)) (γ (Sort w))) (-> (-> β γ) (-> α β) α γ))",
        "(fun ((α (Sort u)) (β (Sort v)) (γ (Sort w)) (g (-> β γ)) (f (-> α β)) (x α)) (g (f x)))",
    );
    b.thm(
        "compose_id",
        &["u"],
        "(pi ((α (Sort u)) (x α)) (Eq.{u} α (compose.{u,u,u} α α α (id.{u} α) (id.{u} α) x) x))",
        "(fun ((α (Sort u)) (x α)) (Eq.refl.{u} α x))",
    );
    b.thm(
        "const_app",
        &[],
        "(Eq.{1} Nat (const.{1,0} Nat (Eq.{1} Nat 0 0) 7 (Eq.refl.{1} Nat 0)) 7)",
        "(Eq.refl.{1} Nat 7)",
    );
    b.thm(
        "fun_eta",
        &[],
        "(pi ((f (-> Nat Nat))) (Eq.{1} (-> Nat Nat) (fun ((x Nat)) (f x)) f))",
        "(fun ((f (-> Nat Nat))) (Eq.refl.{1} (-> Nat Nat) f))",
    );
    // A let-bound variable whose value is a partially applied recursor.
    b.thm(
        "let_bound_recursor",
        &[],
        "(Eq.{1} Nat 3 3)",
        "(let f (-> Nat Nat) (Nat.rec.{1} (fun ((_ Nat)) Nat) 0 (fun ((k Nat) (ih Nat)) (Nat.succ ih))) \
           (id.{0} (Eq.{1} Nat (f 3) 3) (Eq.refl.{1} Nat 3)))",
    );
    b.thm("let_zeta", &[], "(Eq.{1} Nat (let x Nat 3 (id.{1} Nat x)) 3)", "(Eq.refl.{1} Nat 3)");
    accept(b)
}

fn church() -> String {
    let mut b = Builder::new();
    eq(&mut b);
    let ch = "(pi ((α Type)) (-> (-> α α) α α))";
    b.def("Church", &[], "(Sort 2)", ch);
    b.def("c0", &[], "Church", "(fun ((α Type) (f (-> α α)) (x α)) x)");
    b.def("csucc", &[], "(-> Church Church)", "(fun ((n Church) (α Type) (f (-> α α)) (x α)) (f (n α f x)))");
    b.def(
        "cadd",
        &[],
        "(-> Church Church Church)",
        "(fun ((m Church) (n Church) (α Type) (f (-> α α)) (x α)) (m α f (n α f x)))",
    );
    b.def(
        "cmul",
        &[],
        "(-> Church Church Church)",
        "(fun ((m Church) (n Church) (α Type) (f (-> α α))) (m α (n α f)))",
    );
    b.def("c2", &[], "Church", "(csucc (csucc c0))");
    b.def("c4", &[], "Church", "(csucc (csucc c2))");
    b.thm("two_add_two", &[], "(Eq.{2} Church (cadd c2 c2) c4)", "(Eq.refl.{2} Church c4)");
    b.thm("two_mul_two", &[], "(Eq.{2} Church (cmul c2 c2) c4)", "(Eq.refl.{2} Church c4)");
    accept(b)
}

fn church_wrong() -> String {
    let mut b = Builder::new();
    eq(&mut b);
    let ch = "(pi ((α Type)) (-> (-> α α) α α))";
    b.def("Church", &[], "(Sort 2)", ch);
    b.def("c0", &[], "Church", "(fun ((α Type) (f (-> α α)) (x α)) x)");
    b.def("csucc", &[], "(-> Church Church)", "(fun ((n Church) (α Type) (f (-> α α)) (x α)) (f (n α f x)))");
    b.def("c2", &[], "Church", "(csucc (csucc c0))");
    b.def("c3", &[], "Church", "(csucc c2)");
    b.thm("two_eq_three", &[], "(Eq.{2} Church c2 c3)", "(Eq.refl.{2} Church c2)");
    reject_at(b, "two_eq_three")
}

fn nat_arith() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    nat_add(&mut b);
    b.thm("zero_add", &[], "(pi ((n Nat)) (Eq.{1} Nat (add 0 n) n))", "(fun ((n Nat)) (Eq.refl.{1} Nat n))");
    congr_succ(&mut b);
    b.thm(
        "add_zero",
        &[],
        "(pi ((n Nat)) (Eq.{1} Nat (add n 0) n))",
        "(fun ((n Nat)) (Nat.rec.{0} (fun ((k Nat)) (Eq.{1} Nat (add k 0) k)) (Eq.refl.{1} Nat 0) \
           (fun ((k Nat) (ih (Eq.{1} Nat (add k 0) k))) (congr_succ (add k 0) k ih)) n))",
    );
    b.thm("two_add_two", &[], "(Eq.{1} Nat (add 2 2) 4)", "(Eq.refl.{1} Nat 4)");
    b.thm("big_add", &[], "(Eq.{1} Nat (add 300 200) 500)", "(Eq.refl.{1} Nat 500)");
    b.thm("succ_lit", &[], "(Eq.{1} Nat (Nat.succ (Nat.succ Nat.zero)) 2)", "(Eq.refl.{1} Nat 2)");
    accept(b)
}

fn wrong_add_zero() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    nat_add(&mut b);
    b.thm("add_zero", &[], "(pi ((n Nat)) (Eq.{1} Nat (add n 0) n))", "(fun ((n Nat)) (Eq.refl.{1} Nat n))");
    reject_at(b, "add_zero")
}

fn wrong_arith() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    nat_add(&mut b);
    b.thm("two_add_two", &[], "(Eq.{1} Nat (add 2 2) 5)", "(Eq.refl.{1} Nat 4)");
    reject_at(b, "two_add_two")
}

fn bad_rec_app() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    // The successor minor premise must take the IH too.
    b.def("pred_bad", &[], "(-> Nat Nat)", "(fun ((n Nat)) (Nat.rec.{1} (fun ((_ Nat)) Nat) 0 (fun ((k Nat)) k) n))");
    reject_at(b, "pred_bad")
}

fn bad_rec_motive() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    // Motive at the wrong universe: Nat.rec.{0} wants a motive into Prop.
    b.def(
        "f",
        &[],
        "(-> Nat Nat)",
        "(fun ((n Nat)) (Nat.rec.{0} (fun ((_ Nat)) Nat) 0 (fun ((k Nat) (ih Nat)) ih) n))",
    );
    reject_at(b, "f")
}

fn eq_symm_trans() -> String {
    let mut b = Builder::new();
    eq(&mut b);
    nat(&mut b);
    b.thm(
        "Eq.symm",
        &["u"],
        "(pi ((α (Sort u)) (a α) (b α)) (-> (Eq.{u} α a b) (Eq.{u} α b a)))",
        "(fun ((α (Sort u)) (a α) (b α) (h (Eq.{u} α a b))) \
           (Eq.rec.{0,u} α a (fun ((x α) (_ (Eq.{u} α a x))) (Eq.{u} α x a)) (Eq.refl.{u} α a) b h))",
    );
    b.thm(
        "Eq.trans",
        &["u"],
        "(pi ((α (Sort u)) (a α) (b α) (c α)) (-> (Eq.{u} α a b) (Eq.{u} α b c) (Eq.{u} α a c)))",
        "(fun ((α (Sort u)) (a α) (b α) (c α) (h1 (Eq.{u} α a b)) (h2 (Eq.{u} α b c))) \
           (Eq.rec.{0,u} α b (fun ((x α) (_ (Eq.{u} α b x))) (Eq.{u} α a x)) h1 c h2))",
    );
    b.thm(
        "use_trans",
        &[],
        "(pi ((x Nat) (y Nat) (h (Eq.{1} Nat x y))) (Eq.{1} Nat y x))",
        "(fun ((x Nat) (y Nat) (h (Eq.{1} Nat x y))) (Eq.trans.{1} Nat y x x (Eq.symm.{1} Nat x y h) (Eq.refl.{1} Nat x)))",
    );
    // K-like reduction: Eq.rec computes on any proof of `a = a`.
    b.thm(
        "k_reduction",
        &[],
        "(pi ((a Nat) (h (Eq.{1} Nat a a)) (x Nat)) \
           (Eq.{1} Nat (Eq.rec.{1,1} Nat a (fun ((c Nat) (_ (Eq.{1} Nat a c))) Nat) x a h) x))",
        "(fun ((a Nat) (h (Eq.{1} Nat a a)) (x Nat)) (Eq.refl.{1} Nat x))",
    );
    // Proof irrelevance.
    b.thm(
        "proof_irrel",
        &[],
        "(pi ((a Nat) (h1 (Eq.{1} Nat a a)) (h2 (Eq.{1} Nat a a))) (Eq.{0} (Eq.{1} Nat a a) h1 h2))",
        "(fun ((a Nat) (h1 (Eq.{1} Nat a a)) (h2 (Eq.{1} Nat a a))) (Eq.refl.{0} (Eq.{1} Nat a a) h1))",
    );
    accept(b)
}

fn k_needs_matching_type() -> String {
    let mut b = Builder::new();
    eq(&mut b);
    nat(&mut b);
    // h : a = b does not reduce Eq.rec (not K: the indices differ).
    b.thm(
        "not_k",
        &[],
        "(pi ((a Nat) (b Nat) (h (Eq.{1} Nat a b)) (x Nat)) \
           (Eq.{1} Nat (Eq.rec.{1,1} Nat a (fun ((c Nat) (_ (Eq.{1} Nat a c))) Nat) x b h) x))",
        "(fun ((a Nat) (b Nat) (h (Eq.{1} Nat a b)) (x Nat)) (Eq.refl.{1} Nat x))",
    );
    reject_at(b, "not_k")
}

fn even_odd() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    true_false(&mut b);
    b.ind(
        &[],
        0,
        &[
            (
                "Even",
                "(-> Nat Prop)",
                &[("Even.zero", "(Even 0)"), ("Even.succ", "(pi ((n Nat)) (-> (Odd n) (Even (Nat.succ n))))")],
            ),
            ("Odd", "(-> Nat Prop)", &[("Odd.succ", "(pi ((n Nat)) (-> (Even n) (Odd (Nat.succ n))))")]),
        ],
    );
    b.thm("even_two", &[], "(Even 2)", "(Even.succ 1 (Odd.succ 0 Even.zero))");
    b.thm(
        "even_true",
        &[],
        "(pi ((n Nat)) (-> (Even n) True))",
        "(fun ((n Nat) (h (Even n))) (Even.rec (fun ((a Nat) (_ (Even a))) True) (fun ((a Nat) (_ (Odd a))) True) \
           True.intro (fun ((k Nat) (_ (Odd k)) (_ih True)) True.intro) \
           (fun ((k Nat) (_ (Even k)) (_ih True)) True.intro) n h))",
    );
    b.thm(
        "odd_true",
        &[],
        "(pi ((n Nat)) (-> (Odd n) True))",
        "(fun ((n Nat) (h (Odd n))) (Odd.rec (fun ((a Nat) (_ (Even a))) True) (fun ((a Nat) (_ (Odd a))) True) \
           True.intro (fun ((k Nat) (_ (Odd k)) (_ih True)) True.intro) \
           (fun ((k Nat) (_ (Even k)) (_ih True)) True.intro) n h))",
    );
    accept(b)
}

fn even_large_elim() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    b.ind(
        &[],
        0,
        &[
            (
                "Even",
                "(-> Nat Prop)",
                &[("Even.zero", "(Even 0)"), ("Even.succ", "(pi ((n Nat)) (-> (Odd n) (Even (Nat.succ n))))")],
            ),
            ("Odd", "(-> Nat Prop)", &[("Odd.succ", "(pi ((n Nat)) (-> (Even n) (Odd (Nat.succ n))))")]),
        ],
    );
    // Mutual predicates eliminate only into Prop: no universe argument.
    b.def(
        "even_data",
        &[],
        "(pi ((n Nat)) (-> (Even n) Nat))",
        "(fun ((n Nat) (h (Even n))) (Even.rec.{1} (fun ((a Nat) (_ (Even a))) Nat) (fun ((a Nat) (_ (Odd a))) Nat) \
           0 (fun ((k Nat) (_ (Odd k)) (ih Nat)) ih) (fun ((k Nat) (_ (Even k)) (ih Nat)) ih) n h))",
    );
    reject_at(b, "even_data")
}

fn vec_case() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    b.ind(
        &["u"],
        1,
        &[(
            "Vec",
            "(pi ((α (Sort u+1))) (-> Nat (Sort u+1)))",
            &[
                ("Vec.nil", "(pi ((α (Sort u+1))) (Vec.{u} α 0))"),
                ("Vec.cons", "(pi ((α (Sort u+1)) (n Nat)) (-> α (Vec.{u} α n) (Vec.{u} α (Nat.succ n))))"),
            ],
        )],
    );
    b.def(
        "Vec.length",
        &["u"],
        "(pi ((α (Sort u+1)) (n Nat)) (-> (Vec.{u} α n) Nat))",
        "(fun ((α (Sort u+1)) (n Nat) (v (Vec.{u} α n))) \
           (Vec.rec.{1,u} α (fun ((k Nat) (_ (Vec.{u} α k))) Nat) 0 \
              (fun ((k Nat) (a α) (t (Vec.{u} α k)) (ih Nat)) (Nat.succ ih)) n v))",
    );
    b.thm(
        "length_two",
        &[],
        "(Eq.{1} Nat (Vec.length.{0} Nat 2 (Vec.cons.{0} Nat 1 7 (Vec.cons.{0} Nat 0 8 (Vec.nil.{0} Nat)))) 2)",
        "(Eq.refl.{1} Nat 2)",
    );
    accept(b)
}

fn prod_case() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    b.ind(
        &["u", "v"],
        2,
        &[(
            "Prod",
            "(pi ((α (Sort u+1)) (β (Sort v+1))) (Sort max(u,v)+1))",
            &[("Prod.mk", "(pi ((α (Sort u+1)) (β (Sort v+1))) (-> α β (Prod.{u,v} α β)))")],
        )],
    );
    b.def(
        "Prod.fst",
        &["u", "v"],
        "(pi ((α (Sort u+1)) (β (Sort v+1))) (-> (Prod.{u,v} α β) α))",
        "(fun ((α (Sort u+1)) (β (Sort v+1)) (p (Prod.{u,v} α β))) (proj Prod 0 p))",
    );
    b.def(
        "Prod.snd",
        &["u", "v"],
        "(pi ((α (Sort u+1)) (β (Sort v+1))) (-> (Prod.{u,v} α β) β))",
        "(fun ((α (Sort u+1)) (β (Sort v+1)) (p (Prod.{u,v} α β))) (proj Prod 1 p))",
    );
    b.thm("fst_mk", &[], "(Eq.{1} Nat (Prod.fst.{0,0} Nat Nat (Prod.mk.{0,0} Nat Nat 1 2)) 1)", "(Eq.refl.{1} Nat 1)");
    b.thm("snd_mk", &[], "(Eq.{1} Nat (Prod.snd.{0,0} Nat Nat (Prod.mk.{0,0} Nat Nat 1 2)) 2)", "(Eq.refl.{1} Nat 2)");
    b.thm(
        "prod_eta",
        &[],
        "(pi ((p (Prod.{0,0} Nat Nat))) (Eq.{1} (Prod.{0,0} Nat Nat) p \
           (Prod.mk.{0,0} Nat Nat (Prod.fst.{0,0} Nat Nat p) (Prod.snd.{0,0} Nat Nat p))))",
        "(fun ((p (Prod.{0,0} Nat Nat))) (Eq.refl.{1} (Prod.{0,0} Nat Nat) p))",
    );
    // Iota on a variable major premise goes through structure eta.
    b.thm(
        "rec_eta",
        &[],
        "(pi ((p (Prod.{0,0} Nat Nat))) (Eq.{1} Nat \
           (Prod.rec.{1,0,0} Nat Nat (fun ((_ (Prod.{0,0} Nat Nat))) Nat) (fun ((a Nat) (b Nat)) a) p) (proj Prod 0 p)))",
        "(fun ((p (Prod.{0,0} Nat Nat))) (Eq.refl.{1} Nat (proj Prod 0 p)))",
    );
    // Unit-like types: any two values are equal.
    b.ind(&[], 0, &[("Unit", "Type", &[("Unit.unit", "Unit")])]);
    b.thm(
        "unit_eq",
        &[],
        "(pi ((a Unit) (b Unit)) (Eq.{1} Unit a b))",
        "(fun ((a Unit) (b Unit)) (Eq.refl.{1} Unit a))",
    );
    accept(b)
}

fn quot_case() -> String {
    let mut b = Builder::new();
    eq(&mut b);
    b.quot();
    b.ax("Quot.sound", &["u"], QUOT_SOUND);
    b.thm(
        "lift_mk",
        &["u", "v"],
        "(pi ((α (Sort u)) (r (-> α α Prop)) (β (Sort v)) (f (-> α β)) \
              (h (pi ((a α) (b α)) (-> (r a b) (Eq.{v} β (f a) (f b))))) (a α)) \
           (Eq.{v} β (Quot.lift.{u,v} α r β f h (Quot.mk.{u} α r a)) (f a)))",
        "(fun ((α (Sort u)) (r (-> α α Prop)) (β (Sort v)) (f (-> α β)) \
              (h (pi ((a α) (b α)) (-> (r a b) (Eq.{v} β (f a) (f b))))) (a α)) (Eq.refl.{v} β (f a)))",
    );
    b.thm(
        "ind_mk",
        &["u"],
        "(pi ((α (Sort u)) (r (-> α α Prop)) (β (-> (Quot.{u} α r) Prop)) \
              (h (pi ((a α)) (β (Quot.mk.{u} α r a)))) (q (Quot.{u} α r))) (β q))",
        "(fun ((α (Sort u)) (r (-> α α Prop)) (β (-> (Quot.{u} α r) Prop)) \
              (h (pi ((a α)) (β (Quot.mk.{u} α r a)))) (q (Quot.{u} α r))) (Quot.ind.{u} α r β h q))",
    );
    accept(b)
}

fn quot_lift_wrong() -> String {
    let mut b = Builder::new();
    eq(&mut b);
    b.quot();
    // Quot.lift does not reduce on a variable.
    b.thm(
        "lift_var",
        &["u", "v"],
        "(pi ((α (Sort u)) (r (-> α α Prop)) (β (Sort v)) (f (-> α β)) \
              (h (pi ((a α) (b α)) (-> (r a b) (Eq.{v} β (f a) (f b))))) (q (Quot.{u} α r)) (a α)) \
           (Eq.{v} β (Quot.lift.{u,v} α r β f h q) (f a)))",
        "(fun ((α (Sort u)) (r (-> α α Prop)) (β (Sort v)) (f (-> α β)) \
              (h (pi ((a α) (b α)) (-> (r a b) (Eq.{v} β (f a) (f b))))) (q (Quot.{u} α r)) (a α)) \
              (Eq.refl.{v} β (f a)))",
    );
    reject_at(b, "lift_var")
}

fn quot_without_eq() -> String {
    let mut b = Builder::new();
    b.ind(&["u"], 2, &[("Eq", EQ_TYPE, &[("Eq.refl", "(pi ((α (Sort u)) (a α) (b α)) (Eq.{u} α a b))")])]);
    b.quot();
    reject_at(b, "Quot")
}

fn nonstandard_axioms() -> String {
    let mut b = Builder::new();
    true_false(&mut b);
    b.ax("cheat", &[], "False");
    b.ax("propext", &[], "(pi ((a Prop) (b Prop)) True)");
    accept(b)
}

fn negative_occurrence() -> String {
    let mut b = Builder::new();
    true_false(&mut b);
    b.ind(&[], 0, &[("Bad", "Type", &[("Bad.mk", "(-> (-> Bad False) Bad)")])]);
    reject_at(b, "Bad")
}

fn type_in_type() -> String {
    let mut b = Builder::new();
    b.def("tt", &[], "Type", "Type");
    reject_at(b, "tt")
}

fn or_rec_into_type() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    true_false(&mut b);
    or(&mut b);
    b.def(
        "choose",
        &[],
        "(-> (Or True True) Nat)",
        "(fun ((h (Or True True))) (Or.rec.{1} True True (fun ((_ (Or True True))) Nat) (fun ((_ True)) 0) (fun ((_ True)) 1) h))",
    );
    reject_at(b, "choose")
}

fn or_rec_motive_type() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    true_false(&mut b);
    or(&mut b);
    b.def(
        "choose",
        &[],
        "(-> (Or True True) Nat)",
        "(fun ((h (Or True True))) (Or.rec True True (fun ((_ (Or True True))) Nat) (fun ((_ True)) 0) (fun ((_ True)) 1) h))",
    );
    reject_at(b, "choose")
}

fn universe_too_big() -> String {
    let mut b = Builder::new();
    b.ind(&[], 0, &[("Big", "Type", &[("Big.mk", "(-> Type Big)")])]);
    reject_at(b, "Big")
}

fn universe_param_field() -> String {
    let mut b = Builder::new();
    // A field in Sort u does not fit in Type (u may be 2).
    b.ind(&["u"], 0, &[("Box", "Type", &[("Box.mk", "(-> (Sort u) Box.{u})")])]);
    reject_at(b, "Box")
}

fn universe_ok_fields() -> String {
    let mut b = Builder::new();
    // Fields in Sort u and Sort (imax u 0) fit in Sort (max 1 u).
    b.ind(
        &["u"],
        1,
        &[(
            "Box",
            "(pi ((α (Sort u))) (Sort max(1,u)))",
            &[("Box.mk", "(pi ((α (Sort u))) (-> α (-> α Prop) (Box.{u} α)))")],
        )],
    );
    accept(b)
}

fn undeclared_universe() -> String {
    let mut b = Builder::new();
    b.def("foo", &[], "(Sort u+1)", "(Sort u)");
    reject_at(b, "foo")
}

fn theorem_not_prop() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    b.thm("t", &[], "Nat", "0");
    reject_at(b, "t")
}

fn literal_before_nat() -> String {
    let mut b = Builder::new();
    b.ax("Nat", &[], "Type");
    b.def("five", &[], "Nat", "5");
    reject_at(b, "five")
}

fn nonstandard_nat_no_literals() -> String {
    let mut b = Builder::new();
    // Constructors in the wrong order: literals stay unavailable.
    b.ind(&[], 0, &[("Nat", "Type", &[("Nat.succ", "(-> Nat Nat)"), ("Nat.zero", "Nat")])]);
    b.def("five", &[], "Nat", "5");
    reject_at(b, "five")
}

fn redeclare_rec() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    b.def("Nat.rec", &[], "Nat", "Nat.zero");
    reject_at(b, "Nat.rec")
}

fn nested_without_feat() -> String {
    let mut b = Builder::new();
    b.ind(
        &["u"],
        1,
        &[(
            "List",
            "(-> (Sort u+1) (Sort u+1))",
            &[
                ("List.nil", "(pi ((α (Sort u+1))) (List.{u} α))"),
                ("List.cons", "(pi ((α (Sort u+1))) (-> α (List.{u} α) (List.{u} α)))"),
            ],
        )],
    );
    b.ind(&[], 0, &[("Tree", "Type", &[("Tree.node", "(-> (List.{0} Tree) Tree)")])]);
    reject_at(b, "Tree")
}

/// The feature changes nothing for a block without nested occurrences.
fn nested_with_feat() -> String {
    let mut b = Builder::new();
    b.raw("FEAT nested-inductive");
    b.ind(&[], 0, &[("Tree", "Type", &[("Tree.leaf", "Tree")])]);
    b.ind(&[], 0, &[("Bad", "Type", &[("Bad.mk", "(-> (-> Bad Tree) Bad)")])]);
    reject_at(b, "Bad")
}

fn non_uniform_param() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    b.ind(&[], 1, &[("T", "(-> Type Type)", &[("T.mk", "(pi ((α Type)) (-> (T Nat) (T α)))")])]);
    reject_at(b, "T")
}

fn wrong_ctor_result() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "Nat")])]);
    reject_at(b, "T")
}

fn ex(b: &mut Builder) {
    b.ind(
        &[],
        2,
        &[(
            "Ex",
            "(pi ((α Type)) (-> (-> α Prop) Prop))",
            &[("Ex.intro", "(pi ((α Type) (p (-> α Prop)) (a α)) (-> (p a) (Ex α p)))")],
        )],
    );
}

fn prop_structure_projection() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    true_false(&mut b);
    b.ind(&[], 2, &[("And", "(-> Prop Prop Prop)", &[("And.intro", "(pi ((a Prop) (b Prop)) (-> a b (And a b)))")])]);
    // Projecting proofs out of a proof is fine; projecting data is not.
    b.thm(
        "and_right",
        &[],
        "(pi ((a Prop) (b Prop) (h (And a b))) b)",
        "(fun ((a Prop) (b Prop) (h (And a b))) (proj And 1 h))",
    );
    ex(&mut b);
    b.def(
        "witness",
        &[],
        "(-> (Ex Nat (fun ((_ Nat)) True)) Nat)",
        "(fun ((h (Ex Nat (fun ((_ Nat)) True)))) (proj Ex 0 h))",
    );
    reject_at(b, "witness")
}

fn prop_structure_dependent_projection() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    true_false(&mut b);
    ex(&mut b);
    // The proof field's type mentions the witness: also rejected.
    b.thm(
        "ex_proof",
        &[],
        "(pi ((h (Ex Nat (fun ((_ Nat)) True)))) True)",
        "(fun ((h (Ex Nat (fun ((_ Nat)) True)))) (proj Ex 1 h))",
    );
    reject_at(b, "ex_proof")
}

fn exists_no_large_elim() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    true_false(&mut b);
    ex(&mut b);
    b.def(
        "witness",
        &[],
        "(-> (Ex Nat (fun ((_ Nat)) True)) Nat)",
        "(fun ((h (Ex Nat (fun ((_ Nat)) True)))) \
           (Ex.rec.{1} Nat (fun ((_ Nat)) True) (fun ((_ (Ex Nat (fun ((_ Nat)) True)))) Nat) (fun ((a Nat) (_ True)) a) h))",
    );
    reject_at(b, "witness")
}

fn string_literal() -> String {
    let mut b = Builder::new();
    b.ax("String", &[], "Type");
    b.def("s", &[], "String", "(str \"hi there\")");
    let l = b.line_of("s");
    b.finish(&format!("UNSUPPORTED {l}"))
}

fn opaque_not_unfolded() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    b.opq("secret", &[], "Nat", "5");
    b.thm("leak", &[], "(Eq.{1} Nat secret 5)", "(Eq.refl.{1} Nat 5)");
    reject_at(b, "leak")
}

fn theorem_unfolds() -> String {
    let mut b = Builder::new();
    true_false(&mut b);
    eq(&mut b);
    b.thm("triv", &[], "True", "True.intro");
    b.thm("triv_eq", &[], "(Eq.{0} True triv True.intro)", "(Eq.refl.{0} True True.intro)");
    accept(b)
}

fn reflexive_and_acc() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    // A reflexive type: the IH of `lim` is a function.
    b.ind(&[], 0, &[("Ord", "Type", &[("Ord.zero", "Ord"), ("Ord.lim", "(-> (-> Nat Ord) Ord)")])]);
    b.def(
        "Ord.depth0",
        &[],
        "(-> Ord Nat)",
        "(fun ((o Ord)) (Ord.rec.{1} (fun ((_ Ord)) Nat) 7 (fun ((g (-> Nat Ord)) (ih (-> Nat Nat))) (ih 0)) o))",
    );
    b.thm(
        "depth0_lim",
        &[],
        "(Eq.{1} Nat (Ord.depth0 (Ord.lim (fun ((n Nat)) (Ord.lim (fun ((m Nat)) Ord.zero))))) 7)",
        "(Eq.refl.{1} Nat 7)",
    );
    // Acc: a predicate with large elimination (its data field is an index).
    b.ind(
        &["u"],
        2,
        &[(
            "Acc",
            "(pi ((α (Sort u)) (r (-> α α Prop))) (-> α Prop))",
            &[(
                "Acc.intro",
                "(pi ((α (Sort u)) (r (-> α α Prop)) (x α)) \
                   (-> (pi ((y α)) (-> (r y x) (Acc.{u} α r y))) (Acc.{u} α r x)))",
            )],
        )],
    );
    b.def(
        "Acc.toNat",
        &["u"],
        "(pi ((α (Sort u)) (r (-> α α Prop)) (x α)) (-> (Acc.{u} α r x) Nat))",
        "(fun ((α (Sort u)) (r (-> α α Prop)) (x α) (a (Acc.{u} α r x))) \
           (Acc.rec.{1,u} α r (fun ((y α) (_ (Acc.{u} α r y))) Nat) \
              (fun ((y α) (h (pi ((z α)) (-> (r z y) (Acc.{u} α r z)))) \
                    (ih (pi ((z α)) (-> (r z y) Nat)))) 3) x a))",
    );
    b.thm(
        "acc_intro",
        &[],
        "(pi ((h (pi ((z Nat)) (-> (Eq.{1} Nat z 0) (Acc.{1} Nat (fun ((a Nat) (b Nat)) (Eq.{1} Nat a b)) z))))) \
           (Eq.{1} Nat (Acc.toNat.{1} Nat (fun ((a Nat) (b Nat)) (Eq.{1} Nat a b)) 0 \
              (Acc.intro.{1} Nat (fun ((a Nat) (b Nat)) (Eq.{1} Nat a b)) 0 h)) 3))",
        "(fun ((h (pi ((z Nat)) (-> (Eq.{1} Nat z 0) (Acc.{1} Nat (fun ((a Nat) (b Nat)) (Eq.{1} Nat a b)) z))))) \
           (Eq.refl.{1} Nat 3))",
    );
    // And (proof fields) and False (no constructors) eliminate into any sort.
    true_false(&mut b);
    b.ind(&[], 2, &[("And", "(-> Prop Prop Prop)", &[("And.intro", "(pi ((a Prop) (b Prop)) (-> a b (And a b)))")])]);
    b.def(
        "and_data",
        &[],
        "(-> (And True True) Nat)",
        "(fun ((h (And True True))) (And.rec.{1} True True (fun ((_ (And True True))) Nat) (fun ((x True) (y True)) 1) h))",
    );
    b.def(
        "False.elim",
        &["u"],
        "(pi ((C (Sort u))) (-> False C))",
        "(fun ((C (Sort u)) (h False)) (False.rec.{u} (fun ((_ False)) C) h))",
    );
    accept(b)
}

fn mutual_tree_forest() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    b.ind(
        &[],
        1,
        &[
            ("Tree", "(-> Type Type)", &[("Tree.node", "(pi ((α Type)) (-> α (Forest α) (Tree α)))")]),
            (
                "Forest",
                "(-> Type Type)",
                &[
                    ("Forest.nil", "(pi ((α Type)) (Forest α))"),
                    ("Forest.cons", "(pi ((α Type)) (-> (Tree α) (Forest α) (Forest α)))"),
                ],
            ),
        ],
    );
    b.def(
        "Tree.size",
        &[],
        "(pi ((α Type)) (-> (Tree α) Nat))",
        "(fun ((α Type) (t (Tree α))) (Tree.rec.{1} α (fun ((_ (Tree α))) Nat) (fun ((_ (Forest α))) Nat) \
           (fun ((a α) (f (Forest α)) (ih Nat)) (Nat.succ ih)) 0 \
           (fun ((x (Tree α)) (f (Forest α)) (ihx Nat) (ihf Nat)) (Nat.rec.{1} (fun ((_ Nat)) Nat) ihf (fun ((k Nat) (r Nat)) (Nat.succ r)) ihx)) t))",
    );
    b.thm(
        "size_two",
        &[],
        "(Eq.{1} Nat (Tree.size Nat (Tree.node Nat 1 (Forest.cons Nat (Tree.node Nat 2 (Forest.nil Nat)) (Forest.nil Nat)))) 2)",
        "(Eq.refl.{1} Nat 2)",
    );
    accept(b)
}

fn indexed_reflexive() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    b.ind(
        &[],
        0,
        &[(
            "Fam",
            "(-> Nat Type)",
            &[("Fam.base", "(Fam 0)"), ("Fam.mk", "(pi ((n Nat)) (-> (-> Nat (Fam n)) (Fam (Nat.succ n))))")],
        )],
    );
    b.def(
        "Fam.depth",
        &[],
        "(pi ((n Nat)) (-> (Fam n) Nat))",
        "(fun ((n Nat) (x (Fam n))) (Fam.rec.{1} (fun ((k Nat) (_ (Fam k))) Nat) 0 \
           (fun ((k Nat) (f (-> Nat (Fam k))) (ih (-> Nat Nat))) (Nat.succ (ih 5))) n x))",
    );
    b.thm(
        "depth_two",
        &[],
        "(Eq.{1} Nat (Fam.depth 2 (Fam.mk 1 (fun ((i Nat)) (Fam.mk 0 (fun ((j Nat)) Fam.base))))) 2)",
        "(Eq.refl.{1} Nat 2)",
    );
    accept(b)
}

fn subtype_eta() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    b.ind(
        &["u"],
        2,
        &[(
            "Subtype",
            "(pi ((α (Sort u))) (-> (-> α Prop) (Sort max(1,u))))",
            &[("Subtype.mk", "(pi ((α (Sort u)) (p (-> α Prop)) (val α)) (-> (p val) (Subtype.{u} α p)))")],
        )],
    );
    b.thm(
        "subtype_eta",
        &["u"],
        "(pi ((α (Sort u)) (p (-> α Prop)) (x (Subtype.{u} α p))) \
           (Eq.{max(1,u)} (Subtype.{u} α p) x (Subtype.mk.{u} α p (proj Subtype 0 x) (proj Subtype 1 x))))",
        "(fun ((α (Sort u)) (p (-> α Prop)) (x (Subtype.{u} α p))) (Eq.refl.{max(1,u)} (Subtype.{u} α p) x))",
    );
    b.thm(
        "subtype_rec_eta",
        &["u"],
        "(pi ((α (Sort u)) (p (-> α Prop)) (x (Subtype.{u} α p))) \
           (Eq.{u} α (Subtype.rec.{u,u} α p (fun ((_ (Subtype.{u} α p))) α) (fun ((v α) (h (p v))) v) x) (proj Subtype 0 x)))",
        "(fun ((α (Sort u)) (p (-> α Prop)) (x (Subtype.{u} α p))) (Eq.refl.{u} α (proj Subtype 0 x)))",
    );
    accept(b)
}

fn mutual_level_mismatch() -> String {
    let mut b = Builder::new();
    b.ind(&[], 0, &[("A", "Type", &[("A.mk", "(-> B A)")]), ("B", "Prop", &[("B.mk", "B")])]);
    reject_at(b, "A")
}

fn mutual_param_mismatch() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    b.ind(
        &[],
        1,
        &[
            ("A", "(-> Type Type)", &[("A.mk", "(pi ((α Type)) (A α))")]),
            ("B", "(-> Prop Type)", &[("B.mk", "(pi ((α Prop)) (B α))")]),
        ],
    );
    reject_at(b, "A")
}

/// Recursor shapes written out by hand from Lean's conventions, compared
/// through the EXPECTED section.
fn recursor_shapes() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    b.ind(
        &[],
        0,
        &[
            (
                "Even",
                "(-> Nat Prop)",
                &[("Even.zero", "(Even 0)"), ("Even.succ", "(pi ((n Nat)) (-> (Odd n) (Even (Nat.succ n))))")],
            ),
            ("Odd", "(-> Nat Prop)", &[("Odd.succ", "(pi ((n Nat)) (-> (Even n) (Odd (Nat.succ n))))")]),
        ],
    );
    b.ind(
        &["u"],
        1,
        &[(
            "Vec",
            "(pi ((α (Sort u+1))) (-> Nat (Sort u+1)))",
            &[
                ("Vec.nil", "(pi ((α (Sort u+1))) (Vec.{u} α 0))"),
                ("Vec.cons", "(pi ((α (Sort u+1)) (n Nat)) (-> α (Vec.{u} α n) (Vec.{u} α (Nat.succ n))))"),
            ],
        )],
    );
    b.start_expected();
    let eq_motive = "(motive (pi ((b α)) (-> (Eq.{u} α a b) (Sort w))))";
    let eq_minor = "(refl (motive a (Eq.refl.{u} α a)))";
    b.xrec(
        "Eq.rec",
        &["w", "u"],
        &format!("(pi ((α (Sort u)) (a α) {eq_motive} {eq_minor} (b α) (t (Eq.{{u}} α a b))) (motive b t))"),
        &["Eq"],
        [2, 1, 1, 1],
        true,
        &[("Eq.refl", 0, &format!("(fun ((α (Sort u)) (a α) {eq_motive} {eq_minor}) refl)"))],
    );
    let motives = "(m1 (pi ((a Nat)) (-> (Even a) Prop))) (m2 (pi ((a Nat)) (-> (Odd a) Prop)))";
    let minors = "(z (m1 0 Even.zero)) \
        (s (pi ((n Nat) (h (Odd n))) (-> (m2 n h) (m1 (Nat.succ n) (Even.succ n h))))) \
        (o (pi ((n Nat) (h (Even n))) (-> (m1 n h) (m2 (Nat.succ n) (Odd.succ n h)))))";
    let even_rules: &[(&str, usize, &str)] = &[
        ("Even.zero", 0, &format!("(fun ({motives} {minors}) z)")),
        ("Even.succ", 2, &format!("(fun ({motives} {minors} (n Nat) (h (Odd n))) (s n h (Odd.rec m1 m2 z s o n h)))")),
    ];
    b.xrec(
        "Even.rec",
        &[],
        &format!("(pi ({motives} {minors} (a Nat) (t (Even a))) (m1 a t))"),
        &["Even", "Odd"],
        [0, 1, 2, 3],
        false,
        even_rules,
    );
    b.xrec(
        "Odd.rec",
        &[],
        &format!("(pi ({motives} {minors} (a Nat) (t (Odd a))) (m2 a t))"),
        &["Even", "Odd"],
        [0, 1, 2, 3],
        false,
        &[(
            "Odd.succ",
            2,
            &format!("(fun ({motives} {minors} (n Nat) (h (Even n))) (o n h (Even.rec m1 m2 z s o n h)))"),
        )],
    );
    let vec_pre = "(α (Sort u+1)) (motive (pi ((a Nat)) (-> (Vec.{u} α a) (Sort w)))) (nil (motive 0 (Vec.nil.{u} α))) \
        (cons (pi ((n Nat) (x α) (v (Vec.{u} α n))) (-> (motive n v) (motive (Nat.succ n) (Vec.cons.{u} α n x v)))))";
    b.xrec(
        "Vec.rec",
        &["w", "u"],
        &format!("(pi ({vec_pre} (a Nat) (t (Vec.{{u}} α a))) (motive a t))"),
        &["Vec"],
        [1, 1, 1, 2],
        false,
        &[
            ("Vec.nil", 0, &format!("(fun ({vec_pre}) nil)")),
            (
                "Vec.cons",
                3,
                &format!("(fun ({vec_pre} (n Nat) (x α) (v (Vec.{{u}} α n))) (cons n x v (Vec.rec.{{w,u}} α motive nil cons n v)))"),
            ),
        ],
    );
    b.raw("# expect-mismatches: 0");
    accept(b)
}

// ------------------------------------------------------------ Nat acceleration (DESIGN.md §9a)

fn bool_ind(b: &mut Builder) {
    b.ind(&[], 0, &[("Bool", "Type", &[("Bool.false", "Bool"), ("Bool.true", "Bool")])]);
}

/// The sixteen accelerated operations, in an order where dependencies come first.
const NAT_OPS: [&str; 16] = [
    "add",
    "pred",
    "sub",
    "mul",
    "pow",
    "beq",
    "ble",
    "mod",
    "div",
    "gcd",
    "log2",
    "land",
    "lor",
    "xor",
    "shiftLeft",
    "shiftRight",
];

/// The reference definition of `Nat.<op>` (DESIGN.md §9a): (type, body).
fn nat_ref(op: &str) -> (&'static str, String) {
    const NN: &str = "(-> Nat Nat)";
    const NNN: &str = "(-> Nat Nat Nat)";
    const NNB: &str = "(-> Nat Nat Bool)";
    let rec = |m: &str, rest: &str| format!("(Nat.rec.{{1}} (fun ((_ Nat)) {m}) {rest})");
    let ite = |c: &str, a: &str, e: &str| format!("(Bool.rec.{{1}} (fun ((_ Bool)) Nat) {e} {a} {c})");
    // `fun n m => Nat.rec (fun _ => Nat) z s m`
    let bin = |z_s: &str| format!("(fun ((n Nat) (m Nat)) {})", rec("Nat", &format!("{z_s} m")));
    let cmp = |zero: &str| {
        let step = format!(
            "(fun ((_ Nat) (ih (-> Nat Bool)) (m Nat)) {})",
            rec("Bool", "Bool.false (fun ((m2 Nat) (_ Bool)) (ih m2)) m")
        );
        format!("(fun ((n Nat) (m Nat)) {})", rec("(-> Nat Bool)", &format!("{zero} {step} n m")))
    };
    let bitwise = |bit: &str| {
        let step = format!(
            "(fun ((_ Nat) (r {NNN}) (x Nat) (y Nat)) (Nat.add (Nat.mul TWO (r (Nat.div x TWO) (Nat.div y TWO))) {bit}))"
        );
        let body = rec(NNN, &format!("(fun ((_ Nat) (_ Nat)) Nat.zero) {step} (Nat.add n m) n m"));
        format!("(fun ((n Nat) (m Nat)) {body})")
    };
    let (a, b) = ("(Nat.mod x TWO)", "(Nat.mod y TWO)");
    let (ty, body) = match op {
        "add" => (NNN, bin("n (fun ((_ Nat) (ih Nat)) (Nat.succ ih))")),
        "pred" => (NN, format!("(fun ((n Nat)) {})", rec("Nat", "Nat.zero (fun ((k Nat) (_ Nat)) k) n"))),
        "sub" => (NNN, bin("n (fun ((_ Nat) (ih Nat)) (Nat.pred ih))")),
        "mul" => (NNN, bin("Nat.zero (fun ((_ Nat) (ih Nat)) (Nat.add ih n))")),
        "pow" => (NNN, bin("(Nat.succ Nat.zero) (fun ((_ Nat) (ih Nat)) (Nat.mul ih n))")),
        "beq" => {
            (NNB, cmp(&format!("(fun ((m Nat)) {})", rec("Bool", "Bool.true (fun ((_ Nat) (_ Bool)) Bool.false) m"))))
        }
        "ble" => (NNB, cmp("(fun ((_ Nat)) Bool.true)")),
        "mod" => (
            NNN,
            format!(
                "(fun ((n Nat) (m Nat)) {})",
                rec("Nat", &format!("n (fun ((_ Nat) (r Nat)) {}) n", ite("(Nat.ble m r)", "(Nat.sub r m)", "r")))
            ),
        ),
        "div" => {
            let step = ite("(Nat.ble (Nat.mul (Nat.succ q) m) n)", "(Nat.succ q)", "q");
            let lp = rec("Nat", &format!("Nat.zero (fun ((_ Nat) (q Nat)) {step}) n"));
            (NNN, format!("(fun ((n Nat) (m Nat)) {})", ite("(Nat.beq m Nat.zero)", "Nat.zero", &lp)))
        }
        "gcd" => {
            let step = ite("(Nat.beq x Nat.zero)", "y", "(g (Nat.mod y x) x)");
            let body =
                rec(NNN, &format!("(fun ((_ Nat) (y Nat)) y) (fun ((_ Nat) (g {NNN}) (x Nat) (y Nat)) {step}) n n m"));
            (NNN, format!("(fun ((n Nat) (m Nat)) {body})"))
        }
        "log2" => {
            let step = ite("(Nat.ble TWO x)", "(Nat.succ (l (Nat.div x TWO)))", "Nat.zero");
            let body = rec(NN, &format!("(fun ((_ Nat)) Nat.zero) (fun ((_ Nat) (l {NN}) (x Nat)) {step}) n n"));
            (NN, format!("(fun ((n Nat)) {body})"))
        }
        "land" => (NNN, bitwise(&format!("(Nat.mul {a} {b})"))),
        "lor" => (NNN, bitwise(&format!("(Nat.sub (Nat.add {a} {b}) (Nat.mul {a} {b}))"))),
        "xor" => (NNN, bitwise(&format!("(Nat.mod (Nat.add {a} {b}) TWO)"))),
        "shiftLeft" => (NNN, "(fun ((n Nat) (m Nat)) (Nat.mul n (Nat.pow TWO m)))".into()),
        "shiftRight" => (NNN, "(fun ((n Nat) (m Nat)) (Nat.div n (Nat.pow TWO m)))".into()),
        _ => unreachable!("{op}"),
    };
    (ty, body.replace("TWO", "(Nat.succ (Nat.succ Nat.zero))"))
}

/// `Nat`, `Bool`, `Eq` and the reference operations; `custom` overrides
/// the body of some of them.
fn nat_ops_with(b: &mut Builder, custom: &[(&str, &str)]) {
    nat(b);
    bool_ind(b);
    eq(b);
    for op in NAT_OPS {
        let (ty, body) = nat_ref(op);
        let body = custom.iter().find(|c| c.0 == op).map_or(body, |c| c.1.to_string());
        b.def(&format!("Nat.{op}"), &[], ty, &body);
    }
}

fn nat_ops(b: &mut Builder) {
    nat_ops_with(b, &[]);
}

/// `name : lhs = rhs := rfl`, at `Nat` or (for `beq`/`ble`) `Bool`.
fn fact(b: &mut Builder, name: &str, lhs: &str, rhs: &str) {
    let ty = if lhs.starts_with("(Nat.beq") || lhs.starts_with("(Nat.ble") { "Bool" } else { "Nat" };
    b.thm(name, &[], &format!("(Eq.{{1}} {ty} {lhs} {rhs})"), &format!("(Eq.refl.{{1}} {ty} {rhs})"));
}

fn big(s: &str) -> num_bigint::BigUint {
    s.parse().unwrap()
}

/// Facts on big numbers for every operation, by evaluation.
fn nat_accel_big() -> String {
    let mut b = Builder::new();
    nat_ops(&mut b);
    let p64 = big("18446744073709551616");
    let t30 = big("1000000000000000000000000000000");
    let (p, t) = (p64.to_string(), t30.to_string());
    let pm = (&p64 - 1u32).to_string();
    let facts: Vec<(String, String)> = vec![
        (format!("(Nat.add {p} {t})"), (&p64 + &t30).to_string()),
        (format!("(Nat.add Nat.zero {p})"), p.clone()),
        (format!("(Nat.pred {p})"), pm.clone()),
        ("(Nat.pred Nat.zero)".into(), "0".into()),
        (format!("(Nat.sub {t} {p})"), (&t30 - &p64).to_string()),
        (format!("(Nat.sub {p} {t})"), "0".into()),
        (format!("(Nat.mul {p} {t})"), (&p64 * &t30).to_string()),
        ("(Nat.pow 2 64)".into(), p.clone()),
        ("(Nat.pow 10 30)".into(), t.clone()),
        (format!("(Nat.pow {p} 3)"), p64.pow(3).to_string()),
        ("(Nat.pow 1 16777216)".into(), "1".into()),
        (format!("(Nat.beq {t} {t})"), "Bool.true".into()),
        (format!("(Nat.beq {p} {pm})"), "Bool.false".into()),
        (format!("(Nat.ble {p} {t})"), "Bool.true".into()),
        (format!("(Nat.ble {t} {p})"), "Bool.false".into()),
        (format!("(Nat.ble (Nat.pow 2 63) {pm})"), "Bool.true".into()),
        (format!("(Nat.mod {t} {pm})"), (&t30 % (&p64 - 1u32)).to_string()),
        (format!("(Nat.mod {p} 0)"), p.clone()),
        (format!("(Nat.mod 0 {p})"), "0".into()),
        (format!("(Nat.div {t} 7)"), (&t30 / 7u32).to_string()),
        (format!("(Nat.div {p} Nat.zero)"), "0".into()),
        (format!("(Nat.gcd (Nat.mul {p} 243) {t})"), "1073741824".into()),
        ("(Nat.gcd 0 0)".into(), "0".into()),
        (format!("(Nat.gcd {p} 0)"), p.clone()),
        (format!("(Nat.gcd 0 {t})"), t.clone()),
        (format!("(Nat.log2 {p})"), "64".into()),
        (format!("(Nat.log2 {t})"), "99".into()),
        ("(Nat.log2 0)".into(), "0".into()),
        (format!("(Nat.land {pm} {t})"), (&t30 & (&p64 - 1u32)).to_string()),
        (format!("(Nat.lor {p} {t})"), (&t30 | &p64).to_string()),
        (format!("(Nat.xor {t} {t})"), "0".into()),
        (format!("(Nat.xor {pm} {t})"), (&t30 ^ (&p64 - 1u32)).to_string()),
        ("(Nat.shiftLeft 1 64)".into(), p.clone()),
        (format!("(Nat.shiftLeft {t} 100)"), (&t30 << 100u32).to_string()),
        (format!("(Nat.shiftRight {t} 64)"), (&t30 >> 64u32).to_string()),
        (format!("(Nat.shiftRight 5 {t})"), "0".into()),
        // `Nat.succ` of a numeral, and arguments that are themselves accelerated.
        (format!("(Nat.succ (Nat.mul {p} {p}))"), (&p64 * &p64 + 1u32).to_string()),
        (format!("(Nat.mul (Nat.add {p} 1) (Nat.sub {t} Nat.zero))"), ((&p64 + 1u32) * &t30).to_string()),
    ];
    for (i, (l, r)) in facts.iter().enumerate() {
        fact(&mut b, &format!("big{i}"), l, r);
    }
    accept(b)
}

/// A minimized mutant of `nat_accel_big` from difftest's case-mutation
/// suite: its `Nat.div` step tests `Nat.ble (Nat.succ m) n` instead of
/// `Nat.ble (Nat.mul (Nat.succ q) m) n`, so it is not accelerated and
/// `Nat.div 10^30 7` unfolds a `Nat.rec` over 10^30, adding cache entries at
/// every step. The memory budget stops it after a few seconds; before, the
/// caches grew for the whole work budget (6 GB, 100 s).
fn nat_unfold_memory() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    bool_ind(&mut b);
    eq(&mut b);
    for op in ["beq", "ble"] {
        let (ty, body) = nat_ref(op);
        b.def(&format!("Nat.{op}"), &[], ty, &body);
    }
    let step = "(Bool.rec.{1} (fun ((_ Bool)) Nat) q (Nat.succ q) (Nat.ble (Nat.succ m) n))";
    let lp = format!("(Nat.rec.{{1}} (fun ((_ Nat)) Nat) Nat.zero (fun ((_ Nat) (q Nat)) {step}) n)");
    let ite = format!("(Bool.rec.{{1}} (fun ((_ Bool)) Nat) {lp} Nat.zero (Nat.beq m Nat.zero))");
    b.def("Nat.div", &[], "(-> Nat Nat Nat)", &format!("(fun ((n Nat) (m Nat)) {ite})"));
    let t30 = big("1000000000000000000000000000000");
    fact(&mut b, "big", &format!("(Nat.div {t30} 7)"), &(&t30 / 7u32).to_string());
    resource_at(b, "big")
}

/// On small inputs every operation agrees with an unaccelerated copy of
/// its reference body (same body, another name).
fn nat_accel_matches_unfolding() -> String {
    let mut b = Builder::new();
    nat_ops(&mut b);
    for op in NAT_OPS {
        let (ty, body) = nat_ref(op);
        b.def(&format!("slow.{op}"), &[], ty, &body);
    }
    // Small first arguments: the unary `slow.mod` re-reduces its loop
    // variable at every step that does not subtract (exponential in `x`).
    let pairs = [(0, 0), (0, 3), (5, 0), (1, 1), (7, 2), (12, 5), (11, 4), (6, 6), (10, 3), (9, 13)];
    for op in NAT_OPS {
        let ty = if op == "beq" || op == "ble" { "Bool" } else { "Nat" };
        for (i, (x, y)) in pairs.iter().enumerate() {
            let y = if matches!(op, "pow" | "shiftLeft" | "shiftRight") { y % 5 } else { *y };
            let args = if nat_ref(op).0 == "(-> Nat Nat)" { format!("{x}") } else { format!("{x} {y}") };
            let (fast, slow) = (format!("(Nat.{op} {args})"), format!("(slow.{op} {args})"));
            b.thm(
                &format!("same.{op}.{i}"),
                &[],
                &format!("(Eq.{{1}} {ty} {fast} {slow})"),
                &format!("(Eq.refl.{{1}} {ty} {fast})"),
            );
        }
    }
    accept(b)
}

/// Arguments that are not numerals (a variable, an axiom) fall back to
/// unfolding; a deep chain stays cheap.
fn nat_accel_symbolic() -> String {
    let mut b = Builder::new();
    nat_ops(&mut b);
    b.ax("c", &[], "Nat");
    fact(&mut b, "add_two", "(Nat.add c 2)", "(Nat.succ (Nat.succ c))");
    b.thm(
        "add_two_var",
        &[],
        "(pi ((n Nat)) (Eq.{1} Nat (Nat.add n 2) (Nat.succ (Nat.succ n))))",
        "(fun ((n Nat)) (Eq.refl.{1} Nat (Nat.succ (Nat.succ n))))",
    );
    let (mut chain, mut succs) = ("c".to_string(), "c".to_string());
    for _ in 0..60 {
        chain = format!("(Nat.add {chain} 1)");
        succs = format!("(Nat.succ {succs})");
    }
    fact(&mut b, "chain", &chain, &succs);
    accept(b)
}

/// A user's `Nat.add` that is not the reference body is not accelerated:
/// it checks by unfolding (here it recurses on its first argument, so
/// `0 + n = n` holds by computation).
fn nat_accel_user_add() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    b.def(
        "Nat.add",
        &[],
        "(-> Nat Nat Nat)",
        "(fun ((n Nat) (m Nat)) (Nat.rec.{1} (fun ((_ Nat)) Nat) m (fun ((_ Nat) (ih Nat)) (Nat.succ ih)) n))",
    );
    b.thm("zero_add", &[], "(pi ((n Nat)) (Eq.{1} Nat (Nat.add 0 n) n))", "(fun ((n Nat)) (Eq.refl.{1} Nat n))");
    fact(&mut b, "small", "(Nat.add 300 200)", "500");
    // A reference-bodied `Nat.mul` over it is not accelerated either.
    b.def("Nat.mul", &[], "(-> Nat Nat Nat)", &nat_ref("mul").1);
    fact(&mut b, "mul_small", "(Nat.mul 30 20)", "600");
    accept(b)
}

/// A `Nat.add` that is not addition: the name alone must not make
/// `2 + 3` evaluate to 5.
fn nat_accel_fake_add() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    b.def("Nat.add", &[], "(-> Nat Nat Nat)", "(fun ((n Nat) (m Nat)) n)");
    fact(&mut b, "fake", "(Nat.add 2 3)", "2");
    fact(&mut b, "real", "(Nat.add 2 3)", "5");
    reject_at(b, "real")
}

/// The reference body as an opaque constant: not unfolded, not evaluated.
fn nat_accel_opaque_add() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    b.opq("Nat.add", &[], "(-> Nat Nat Nat)", &nat_ref("add").1);
    fact(&mut b, "two_add_three", "(Nat.add 2 3)", "5");
    reject_at(b, "two_add_three")
}

/// `Nat.ble` is not the reference body (it is always true), so `Nat.div`,
/// although it has the reference body, is not accelerated: with this
/// `ble`, `7 / 2` unfolds to 7.
fn nat_accel_dep_not_reference() -> String {
    let mut b = Builder::new();
    nat_ops_with(&mut b, &[("ble", "(fun ((n Nat) (m Nat)) Bool.true)")]);
    fact(&mut b, "div_unfolds", "(Nat.div 7 2)", "7");
    fact(&mut b, "div_not_evaluated", "(Nat.div 7 2)", "3");
    reject_at(b, "div_not_evaluated")
}

/// `Bool` with its constructors swapped: the reference bodies compute
/// something else (`7 % 3` unfolds to 7), so nothing that uses `Bool` is
/// accelerated.
fn nat_accel_bool_swapped() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    b.ind(&[], 0, &[("Bool", "Type", &[("Bool.true", "Bool"), ("Bool.false", "Bool")])]);
    eq(&mut b);
    for op in ["add", "pred", "sub", "ble", "mod"] {
        let (ty, body) = nat_ref(op);
        b.def(&format!("Nat.{op}"), &[], ty, &body);
    }
    fact(&mut b, "big_sub", "(Nat.sub 1000000000000000000000000000000 1)", "999999999999999999999999999999");
    fact(&mut b, "mod_unfolds", "(Nat.mod 7 3)", "7");
    fact(&mut b, "mod_not_evaluated", "(Nat.mod 7 3)", "1");
    reject_at(b, "mod_not_evaluated")
}

/// A wrong fact on big numbers, one per operation.
fn nat_wrong(op: usize) -> String {
    let mut b = Builder::new();
    nat_ops(&mut b);
    let (p, t) = ("18446744073709551616", "1000000000000000000000000000000");
    let (lhs, rhs): (String, String) = match NAT_OPS[op] {
        "add" => (format!("(Nat.add {p} {t})"), "1000000000018446744073709551615".into()),
        "pred" => (format!("(Nat.pred {p})"), p.into()),
        "sub" => (format!("(Nat.sub {p} {t})"), "1".into()),
        "mul" => (format!("(Nat.mul {p} {p})"), "340282366920938463463374607431768211457".into()),
        "pow" => ("(Nat.pow 2 64)".into(), "18446744073709551615".into()),
        "beq" => (format!("(Nat.beq {t} 999999999999999999999999999999)"), "Bool.true".into()),
        "ble" => (format!("(Nat.ble {t} {p})"), "Bool.true".into()),
        "mod" => (format!("(Nat.mod {t} 7)"), "0".into()),
        "div" => (format!("(Nat.div {t} {p})"), "54210".into()),
        "gcd" => (format!("(Nat.gcd {p} {t})"), "1".into()),
        "log2" => (format!("(Nat.log2 {p})"), "63".into()),
        "land" => (format!("(Nat.land {p} {t})"), "1".into()),
        "lor" => (format!("(Nat.lor {p} 1)"), p.into()),
        "xor" => (format!("(Nat.xor {t} {t})"), t.into()),
        "shiftLeft" => ("(Nat.shiftLeft 1 64)".into(), "18446744073709551617".into()),
        _ => (format!("(Nat.shiftRight {t} 64)"), "54210108624275222".into()),
    };
    fact(&mut b, "wrong", &lhs, &rhs);
    reject_at(b, "wrong")
}

macro_rules! nat_wrong_cases {
    ($($f:ident $i:literal),*) => { $(fn $f() -> String { nat_wrong($i) })* };
}
nat_wrong_cases!(
    wrong_add 0, wrong_pred 1, wrong_sub 2, wrong_mul 3, wrong_pow 4, wrong_beq 5, wrong_ble 6, wrong_mod 7,
    wrong_div 8, wrong_gcd 9, wrong_log2 10, wrong_land 11, wrong_lor 12, wrong_xor 13, wrong_shl 14, wrong_shr 15
);

// ------------------------------------------------------------ reducibility hints

/// `ap f a b := f a b`, an abbreviation of height 1 that reaches `Nat.land`
/// only through its argument (as `HAnd.hAnd` does through an instance).
fn ap2(b: &mut Builder) {
    b.def_hint(
        "ap2",
        &[],
        "(-> (-> Nat Nat Nat) Nat Nat Nat)",
        "(fun ((f (-> Nat Nat Nat)) (x Nat) (y Nat)) (f x y))",
        "A",
    );
}

/// Abbreviations are unfolded before regular definitions of greater height.
/// Unfolding `Nat.land x c` first, with `x` a variable, would follow its
/// `x + c`-step loop one bit at a time; unfolding `ap2` first exposes
/// `Nat.land` on both sides, whose arguments agree.
fn hint_abbrev_first() -> String {
    let mut b = Builder::new();
    nat_ops(&mut b);
    ap2(&mut b);
    b.def("idn", &[], "(-> Nat Nat)", "(fun ((n Nat)) n)");
    let c = "18446744073709547520";
    b.thm(
        "land_mask",
        &[],
        &format!("(pi ((x Nat)) (Eq.{{1}} Nat (ap2 Nat.land (idn x) {c}) (Nat.land x {c})))"),
        &format!("(fun ((x Nat)) (Eq.refl.{{1}} Nat (Nat.land x {c})))"),
    );
    accept(b)
}

/// Unfolding an abbreviation first must not make different terms equal.
fn hint_abbrev_wrong() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    ap2(&mut b);
    b.ax("f", &[], "(-> Nat Nat Nat)");
    b.ax("g", &[], "(-> Nat Nat Nat)");
    b.thm("ap2_f", &[], "(pi ((x Nat)) (Eq.{1} Nat (ap2 f x 1) (f x 1)))", "(fun ((x Nat)) (Eq.refl.{1} Nat (f x 1)))");
    b.thm("ap2_g", &[], "(pi ((x Nat)) (Eq.{1} Nat (ap2 f x 1) (g x 1)))", "(fun ((x Nat)) (Eq.refl.{1} Nat (g x 1)))");
    reject_at(b, "ap2_g")
}

/// An opaque-hinted definition is still a definition: it unfolds (last),
/// unlike an `OPQ` constant.
fn hint_opaque_unfolds() -> String {
    let mut b = Builder::new();
    nat(&mut b);
    eq(&mut b);
    b.def_hint("five", &[], "Nat", "5", "O");
    b.def_hint("five'", &[], "Nat", "five", "A");
    b.thm("five_eq", &[], "(Eq.{1} Nat five 5)", "(Eq.refl.{1} Nat 5)");
    b.thm("five'_eq", &[], "(Eq.{1} Nat five' five)", "(Eq.refl.{1} Nat 5)");
    b.thm("five_ne", &[], "(Eq.{1} Nat five' 6)", "(Eq.refl.{1} Nat 6)");
    reject_at(b, "five_ne")
}

// ------------------------------------------------------------ evaluation with shared states

/// `s0 = (1, 0)`, `s(k+1) = step s(k)` with `step s = (s.0 + s.1, s.0)`:
/// each state is used twice by the next, through fresh copies made by beta
/// reduction, so evaluating `s60` without caching the weak head normal
/// forms of closed terms takes 2^60 steps.
fn fib_states(b: &mut Builder) {
    nat_ops(b);
    b.ind(&[], 0, &[("P", "Type", &[("P.mk", "(-> Nat Nat P)")])]);
    b.def("step", &[], "(-> P P)", "(fun ((s P)) (P.mk (Nat.add (proj P 0 s) (proj P 1 s)) (proj P 0 s)))");
    b.def("s0", &[], "P", "(P.mk 1 0)");
    for k in 0..60 {
        b.def(&format!("s{}", k + 1), &[], "P", &format!("(step s{k})"));
    }
}

fn whnf_cache_shared_states() -> String {
    let mut b = Builder::new();
    fib_states(&mut b);
    // fib 61 and fib 60.
    fact(&mut b, "fib61", "(proj P 0 s60)", "2504730781961");
    fact(&mut b, "fib60", "(proj P 1 s60)", "1548008755920");
    fact(&mut b, "fib59", "(proj P 1 s59)", "956722026041");
    accept(b)
}

/// A cached result must not make a wrong fact hold.
fn whnf_cache_wrong() -> String {
    let mut b = Builder::new();
    fib_states(&mut b);
    fact(&mut b, "fib61", "(proj P 0 s60)", "2504730781961");
    fact(&mut b, "fib60_wrong", "(proj P 1 s60)", "2504730781961");
    reject_at(b, "fib60_wrong")
}

/// A structure `P` of two `Nat`s with its projection functions, and a
/// `sub` by iterated `pred` (neither is the accelerated `Nat.sub`).
fn shortcut_base(b: &mut Builder) {
    nat(b);
    eq(b);
    b.ind(&[], 0, &[("P", "Type", &[("P.mk", "(-> Nat Nat P)")])]);
    b.def("P.a", &[], "(-> P Nat)", "(fun ((p P)) (proj P 0 p))");
    b.def("P.b", &[], "(-> P Nat)", "(fun ((p P)) (proj P 1 p))");
    b.def(
        "pred",
        &[],
        "(-> Nat Nat)",
        "(fun ((n Nat)) (Nat.rec.{1} (fun ((_ Nat)) Nat) Nat.zero (fun ((k Nat) (_ Nat)) k) n))",
    );
    b.def(
        "sub",
        &[],
        "(-> Nat Nat Nat)",
        "(fun ((n Nat) (m Nat)) (Nat.rec.{1} (fun ((_ Nat)) Nat) n (fun ((_ Nat) (ih Nat)) (pred ih)) m))",
    );
}

/// `(P.mk (p.a - 60000) p.b).b = p.b`: both sides are `P.b _`, and the
/// same-head shortcut compares `P.mk (p.a - 60000) p.b` with `p`, i.e. (by
/// structure eta) `p.a - 60000` with `p.a`, which nests one `pred` per unit
/// and runs out of depth, while unfolding `P.b` decides at once. Running
/// out of resources in the shortcut must fall back to unfolding (the shape
/// of `(s.setNZCV (adc x y c).2).PSTATE.EL = s.PSTATE.EL`).
fn shortcut_depth() -> String {
    let mut b = Builder::new();
    shortcut_base(&mut b);
    b.thm(
        "discarded",
        &[],
        "(pi ((p P)) (Eq.{1} Nat (P.b (P.mk (sub (P.a p) 60000) (P.b p))) (P.b p)))",
        "(fun ((p P)) (Eq.refl.{1} Nat (P.b p)))",
    );
    accept(b)
}

/// The fallback adds no way to accept: here the shortcut is abandoned the
/// same way, and unfolding gives `p.b = p.a`, which is false.
fn shortcut_depth_wrong() -> String {
    let mut b = Builder::new();
    shortcut_base(&mut b);
    b.thm(
        "discarded_wrong",
        &[],
        "(pi ((p P)) (Eq.{1} Nat (P.b (P.mk (sub (P.a p) 60000) (P.b p))) (P.b (P.mk (P.a p) (P.a p)))))",
        "(fun ((p P)) (Eq.refl.{1} Nat (P.b (P.mk (P.a p) (P.a p)))))",
    );
    reject_at(b, "discarded_wrong")
}

/// `tw n x` and `tw' n x` build the same binary tree of depth `n` over an
/// opaque `h` (`tw'` through `h' a b := h a b`). Without a cache of proven
/// equalities, comparing the two visits all `2^n` leaves at small depth.
/// With `distinct`, the leaves are distinct (opaque `l` and `r` record the
/// path to each), so the comparison visits them all even with that cache.
fn shortcut_work_base(b: &mut Builder, distinct: bool) {
    shortcut_base(b);
    b.ax("h", &[], "(-> Nat Nat Nat)");
    b.def("h'", &[], "(-> Nat Nat Nat)", "(fun ((a Nat) (c Nat)) (h a c))");
    if distinct {
        b.ax("l", &[], "(-> Nat Nat)");
        b.ax("r", &[], "(-> Nat Nat)");
    }
    for (n, f) in [("tw", "h"), ("tw'", "h'")] {
        let body = if distinct {
            format!(
                "(fun ((n Nat)) (Nat.rec.{{1}} (fun ((_ Nat)) (-> Nat Nat)) (fun ((x Nat)) x) \
                   (fun ((_ Nat) (ih (-> Nat Nat)) (x Nat)) ({f} (ih (l x)) (ih (r x)))) n))"
            )
        } else {
            format!(
                "(fun ((n Nat) (x Nat)) (Nat.rec.{{1}} (fun ((_ Nat)) Nat) x (fun ((_ Nat) (ih Nat)) ({f} ih ih)) n))"
            )
        };
        b.def(n, &[], "(-> Nat Nat Nat)", &body);
    }
}

/// `(P.mk (tw 64 0) 1).b = (P.mk (tw' 64 0) 1).b`: the shortcut's argument
/// comparison is true, and takes ~3M steps without a cache of proven
/// equalities (with it, ~3k), while unfolding `P.b` gives `1 = 1`.
fn shortcut_work_with(distinct: bool, name: &str, rhs: &str) -> Builder {
    let mut b = Builder::new();
    shortcut_work_base(&mut b, distinct);
    b.thm(
        name,
        &[],
        &format!("(Eq.{{1}} Nat (P.b (P.mk (tw 64 0) 1)) (P.b (P.mk (tw' 64 0) {rhs})))"),
        "(Eq.refl.{1} Nat (P.b (P.mk (tw 64 0) 1)))",
    );
    b
}

fn shortcut_work() -> String {
    accept(shortcut_work_with(false, "discarded", "1"))
}

/// Its false twin: unfolding gives `1 = 2`.
fn shortcut_work_wrong() -> String {
    reject_at(shortcut_work_with(false, "discarded_wrong", "2"), "discarded_wrong")
}

// ------------------------------------------------------------ nested structure updates

/// A structure `P` of seven `Nat`s with its projection functions,
/// `Q x := x.a = x.a`, and `step x n : Q x → Q { x with d := n }`.
fn updates_base(b: &mut Builder) {
    nat(b);
    eq(b);
    b.ind(&[], 0, &[("P", "Type", &[("P.mk", "(-> Nat Nat Nat Nat Nat Nat Nat P)")])]);
    for (i, f) in ["a", "b", "c", "d", "e", "f", "g"].iter().enumerate() {
        b.def(&format!("P.{f}"), &[], "(-> P Nat)", &format!("(fun ((p P)) (proj P {i} p))"));
    }
    b.def("Q", &[], "(-> P Prop)", "(fun ((x P)) (Eq.{1} Nat (P.a x) (P.a x)))");
    b.thm(
        "step",
        &[],
        "(pi ((x P) (n Nat) (h (Q x))) (Q (P.mk (P.a x) (P.b x) (P.c x) n (P.e x) (P.f x) (P.g x))))",
        "(fun ((x P) (n Nat) (h (Q x))) (Eq.refl.{1} Nat (P.a x)))",
    );
}

/// `{ { s with d := 0 } with d := 1 } …` (`n` updates of the term `$s`) as
/// nested constructor applications (`inline`), or with each source bound by
/// a `let` as the elaborator does (`let src := …; P.mk src.a …`). Each
/// update uses its source six times, so the inline form is small as a graph
/// (the file shares it) and exponential as a tree.
fn updates(b: &mut Builder, s: usize, n: usize, inline: bool) -> usize {
    let mk = |x: &str, i: usize| format!("(P.mk (P.a {x}) (P.b {x}) (P.c {x}) {i} (P.e {x}) (P.f {x}) (P.g {x}))");
    (0..n).fold(s, |x, i| {
        if inline { b.term(&mk(&format!("${x}"), i)) } else { b.term(&format!("(let src P ${x} {})", mk("src", i))) }
    })
}

/// `n` nested updates under binders, as in `tactic/tests/elab_gaps.rs`:
/// `chain s h : Q (s updated n times)` by `n` `step`s, and
/// `field s : (s updated n times).d = d` by `rfl`. The declared types use
/// the `let` form and the proofs the inline form (`field` with
/// `inline_field`), so checking compares the two. Each update's terms have
/// the loose variable `s`, so this needs caches of open terms and
/// sharing-preserving substitution and equality to be linear in `n`;
/// without them it is exponential (DESIGN.md §7a).
fn nested_updates_with(n: usize, d: usize, inline_field: bool) -> Builder {
    let mut b = Builder::new();
    updates_base(&mut b);
    // Under `s h`, `s` is `#1`.
    let s = b.bvar(1);
    let lets = updates(&mut b, s, n, false);
    let h = b.bvar(0);
    let proof = (0..n).fold(h, |p, i| {
        let x = updates(&mut b, s, i, true);
        b.term(&format!("(step ${x} {i} ${p})"))
    });
    b.thm("chain", &[], &format!("(pi ((s P) (h (Q s))) (Q ${lets}))"), &format!("(fun ((s P) (h (Q s))) ${proof})"));
    // Under `s`, `s` is `#0`.
    let s = b.bvar(0);
    let (lets, inline) = (updates(&mut b, s, n, false), updates(&mut b, s, n, true));
    let x = if inline_field { inline } else { lets };
    b.thm(
        "field",
        &[],
        &format!("(pi ((s P)) (Eq.{{1}} Nat (P.d ${lets}) {d}))"),
        &format!("(fun ((s P)) (Eq.refl.{{1}} Nat (P.d ${x})))"),
    );
    b
}

/// Few updates, because the main kernel replays the case files and their
/// mutants in difftest, and prints the inline form in its messages as a
/// tree; `nested_updates_are_linear` checks 200.
fn nested_updates() -> String {
    accept(nested_updates_with(7, 6, true))
}

/// Its false twin: the last update sets `d` to 6, not 7.
fn nested_updates_wrong() -> String {
    reject_at(nested_updates_with(7, 7, false), "field")
}

// ------------------------------------------------------------ nested inductive types (DESIGN.md §10)

/// `FEAT nested-inductive`, then `Nat`, `Eq`, `add`, `List`, `Option`,
/// `Prod` and `Vec`.
fn nested_base() -> Builder {
    let mut b = Builder::new();
    b.raw("FEAT nested-inductive");
    nat(&mut b);
    eq(&mut b);
    nat_add(&mut b);
    b.ind(
        &["u"],
        1,
        &[(
            "List",
            "(-> (Sort u+1) (Sort u+1))",
            &[
                ("List.nil", "(pi ((α (Sort u+1))) (List.{u} α))"),
                ("List.cons", "(pi ((α (Sort u+1))) (-> α (List.{u} α) (List.{u} α)))"),
            ],
        )],
    );
    b.ind(
        &["u"],
        1,
        &[(
            "Option",
            "(-> (Sort u+1) (Sort u+1))",
            &[
                ("Option.none", "(pi ((α (Sort u+1))) (Option.{u} α))"),
                ("Option.some", "(pi ((α (Sort u+1))) (-> α (Option.{u} α)))"),
            ],
        )],
    );
    b.ind(
        &["u", "v"],
        2,
        &[(
            "Prod",
            "(pi ((α (Sort u+1)) (β (Sort v+1))) (Sort max(u,v)+1))",
            &[("Prod.mk", "(pi ((α (Sort u+1)) (β (Sort v+1))) (-> α β (Prod.{u,v} α β)))")],
        )],
    );
    b.ind(
        &[],
        1,
        &[(
            "Vec",
            "(pi ((α Type)) (-> Nat Type))",
            &[
                ("Vec.nil", "(pi ((α Type)) (Vec α 0))"),
                ("Vec.cons", "(pi ((α Type) (n Nat)) (-> α (Vec α n) (Vec α (Nat.succ n))))"),
            ],
        )],
    );
    b
}

/// `Tree.node : List Tree → Tree`, with `size` (by `Tree.rec`) and
/// `sizeL` (by the auxiliary recursor `Tree.rec_1`).
fn nested_tree_base() -> Builder {
    let mut b = nested_base();
    b.ind(&[], 0, &[("Tree", "Type", &[("Tree.node", "(-> (List.{0} Tree) Tree)")])]);
    let ms = "(fun ((_ Tree)) Nat) (fun ((_ (List.{0} Tree))) Nat) \
        (fun ((c (List.{0} Tree)) (ih Nat)) (Nat.succ ih)) 0 \
        (fun ((h Tree) (t (List.{0} Tree)) (i Nat) (j Nat)) (add i j))";
    b.def("size", &[], "(-> Tree Nat)", &format!("(fun ((x Tree)) (Tree.rec.{{1}} {ms} x))"));
    b.def(
        "sizeL",
        &[],
        "(-> (List.{0} Tree) Nat)",
        &format!("(fun ((x (List.{{0}} Tree))) (Tree.rec_1.{{1}} {ms} x))"),
    );
    b.def("leaf", &[], "Tree", "(Tree.node (List.nil.{0} Tree))");
    b
}

const TREE_TWO: &str = "(Tree.node (List.cons.{0} Tree leaf (List.cons.{0} Tree leaf (List.nil.{0} Tree))))";

/// The parameters, motives and minor premises of `Tree.rec` and
/// `Tree.rec_1`, as Lean 4 states them (universe `w`).
const TREE_PRE: &str = "(m1 (-> Tree (Sort w))) (m2 (-> (List.{0} Tree) (Sort w))) \
    (node (pi ((a (List.{0} Tree))) (-> (m2 a) (m1 (Tree.node a))))) \
    (nil (m2 (List.nil.{0} Tree))) \
    (cons (pi ((h Tree) (t (List.{0} Tree))) (-> (m1 h) (m2 t) (m2 (List.cons.{0} Tree h t)))))";

/// Iota through `Tree.rec` and `Tree.rec_1`, on constructors and on
/// variables, and the exact recursor shapes (compared through EXPECTED).
fn nested_tree() -> String {
    let mut b = nested_tree_base();
    fact(&mut b, "size_leaf", "(size leaf)", "1");
    fact(&mut b, "size_two", &format!("(size {TREE_TWO})"), "3");
    b.thm(
        "size_node",
        &[],
        "(pi ((l (List.{0} Tree))) (Eq.{1} Nat (size (Tree.node l)) (Nat.succ (sizeL l))))",
        "(fun ((l (List.{0} Tree))) (Eq.refl.{1} Nat (Nat.succ (sizeL l))))",
    );
    b.thm(
        "sizeL_cons",
        &[],
        "(pi ((a Tree) (l (List.{0} Tree))) (Eq.{1} Nat (sizeL (List.cons.{0} Tree a l)) (add (size a) (sizeL l))))",
        "(fun ((a Tree) (l (List.{0} Tree))) (Eq.refl.{1} Nat (add (size a) (sizeL l))))",
    );
    // The recursor's type, as a user would state it.
    b.def("rec1", &["w"], &format!("(pi ({TREE_PRE} (x (List.{{0}} Tree))) (m2 x))"), "Tree.rec_1.{w}");
    b.start_expected();
    b.xind("Tree", &[], "Type", 0, 0, &["Tree"], &["Tree.node"], [true, false, false]);
    let all = "m1 m2 node nil cons";
    b.xrec(
        "Tree.rec",
        &["w"],
        &format!("(pi ({TREE_PRE} (x Tree)) (m1 x))"),
        &["Tree"],
        [0, 0, 2, 3],
        false,
        &[("Tree.node", 1, &format!("(fun ({TREE_PRE} (a (List.{{0}} Tree))) (node a (Tree.rec_1.{{w}} {all} a)))"))],
    );
    b.xrec_induct(
        "Tree.rec_1",
        &["w"],
        &format!("(pi ({TREE_PRE} (x (List.{{0}} Tree))) (m2 x))"),
        &["Tree"],
        "List",
        [0, 0, 2, 3],
        false,
        &[
            ("List.nil", 0, &format!("(fun ({TREE_PRE}) nil)")),
            (
                "List.cons",
                2,
                &format!(
                    "(fun ({TREE_PRE} (h Tree) (t (List.{{0}} Tree))) \
                       (cons h t (Tree.rec.{{w}} {all} h) (Tree.rec_1.{{w}} {all} t)))"
                ),
            ),
        ],
    );
    b.raw("# expect-mismatches: 0");
    accept(b)
}

/// A wrong computation through `Tree.rec_1`.
fn nested_tree_wrong() -> String {
    let mut b = nested_tree_base();
    fact(&mut b, "size_two", &format!("(size {TREE_TWO})"), "2");
    reject_at(b, "size_two")
}

/// A tampered recursor type: the minor premise for `List.cons` without
/// the inductive hypothesis of the head.
fn nested_rec_type_tampered() -> String {
    let mut b = nested_tree_base();
    let pre = TREE_PRE.replace("(-> (m1 h) (m2 t)", "(-> (m2 t)");
    b.def("rec1", &["w"], &format!("(pi ({pre} (x (List.{{0}} Tree))) (m2 x))"), "Tree.rec_1.{w}");
    reject_at(b, "rec1")
}

/// A tampered iota rule: `sizeL (a :: l)` computed as if the rule for
/// `List.cons` dropped the head.
fn nested_rule_tampered() -> String {
    let mut b = nested_tree_base();
    b.thm(
        "sizeL_cons",
        &[],
        "(pi ((a Tree) (l (List.{0} Tree))) (Eq.{1} Nat (sizeL (List.cons.{0} Tree a l)) (sizeL l)))",
        "(fun ((a Tree) (l (List.{0} Tree))) (Eq.refl.{1} Nat (sizeL l)))",
    );
    reject_at(b, "sizeL_cons")
}

/// The EXPECTED section claims a different recursor type and a different
/// rule: two expected-mismatches, not a verdict.
fn nested_expected_tampered() -> String {
    let mut b = nested_tree_base();
    b.start_expected();
    let pre = TREE_PRE.replace("(-> (m1 h) (m2 t)", "(-> (m2 t)");
    let all = "m1 m2 node nil cons";
    b.xrec(
        "Tree.rec",
        &["w"],
        &format!("(pi ({pre} (x Tree)) (m1 x))"),
        &["Tree"],
        [0, 0, 2, 3],
        false,
        &[("Tree.node", 1, &format!("(fun ({pre} (a (List.{{0}} Tree))) (node a (Tree.rec_1.{{w}} {all} a)))"))],
    );
    b.xrec_induct(
        "Tree.rec_1",
        &["w"],
        &format!("(pi ({TREE_PRE} (x (List.{{0}} Tree))) (m2 x))"),
        &["Tree"],
        "List",
        [0, 0, 2, 3],
        false,
        &[
            ("List.nil", 0, &format!("(fun ({TREE_PRE}) nil)")),
            (
                "List.cons",
                2,
                &format!("(fun ({TREE_PRE} (h Tree) (t (List.{{0}} Tree))) (cons h t (Tree.rec_1.{{w}} {all} t) (Tree.rec_1.{{w}} {all} t)))"),
            ),
        ],
    );
    b.raw("# expect-mismatches: 2");
    accept(b)
}

/// One auxiliary type, so there is no `Tree.rec_2`.
fn nested_aux_count_extra() -> String {
    let mut b = nested_tree_base();
    b.def("bad", &[], "(-> Tree Nat)", "(fun ((x Tree)) (Tree.rec_2.{1} (fun ((_ Tree)) Nat) x))");
    reject_at(b, "bad")
}

/// `Tree.rec` takes one motive per type of the auxiliary block (two), not
/// one per user type.
fn nested_aux_count_missing() -> String {
    let mut b = nested_tree_base();
    b.def(
        "bad",
        &[],
        "(-> Tree Nat)",
        "(fun ((x Tree)) (Tree.rec.{1} (fun ((_ Tree)) Nat) (fun ((c (List.{0} Tree))) 1) x))",
    );
    reject_at(b, "bad")
}

/// `Option (Prod R R)`: `R.rec_1` (for `Option (Prod R R)`) and `R.rec_2`
/// (for `Prod R R`, created while copying `Option.some`). `R.rec_2` on a
/// variable reduces by structure eta, keyed on `Prod`.
fn nested_option_prod() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("R", "Type", &[("R.leaf", "(-> Nat R)"), ("R.node", "(-> (Option.{0} (Prod.{0,0} R R)) R)")])]);
    let ms = "(fun ((_ R)) Nat) (fun ((_ (Option.{0} (Prod.{0,0} R R)))) Nat) (fun ((_ (Prod.{0,0} R R))) Nat) \
        (fun ((n Nat)) 1) (fun ((o (Option.{0} (Prod.{0,0} R R))) (ih Nat)) ih) 0 \
        (fun ((p (Prod.{0,0} R R)) (ih Nat)) ih) (fun ((a R) (c R) (i Nat) (j Nat)) (add i j))";
    b.def("leaves", &[], "(-> R Nat)", &format!("(fun ((x R)) (R.rec.{{1}} {ms} x))"));
    b.def(
        "leavesP",
        &[],
        "(-> (Prod.{0,0} R R) Nat)",
        &format!("(fun ((x (Prod.{{0,0}} R R))) (R.rec_2.{{1}} {ms} x))"),
    );
    b.def(
        "leavesO",
        &[],
        "(-> (Option.{0} (Prod.{0,0} R R)) Nat)",
        &format!("(fun ((x (Option.{{0}} (Prod.{{0,0}} R R)))) (R.rec_1.{{1}} {ms} x))"),
    );
    fact(
        &mut b,
        "leaves_two",
        "(leaves (R.node (Option.some.{0} (Prod.{0,0} R R) (Prod.mk.{0,0} R R (R.leaf 0) (R.node (Option.none.{0} (Prod.{0,0} R R)))))))",
        "1",
    );
    b.thm(
        "leaves_eta",
        &[],
        "(pi ((p (Prod.{0,0} R R))) (Eq.{1} Nat (leavesP p) (add (leaves (proj Prod 0 p)) (leaves (proj Prod 1 p)))))",
        "(fun ((p (Prod.{0,0} R R))) (Eq.refl.{1} Nat (leavesP p)))",
    );
    b.thm("leaves_none", &[], "(Eq.{1} Nat (leavesO (Option.none.{0} (Prod.{0,0} R R))) 0)", "(Eq.refl.{1} Nat 0)");
    b.start_expected();
    b.xind("R", &[], "Type", 0, 0, &["R"], &["R.leaf", "R.node"], [true, false, false]);
    let pre = "(m1 (-> R (Sort w))) (m2 (-> (Option.{0} (Prod.{0,0} R R)) (Sort w))) (m3 (-> (Prod.{0,0} R R) (Sort w))) \
        (leaf (pi ((n Nat)) (m1 (R.leaf n)))) \
        (node (pi ((o (Option.{0} (Prod.{0,0} R R)))) (-> (m2 o) (m1 (R.node o))))) \
        (none (m2 (Option.none.{0} (Prod.{0,0} R R)))) \
        (some (pi ((p (Prod.{0,0} R R))) (-> (m3 p) (m2 (Option.some.{0} (Prod.{0,0} R R) p))))) \
        (mk (pi ((a R) (c R)) (-> (m1 a) (m1 c) (m3 (Prod.mk.{0,0} R R a c)))))";
    let all = "m1 m2 m3 leaf node none some mk";
    b.xrec_induct(
        "R.rec_2",
        &["w"],
        &format!("(pi ({pre} (x (Prod.{{0,0}} R R))) (m3 x))"),
        &["R"],
        "Prod",
        [0, 0, 3, 5],
        false,
        &[("Prod.mk", 2, &format!("(fun ({pre} (a R) (c R)) (mk a c (R.rec.{{w}} {all} a) (R.rec.{{w}} {all} c)))"))],
    );
    b.raw("# expect-mismatches: 0");
    accept(b)
}

/// A nested type is recursive, so it has no structure eta (`Prod R R`
/// above has; `S` here does not).
fn nested_structure() -> String {
    let mut b = nested_base();
    // structure S where val : Nat; children : List S
    b.ind(&[], 0, &[("S", "Type", &[("S.mk", "(-> Nat (List.{0} S) S)")])]);
    b.def("S.val", &[], "(-> S Nat)", "(fun ((s S)) (proj S 0 s))");
    b.def("S.children", &[], "(-> S (List.{0} S))", "(fun ((s S)) (proj S 1 s))");
    let ms = "(fun ((_ S)) Nat) (fun ((_ (List.{0} S))) Nat) \
        (fun ((v Nat) (c (List.{0} S)) (ih Nat)) (add v ih)) 0 \
        (fun ((h S) (t (List.{0} S)) (i Nat) (j Nat)) (add i j))";
    b.def("S.sum", &[], "(-> S Nat)", &format!("(fun ((x S)) (S.rec.{{1}} {ms} x))"));
    let t = "(S.mk 1 (List.cons.{0} S (S.mk 2 (List.nil.{0} S)) (List.cons.{0} S (S.mk 3 (List.nil.{0} S)) (List.nil.{0} S))))";
    fact(&mut b, "sum_t", &format!("(S.sum {t})"), "6");
    fact(&mut b, "val_t", &format!("(S.val {t})"), "1");
    b.thm(
        "children_mk",
        &[],
        "(pi ((v Nat) (c (List.{0} S))) (Eq.{1} (List.{0} S) (S.children (S.mk v c)) c))",
        "(fun ((v Nat) (c (List.{0} S))) (Eq.refl.{1} (List.{0} S) c))",
    );
    accept(b)
}

fn nested_structure_no_eta() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("S", "Type", &[("S.mk", "(-> Nat (List.{0} S) S)")])]);
    b.thm("eta", &[], "(pi ((s S)) (Eq.{1} S s (S.mk (proj S 0 s) (proj S 1 s))))", "(fun ((s S)) (Eq.refl.{1} S s))");
    reject_at(b, "eta")
}

/// A parameter: `Rose α` nested in `List (Rose α)`; the auxiliary type's
/// parameter is `Rose α` with `α` the block's parameter.
fn nested_rose() -> String {
    let mut b = nested_base();
    b.ind(
        &[],
        1,
        &[("Rose", "(-> Type Type)", &[("Rose.node", "(pi ((α Type)) (-> α (List.{0} (Rose α)) (Rose α)))")])],
    );
    let ms = "(fun ((_ (Rose Nat))) Nat) (fun ((_ (List.{0} (Rose Nat)))) Nat) \
        (fun ((a Nat) (c (List.{0} (Rose Nat))) (ih Nat)) (add a ih)) 0 \
        (fun ((h (Rose Nat)) (t (List.{0} (Rose Nat))) (i Nat) (j Nat)) (add i j))";
    b.def("sum", &[], "(-> (Rose Nat) Nat)", &format!("(fun ((x (Rose Nat))) (Rose.rec.{{1}} Nat {ms} x))"));
    b.def(
        "sumL",
        &[],
        "(-> (List.{0} (Rose Nat)) Nat)",
        &format!("(fun ((x (List.{{0}} (Rose Nat)))) (Rose.rec_1.{{1}} Nat {ms} x))"),
    );
    let leaf = |n: &str| format!("(Rose.node Nat {n} (List.nil.{{0}} (Rose Nat)))");
    let t = format!(
        "(Rose.node Nat 1 (List.cons.{{0}} (Rose Nat) {} (List.cons.{{0}} (Rose Nat) {} (List.nil.{{0}} (Rose Nat)))))",
        leaf("2"),
        leaf("4")
    );
    fact(&mut b, "sum_t", &format!("(sum {t})"), "7");
    fact(
        &mut b,
        "sumL_one",
        &format!("(sumL (List.cons.{{0}} (Rose Nat) {} (List.nil.{{0}} (Rose Nat))))", leaf("5")),
        "5",
    );
    b.start_expected();
    let pre = "(α Type) (m1 (-> (Rose α) (Sort w))) (m2 (-> (List.{0} (Rose α)) (Sort w))) \
        (node (pi ((a α) (c (List.{0} (Rose α)))) (-> (m2 c) (m1 (Rose.node α a c))))) \
        (nil (m2 (List.nil.{0} (Rose α)))) \
        (cons (pi ((h (Rose α)) (t (List.{0} (Rose α)))) (-> (m1 h) (m2 t) (m2 (List.cons.{0} (Rose α) h t)))))";
    b.xrec_induct(
        "Rose.rec_1",
        &["w"],
        &format!("(pi ({pre} (x (List.{{0}} (Rose α)))) (m2 x))"),
        &["Rose"],
        "List",
        [1, 0, 2, 3],
        false,
        &[
            ("List.nil", 0, &format!("(fun ({pre}) nil)")),
            (
                "List.cons",
                2,
                &format!(
                    "(fun ({pre} (h (Rose α)) (t (List.{{0}} (Rose α)))) \
                       (cons h t (Rose.rec.{{w}} α m1 m2 node nil cons h) (Rose.rec_1.{{w}} α m1 m2 node nil cons t)))"
                ),
            ),
        ],
    );
    b.raw("# expect-mismatches: 0");
    accept(b)
}

/// Two levels: `List (List T)`, then `List T` inside its copy (`T.rec_2`).
fn nested_two_levels() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (List.{0} (List.{0} T)) T)")])]);
    let ms = "(fun ((_ T)) Nat) (fun ((_ (List.{0} (List.{0} T)))) Nat) (fun ((_ (List.{0} T))) Nat) \
        (fun ((c (List.{0} (List.{0} T))) (ih Nat)) (Nat.succ ih)) \
        0 (fun ((h (List.{0} T)) (t (List.{0} (List.{0} T))) (i Nat) (j Nat)) (add i j)) \
        0 (fun ((h T) (t (List.{0} T)) (i Nat) (j Nat)) (add i j))";
    b.def("size", &[], "(-> T Nat)", &format!("(fun ((x T)) (T.rec.{{1}} {ms} x))"));
    b.def("sizeL", &[], "(-> (List.{0} T) Nat)", &format!("(fun ((x (List.{{0}} T))) (T.rec_2.{{1}} {ms} x))"));
    let leaf = "(T.mk (List.nil.{0} (List.{0} T)))";
    let inner = format!("(List.cons.{{0}} T {leaf} (List.cons.{{0}} T {leaf} (List.nil.{{0}} T)))");
    let t = format!("(T.mk (List.cons.{{0}} (List.{{0}} T) {inner} (List.nil.{{0}} (List.{{0}} T))))");
    fact(&mut b, "size_t", &format!("(size {t})"), "3");
    fact(&mut b, "sizeL_inner", &format!("(sizeL {inner})"), "2");
    accept(b)
}

/// A user block of two types, each nested: `A.rec_1` for `List B`, `A.rec_2`
/// for `Option A` (in the order of discovery: the first type's
/// constructors first).
fn nested_mutual() -> String {
    let mut b = nested_base();
    b.ind(
        &[],
        0,
        &[
            ("A", "Type", &[("A.a", "(-> (List.{0} B) A)")]),
            ("B", "Type", &[("B.b", "(-> (Option.{0} A) B)"), ("B.b0", "B")]),
        ],
    );
    let ms = "(fun ((_ A)) Nat) (fun ((_ B)) Nat) (fun ((_ (List.{0} B))) Nat) (fun ((_ (Option.{0} A))) Nat) \
        (fun ((l (List.{0} B)) (ih Nat)) (Nat.succ ih)) \
        (fun ((o (Option.{0} A)) (ih Nat)) (Nat.succ ih)) 1 \
        0 (fun ((h B) (t (List.{0} B)) (i Nat) (j Nat)) (add i j)) \
        0 (fun ((x A) (ih Nat)) ih)";
    b.def("sizeA", &[], "(-> A Nat)", &format!("(fun ((x A)) (A.rec.{{1}} {ms} x))"));
    b.def("sizeB", &[], "(-> B Nat)", &format!("(fun ((x B)) (B.rec.{{1}} {ms} x))"));
    b.def("sizeO", &[], "(-> (Option.{0} A) Nat)", &format!("(fun ((x (Option.{{0}} A))) (A.rec_2.{{1}} {ms} x))"));
    let a0 = "(A.a (List.nil.{0} B))";
    let t = format!(
        "(A.a (List.cons.{{0}} B (B.b (Option.some.{{0}} A {a0})) (List.cons.{{0}} B B.b0 (List.nil.{{0}} B))))"
    );
    fact(&mut b, "size_t", &format!("(sizeA {t})"), "4");
    fact(&mut b, "sizeB_t", &format!("(sizeB (B.b (Option.some.{{0}} A {t})))"), "5");
    fact(&mut b, "sizeO_none", "(sizeO (Option.none.{0} A))", "0");
    accept(b)
}

/// Even- and odd-length lists, a mutual block: nesting through either type
/// copies the whole block, in its order (`EL` first), so `U.rec_1` is for
/// `EL U` although `U` mentions only `OL U`.
fn nested_through_mutual() -> String {
    let mut b = nested_base();
    b.ind(
        &[],
        1,
        &[
            (
                "EL",
                "(-> Type Type)",
                &[("EL.nil", "(pi ((α Type)) (EL α))"), ("EL.cons", "(pi ((α Type)) (-> α (OL α) (EL α)))")],
            ),
            ("OL", "(-> Type Type)", &[("OL.cons", "(pi ((α Type)) (-> α (EL α) (OL α)))")]),
        ],
    );
    b.ind(&[], 0, &[("U", "Type", &[("U.leaf", "U"), ("U.mk", "(-> (OL U) U)")])]);
    let ms = "(fun ((_ U)) Nat) (fun ((_ (EL U))) Nat) (fun ((_ (OL U))) Nat) \
        1 (fun ((o (OL U)) (ih Nat)) (Nat.succ ih)) \
        0 (fun ((h U) (t (OL U)) (i Nat) (j Nat)) (add i j)) \
        (fun ((h U) (t (EL U)) (i Nat) (j Nat)) (add i j))";
    b.def("size", &[], "(-> U Nat)", &format!("(fun ((x U)) (U.rec.{{1}} {ms} x))"));
    b.def("sizeE", &[], "(-> (EL U) Nat)", &format!("(fun ((x (EL U))) (U.rec_1.{{1}} {ms} x))"));
    b.def("sizeO", &[], "(-> (OL U) Nat)", &format!("(fun ((x (OL U))) (U.rec_2.{{1}} {ms} x))"));
    let t = "(U.mk (OL.cons U U.leaf (EL.cons U U.leaf (OL.cons U U.leaf (EL.nil U)))))";
    fact(&mut b, "size_t", &format!("(size {t})"), "4");
    fact(&mut b, "sizeE_nil", "(sizeE (EL.nil U))", "0");
    accept(b)
}

/// Indexed families: nesting through `Vec` (an index that is a field is
/// fine), and an indexed family nested in `List (F 0)`.
fn nested_indexed() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("VT", "Type", &[("VT.mk", "(pi ((n Nat)) (-> (Vec VT n) VT))")])]);
    let ms = "(fun ((_ VT)) Nat) (fun ((k Nat) (_ (Vec VT k))) Nat) \
        (fun ((n Nat) (v (Vec VT n)) (ih Nat)) (Nat.succ ih)) 0 \
        (fun ((n Nat) (x VT) (v (Vec VT n)) (i Nat) (j Nat)) (add i j))";
    b.def("vsize", &[], "(-> VT Nat)", &format!("(fun ((x VT)) (VT.rec.{{1}} {ms} x))"));
    b.def(
        "vsizeV",
        &[],
        "(pi ((n Nat)) (-> (Vec VT n) Nat))",
        &format!("(fun ((n Nat) (x (Vec VT n))) (VT.rec_1.{{1}} {ms} n x))"),
    );
    let v0 = "(VT.mk 0 (Vec.nil VT))";
    fact(&mut b, "vsize_t", &format!("(vsize (VT.mk 1 (Vec.cons VT 0 {v0} (Vec.nil VT))))"), "2");
    fact(&mut b, "vsizeV_t", &format!("(vsizeV 2 (Vec.cons VT 1 {v0} (Vec.cons VT 0 {v0} (Vec.nil VT))))"), "2");
    b.ind(
        &[],
        0,
        &[(
            "F",
            "(-> Nat Type)",
            &[("F.leaf", "(F 0)"), ("F.node", "(pi ((n Nat)) (-> (List.{0} (F 0)) (F (Nat.succ n))))")],
        )],
    );
    let ms = "(fun ((k Nat) (_ (F k))) Nat) (fun ((_ (List.{0} (F 0)))) Nat) \
        1 (fun ((n Nat) (l (List.{0} (F 0))) (ih Nat)) ih) \
        0 (fun ((h (F 0)) (t (List.{0} (F 0))) (i Nat) (j Nat)) (add i j))";
    b.def("leaves", &[], "(pi ((k Nat)) (-> (F k) Nat))", &format!("(fun ((k Nat) (x (F k))) (F.rec.{{1}} {ms} k x))"));
    fact(
        &mut b,
        "leaves_t",
        "(leaves 4 (F.node 3 (List.cons.{0} (F 0) F.leaf (List.cons.{0} (F 0) F.leaf (List.nil.{0} (F 0))))))",
        "2",
    );
    accept(b)
}

/// A nested proposition: `Or2 P True2`. The auxiliary block has two types,
/// so `P` eliminates only into `Prop`.
fn nested_prop_base() -> Builder {
    let mut b = nested_base();
    b.ind(
        &[],
        2,
        &[(
            "Or2",
            "(-> Prop Prop Prop)",
            &[
                ("Or2.inl", "(pi ((a Prop) (b Prop)) (-> a (Or2 a b)))"),
                ("Or2.inr", "(pi ((a Prop) (b Prop)) (-> b (Or2 a b)))"),
            ],
        )],
    );
    b.ind(&[], 0, &[("True2", "Prop", &[("True2.intro", "True2")])]);
    b.ind(&[], 0, &[("P", "Prop", &[("P.mk", "(-> (Or2 P True2) P)")])]);
    b.thm("p", &[], "P", "(P.mk (Or2.inr P True2 True2.intro))");
    b
}

fn nested_prop() -> String {
    let mut b = nested_prop_base();
    b.thm(
        "p_true",
        &[],
        "(-> P True2)",
        "(fun ((h P)) (P.rec (fun ((_ P)) True2) (fun ((_ (Or2 P True2))) True2) \
           (fun ((o (Or2 P True2)) (ih True2)) ih) (fun ((x P) (ih True2)) ih) (fun ((t True2)) t) h))",
    );
    accept(b)
}

fn nested_prop_large_elim() -> String {
    let mut b = nested_prop_base();
    b.def(
        "data",
        &[],
        "(-> P Nat)",
        "(fun ((h P)) (P.rec.{1} (fun ((_ P)) Nat) (fun ((_ (Or2 P True2))) Nat) \
           (fun ((o (Or2 P True2)) (ih Nat)) ih) (fun ((x P) (ih Nat)) ih) (fun ((t True2)) 0) h))",
    );
    reject_at(b, "data")
}

/// `T : Sort 2` nested in `List.{1} T`.
fn nested_universe_one() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("T", "(Sort 2)", &[("T.mk", "(-> (List.{1} T) T)")])]);
    accept(b)
}

/// `List.{1} T : Type 1` while `T : Type`: the auxiliary type does not live
/// in the block's universe.
fn nested_universe_mismatch() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (List.{1} T) T)")])]);
    reject_at(b, "T")
}

fn nested_negative_domain() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (-> (List.{0} T) Nat) T)")])]);
    reject_at(b, "T")
}

/// `List (T → Nat)`: the copy of `List.cons` has a negative field.
fn nested_negative_param() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (List.{0} (-> T Nat)) T)")])]);
    reject_at(b, "T")
}

/// `Pred α` uses `α` negatively; nesting `T` in it is rejected although
/// `Pred` itself is a valid type.
fn nested_negative_parameter_use() -> String {
    let mut b = nested_base();
    b.ind(&[], 1, &[("Pred", "(-> Type Type)", &[("Pred.mk", "(pi ((α Type)) (-> (-> α Nat) (Pred α)))")])]);
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (Pred T) T)")])]);
    reject_at(b, "T")
}

/// A definition hiding a negative occurrence (`Neg X := X → Nat`).
fn nested_through_definition() -> String {
    let mut b = nested_base();
    b.def("Neg", &[], "(-> Type Type)", "(fun ((X Type)) (-> X Nat))");
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (List.{0} (Neg T)) T)")])]);
    reject_at(b, "T")
}

/// The test is syntactic: `MyList T` is not nested, hence not positive.
fn nested_through_alias() -> String {
    let mut b = nested_base();
    b.def("MyList", &[], "(-> Type Type)", "(fun ((X Type)) (List.{0} X))");
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (MyList T) T)")])]);
    reject_at(b, "T")
}

/// The nested occurrence's parameter mentions a field of the constructor.
fn nested_parameter_mentions_field() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(pi ((k Nat)) (-> (List.{0} (Vec T k)) T))")])]);
    reject_at(b, "T")
}

/// The nested occurrence's parameter mentions a variable bound inside the
/// field (`(n : Nat) → List (Vec T n)`).
fn nested_parameter_mentions_binder() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (pi ((n Nat)) (List.{0} (Vec T n))) T)")])]);
    reject_at(b, "T")
}

/// The block in an index of the nested type: not replaced, so not positive.
fn nested_in_index() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("IdxF", "(-> Type Type)", &[("IdxF.mk", "(IdxF Nat)")])]);
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (IdxF T) T)")])]);
    reject_at(b, "T")
}

fn j2(b: &mut Builder) {
    b.ind(&[], 1, &[("J2", "(pi ((α Type)) (-> Type Type))", &[("J2.mk", "(pi ((α Type)) (J2 α Nat))")])]);
}

fn nested_param_and_index() -> String {
    let mut b = nested_base();
    j2(&mut b);
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (J2 T T) T)")])]);
    reject_at(b, "T")
}

fn nested_only_index() -> String {
    let mut b = nested_base();
    j2(&mut b);
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (J2 Nat T) T)")])]);
    reject_at(b, "T")
}

/// `Ph α k | mk : Ph α k`: the parameters disappear from the auxiliary block.
fn ph(b: &mut Builder) {
    b.ind(&[], 2, &[("Ph", "(pi ((α Type)) (-> Nat Type))", &[("Ph.mk", "(pi ((α Type) (k Nat)) (Ph α k))")])]);
}

/// A dropped parameter that is ill typed (`Nat.succ Nat`).
fn nested_dropped_ill_typed() -> String {
    let mut b = nested_base();
    ph(&mut b);
    b.ind(&[], 0, &[("E", "Type", &[("E.mk", "(-> (Ph E (Nat.succ Nat)) E)")])]);
    reject_at(b, "E")
}

/// A dropped parameter with a non-uniform occurrence of the block.
fn nested_dropped_nonuniform() -> String {
    let mut b = nested_base();
    ph(&mut b);
    b.ind(&[], 1, &[("E", "(-> Nat Type)", &[("E.mk", "(pi ((k Nat)) (-> (Ph (E 0) 0) (E k)))")])]);
    reject_at(b, "E")
}

fn nested_dropped_ok() -> String {
    let mut b = nested_base();
    ph(&mut b);
    b.ind(&[], 1, &[("E", "(-> Nat Type)", &[("E.mk", "(pi ((k Nat)) (-> (Ph (E k) 0) (E k)))")])]);
    b.def(
        "eUse",
        &[],
        "(pi ((k Nat)) (-> (Ph (E k) 0) Nat))",
        "(fun ((k Nat) (p (Ph (E k) 0))) \
           (E.rec_1.{1} k (fun ((e (E k))) Nat) (fun ((p (Ph (E k) 0))) Nat) (fun ((p (Ph (E k) 0)) (ih Nat)) ih) 1 p))",
    );
    fact(&mut b, "eUse_mk", "(eUse 3 (Ph.mk (E 3) 0))", "1");
    accept(b)
}

/// A constructor mentioning an auxiliary name of the elimination: the
/// constructor types are checked without the auxiliary types.
fn nested_unknown_aux() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("U", "Type", &[("U.mk", "(-> (List.{0} U) U)"), ("U.bad", "(-> _nested.List_1 U)")])]);
    reject_at(b, "U")
}

/// A user constant may have an auxiliary-looking name.
fn nested_user_aux_name() -> String {
    let mut b = nested_base();
    b.ax("_nested.List_1", &[], "Type");
    b.ind(&[], 0, &[("U", "Type", &[("U.mk", "(-> (List.{0} U) U)"), ("U.other", "(-> _nested.List_1 U)")])]);
    accept(b)
}

fn nested_rec_name_taken() -> String {
    let mut b = nested_base();
    b.ax("V.rec_1", &[], "Type");
    b.ind(&[], 0, &[("V", "Type", &[("V.mk", "(-> (List.{0} V) V)")])]);
    reject_at(b, "V")
}

fn nested_rec_name_ctor() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("V", "Type", &[("V.mk", "(-> (List.{0} V) V)"), ("V.rec_1", "V")])]);
    reject_at(b, "V")
}

/// A later block mentions an earlier nested type (not nested there) and
/// nests itself.
fn nested_two_blocks() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("A", "Type", &[("A.mk", "(-> (List.{0} A) A)")])]);
    b.ind(&[], 0, &[("B", "Type", &[("B.mk", "(-> (List.{0} B) (List.{0} A) B)")])]);
    accept(b)
}

/// `Big α : Type 1`: the auxiliary type `Big T` does not live in `T`'s
/// universe.
fn nested_universe_big() -> String {
    let mut b = nested_base();
    b.ind(&[], 1, &[("Big", "(-> Type (Sort 2))", &[("Big.mk", "(pi ((α Type)) (-> α Type (Big α)))")])]);
    b.ind(&[], 0, &[("T", "Type", &[("T.leaf", "T"), ("T.mk", "(-> (Big T) T)")])]);
    reject_at(b, "T")
}

/// A constructor's parameter written as a definition of the parameter's
/// type: the constructor keeps the type the user wrote (defeq parameters,
/// as in an ordinary block).
fn nested_param_alias() -> String {
    let mut b = nested_base();
    b.def("MyType", &[], "(Sort 2)", "Type");
    b.ind(
        &[],
        1,
        &[("Rose2", "(-> Type Type)", &[("Rose2.node", "(pi ((α MyType)) (-> α (List.{0} (Rose2 α)) (Rose2 α)))")])],
    );
    accept(b)
}

/// The nested type's parameters are read off its type syntactically: a
/// type that is a definition (`Arr := Type → Type`) is rejected.
fn nested_type_alias() -> String {
    let mut b = nested_base();
    b.def("Arr", &[], "(Sort 2)", "(-> Type Type)");
    b.ind(&[], 1, &[("J", "Arr", &[("J.mk", "(pi ((α Type)) (-> α (J α)))")])]);
    b.ind(&[], 0, &[("T", "Type", &[("T.leaf", "T"), ("T.mk", "(-> (J T) T)")])]);
    reject_at(b, "T")
}

/// The feature line may be repeated.
fn nested_feat_twice() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (List.{0} T) T)")])]);
    accept(b).replacen("FEAT nested-inductive\n", "FEAT nested-inductive\nFEAT nested-inductive\n", 1)
}

/// `Sig α : α → Type`: the auxiliary type `Sig T : T → Type` mentions the
/// block, so it is not a type before the block.
fn nested_index_depends_on_param() -> String {
    let mut b = nested_base();
    b.ind(&[], 1, &[("Sig", "(pi ((α Type)) (-> α Type))", &[("Sig.mk", "(pi ((α Type) (a α)) (Sig α a))")])]);
    b.ind(&[], 0, &[("T", "Type", &[("T.leaf", "T"), ("T.mk", "(pi ((t T)) (-> (Sig T t) T))")])]);
    reject_at(b, "T")
}

/// A nested occurrence in the result type's index.
fn nested_in_result_index() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("T", "(-> Type Type)", &[("T.mk", "(T (List.{0} (T Nat)))")])]);
    reject_at(b, "T")
}

/// Nested occurrences are found under binders and redexes; positivity
/// then sees the reduced field.
fn nested_under_lambda() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> ((fun ((X Type)) X) (List.{0} T)) T)")])]);
    accept(b)
}

/// ... but a `let` hides the occurrence `List X` (`X := T`) from the
/// syntactic search, and the field is then not positive.
fn nested_let_field() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (let X Type T (List.{0} X)) T)")])]);
    reject_at(b, "T")
}

/// Occurrences are compared up to alpha-equivalence, not conversion:
/// `List T` and `List ((fun X => X) T)` get two auxiliary types.
fn nested_defeq_params() -> String {
    let mut b = nested_base();
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (List.{0} T) (List.{0} ((fun ((X Type)) X) T)) T)")])]);
    b.def(
        "u",
        &[],
        "(-> (List.{0} T) Nat)",
        "(fun ((x (List.{0} T))) (T.rec_2.{1} (fun ((_ T)) Nat) (fun ((_ (List.{0} T))) Nat) (fun ((_ (List.{0} T))) Nat) \
           (fun ((a (List.{0} T)) (c (List.{0} T)) (i Nat) (j Nat)) i) \
           0 (fun ((h T) (t (List.{0} T)) (i Nat) (j Nat)) j) \
           0 (fun ((h T) (t (List.{0} T)) (i Nat) (j Nat)) j) x))",
    );
    accept(b)
}

/// 2049 levels of `List`: more auxiliary types than allowed.
fn nested_too_many_aux() -> String {
    let mut b = nested_base();
    let mut t = "T".to_string();
    for _ in 0..2049 {
        t = format!("(List.{{0}} {t})");
    }
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", &format!("(-> {t} T)"))])]);
    reject_at(b, "T")
}

const CASES: &[Case] = &[
    ("recursor_shapes", recursor_shapes),
    ("mutual_tree_forest", mutual_tree_forest),
    ("indexed_reflexive", indexed_reflexive),
    ("subtype_eta", subtype_eta),
    ("mutual_level_mismatch", mutual_level_mismatch),
    ("mutual_param_mismatch", mutual_param_mismatch),
    ("reflexive_and_acc", reflexive_and_acc),
    ("id_const_compose", id_const_compose),
    ("church", church),
    ("church_wrong", church_wrong),
    ("nat_arith", nat_arith),
    ("wrong_add_zero", wrong_add_zero),
    ("wrong_arith", wrong_arith),
    ("bad_rec_app", bad_rec_app),
    ("bad_rec_motive", bad_rec_motive),
    ("eq_symm_trans", eq_symm_trans),
    ("k_needs_matching_type", k_needs_matching_type),
    ("even_odd", even_odd),
    ("even_large_elim", even_large_elim),
    ("vec", vec_case),
    ("prod", prod_case),
    ("quot", quot_case),
    ("quot_lift_wrong", quot_lift_wrong),
    ("quot_without_eq", quot_without_eq),
    ("nonstandard_axioms", nonstandard_axioms),
    ("negative_occurrence", negative_occurrence),
    ("type_in_type", type_in_type),
    ("or_rec_into_type", or_rec_into_type),
    ("or_rec_motive_type", or_rec_motive_type),
    ("universe_too_big", universe_too_big),
    ("universe_param_field", universe_param_field),
    ("universe_ok_fields", universe_ok_fields),
    ("undeclared_universe", undeclared_universe),
    ("theorem_not_prop", theorem_not_prop),
    ("literal_before_nat", literal_before_nat),
    ("nonstandard_nat_no_literals", nonstandard_nat_no_literals),
    ("redeclare_rec", redeclare_rec),
    ("nested_without_feat", nested_without_feat),
    ("nested_with_feat", nested_with_feat),
    ("nested_tree", nested_tree),
    ("nested_tree_wrong", nested_tree_wrong),
    ("nested_rec_type_tampered", nested_rec_type_tampered),
    ("nested_rule_tampered", nested_rule_tampered),
    ("nested_expected_tampered", nested_expected_tampered),
    ("nested_aux_count_extra", nested_aux_count_extra),
    ("nested_aux_count_missing", nested_aux_count_missing),
    ("nested_option_prod", nested_option_prod),
    ("nested_structure", nested_structure),
    ("nested_structure_no_eta", nested_structure_no_eta),
    ("nested_rose", nested_rose),
    ("nested_two_levels", nested_two_levels),
    ("nested_mutual", nested_mutual),
    ("nested_through_mutual", nested_through_mutual),
    ("nested_indexed", nested_indexed),
    ("nested_prop", nested_prop),
    ("nested_prop_large_elim", nested_prop_large_elim),
    ("nested_universe_one", nested_universe_one),
    ("nested_universe_mismatch", nested_universe_mismatch),
    ("nested_negative_domain", nested_negative_domain),
    ("nested_negative_param", nested_negative_param),
    ("nested_negative_parameter_use", nested_negative_parameter_use),
    ("nested_through_definition", nested_through_definition),
    ("nested_through_alias", nested_through_alias),
    ("nested_parameter_mentions_field", nested_parameter_mentions_field),
    ("nested_parameter_mentions_binder", nested_parameter_mentions_binder),
    ("nested_in_index", nested_in_index),
    ("nested_param_and_index", nested_param_and_index),
    ("nested_only_index", nested_only_index),
    ("nested_dropped_ill_typed", nested_dropped_ill_typed),
    ("nested_dropped_nonuniform", nested_dropped_nonuniform),
    ("nested_dropped_ok", nested_dropped_ok),
    ("nested_unknown_aux", nested_unknown_aux),
    ("nested_user_aux_name", nested_user_aux_name),
    ("nested_rec_name_taken", nested_rec_name_taken),
    ("nested_rec_name_ctor", nested_rec_name_ctor),
    ("nested_two_blocks", nested_two_blocks),
    ("nested_universe_big", nested_universe_big),
    ("nested_param_alias", nested_param_alias),
    ("nested_type_alias", nested_type_alias),
    ("nested_feat_twice", nested_feat_twice),
    ("nested_index_depends_on_param", nested_index_depends_on_param),
    ("nested_in_result_index", nested_in_result_index),
    ("nested_under_lambda", nested_under_lambda),
    ("nested_let_field", nested_let_field),
    ("nested_defeq_params", nested_defeq_params),
    ("nested_too_many_aux", nested_too_many_aux),
    ("non_uniform_param", non_uniform_param),
    ("wrong_ctor_result", wrong_ctor_result),
    ("prop_structure_projection", prop_structure_projection),
    ("prop_structure_dependent_projection", prop_structure_dependent_projection),
    ("exists_no_large_elim", exists_no_large_elim),
    ("string_literal", string_literal),
    ("opaque_not_unfolded", opaque_not_unfolded),
    ("theorem_unfolds", theorem_unfolds),
    ("nat_accel_big", nat_accel_big),
    ("nat_unfold_memory", nat_unfold_memory),
    ("nat_accel_matches_unfolding", nat_accel_matches_unfolding),
    ("nat_accel_symbolic", nat_accel_symbolic),
    ("nat_accel_user_add", nat_accel_user_add),
    ("nat_accel_fake_add", nat_accel_fake_add),
    ("nat_accel_opaque_add", nat_accel_opaque_add),
    ("nat_accel_dep_not_reference", nat_accel_dep_not_reference),
    ("nat_accel_bool_swapped", nat_accel_bool_swapped),
    ("nat_wrong_add", wrong_add),
    ("nat_wrong_pred", wrong_pred),
    ("nat_wrong_sub", wrong_sub),
    ("nat_wrong_mul", wrong_mul),
    ("nat_wrong_pow", wrong_pow),
    ("nat_wrong_beq", wrong_beq),
    ("nat_wrong_ble", wrong_ble),
    ("nat_wrong_mod", wrong_mod),
    ("nat_wrong_div", wrong_div),
    ("nat_wrong_gcd", wrong_gcd),
    ("nat_wrong_log2", wrong_log2),
    ("nat_wrong_land", wrong_land),
    ("nat_wrong_lor", wrong_lor),
    ("nat_wrong_xor", wrong_xor),
    ("nat_wrong_shl", wrong_shl),
    ("nat_wrong_shr", wrong_shr),
    ("hint_abbrev_first", hint_abbrev_first),
    ("hint_abbrev_wrong", hint_abbrev_wrong),
    ("hint_opaque_unfolds", hint_opaque_unfolds),
    ("whnf_cache_shared_states", whnf_cache_shared_states),
    ("whnf_cache_wrong", whnf_cache_wrong),
    ("shortcut_depth", shortcut_depth),
    ("shortcut_depth_wrong", shortcut_depth_wrong),
    ("shortcut_work", shortcut_work),
    ("shortcut_work_wrong", shortcut_work_wrong),
    ("nested_updates", nested_updates),
    ("nested_updates_wrong", nested_updates_wrong),
];

#[test]
fn generated_files_are_in_sync() {
    let regen = std::env::var_os("CHECKER2_REGEN").is_some();
    for (name, f) in CASES {
        let text = f();
        let path = dir().join(format!("{name}.export"));
        if regen {
            std::fs::write(&path, &text).unwrap();
        } else {
            let on_disk = std::fs::read_to_string(&path)
                .unwrap_or_else(|_| panic!("{} missing; run with CHECKER2_REGEN=1", path.display()));
            assert_eq!(on_disk, text, "{name}.export is out of date; run with CHECKER2_REGEN=1");
        }
    }
}

/// The expected verdict stated in a file's `# expect:` comment.
fn expectation(text: &str) -> (String, Option<usize>, Option<usize>) {
    let mut verdict = None;
    let mut mismatches = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("# expect: ") {
            let mut it = rest.split(' ');
            let kind = it.next().unwrap().to_string();
            verdict = Some((kind, it.next().map(|l| l.parse().unwrap())));
        }
        if let Some(rest) = line.strip_prefix("# expect-mismatches: ") {
            mismatches = Some(rest.parse().unwrap());
        }
    }
    let (k, l) = verdict.expect("file states its expected verdict");
    (k, l, mismatches)
}

#[test]
fn every_case_file_gets_its_verdict() {
    let mut files: Vec<_> = std::fs::read_dir(dir())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "export"))
        .collect();
    files.sort();
    assert!(files.len() >= CASES.len());
    let mut failures = Vec::new();
    for path in files {
        let bytes = std::fs::read(&path).unwrap();
        let (kind, line, mismatches) = expectation(&String::from_utf8_lossy(&bytes));
        let report = check_export_bytes(&bytes);
        let ok = match (&report.verdict, kind.as_str()) {
            (Verdict::Accept, "ACCEPT") => true,
            (Verdict::Reject { line: l, .. }, "REJECT") => Some(*l) == line,
            (Verdict::Unsupported { line: l, .. }, "UNSUPPORTED") => Some(*l) == line,
            (Verdict::Resource { line: l, .. }, "RESOURCE") => Some(*l) == line,
            _ => false,
        };
        let mism_ok = mismatches.is_none_or(|n| n == report.expected_mismatches.len());
        if !ok || !mism_ok {
            failures.push(format!(
                "{}: expected {kind} {line:?}, got {} (mismatches: {:?})",
                path.file_name().unwrap().to_string_lossy(),
                report.verdict,
                report.expected_mismatches
            ));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

/// `shortcut_work` with distinct leaves: the argument comparison is far
/// beyond the work budget, cache or not. A shortcut that runs out of its
/// share of the work budget must fall back to unfolding (the shape of
/// `(is5 f y).core.rX 8 = ((is4 f y).core.wX 8 v).rX 8`), and the fallback
/// adds no way to accept: in the false twin, unfolding gives `1 = 2`. Not a
/// case file, because the main kernel, which has no work budget, runs out of
/// memory on it (`RESOURCE`), slowly enough to matter in difftest.
#[test]
fn shortcut_falls_back_after_its_work_allowance() {
    let b = shortcut_work_with(true, "discarded", "1");
    assert_eq!(checker2::check_export_report(&accept(b)).verdict, Verdict::Accept);
    let b = shortcut_work_with(true, "discarded_wrong", "2");
    let line = b.line_of("discarded_wrong");
    let v = checker2::check_export_report(&reject_at(b, "discarded_wrong")).verdict;
    assert!(matches!(v, Verdict::Reject { line: l, .. } if l == line), "{v}");
}

/// 200 nested updates (see `nested_updates_with`) are checked in time
/// linear in the nesting, and so are the false twins, whose rejection
/// message is cut short (`expr::SHOW_LIMIT`) where it shows the inline form:
/// this took 2 s at 8 and 16 s at 9 before open terms were cached.
#[test]
fn nested_updates_are_linear() {
    for (d, inline, expect) in [(199, true, "ACCEPT"), (200, true, "REJECT"), (200, false, "REJECT")] {
        let b = nested_updates_with(200, d, inline);
        let line = b.line_of("field");
        let text = b.finish(expect);
        let start = std::time::Instant::now();
        let v = checker2::check_export_report(&text).verdict;
        let t = start.elapsed();
        match (expect, &v) {
            ("ACCEPT", Verdict::Accept) => {}
            ("REJECT", Verdict::Reject { line: l, reason, .. }) => {
                assert_eq!(*l, line, "{v}");
                assert!(reason.len() < 1 << 17, "{} bytes", reason.len());
            }
            _ => panic!("expected {expect}, got {v}"),
        }
        assert!(t < std::time::Duration::from_secs(5), "{expect}: {t:?}");
    }
}

#[test]
fn summary_lists_nonstandard_axioms() {
    let r = checker2::check_export_report(&nonstandard_axioms());
    assert_eq!(r.verdict, Verdict::Accept);
    assert_eq!(r.nonstandard_axioms.len(), 2, "{:?}", r.nonstandard_axioms);
    assert!(r.nonstandard_axioms[0].starts_with("cheat"));
    assert!(r.nonstandard_axioms[1].starts_with("propext"));
    let q = checker2::check_export_report(&quot_case());
    assert_eq!(q.verdict, Verdict::Accept);
    assert!(q.nonstandard_axioms.is_empty(), "{:?}", q.nonstandard_axioms);
}

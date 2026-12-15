//! Nested inductive types for the corpus (DESIGN.md §10 "Nested
//! inductives"), written with `checker2`'s test-only export builder: the
//! rejections of `kernel/tests/nested.rs` and a few acceptances. Every file
//! starts with `FEAT nested-inductive`; `checker2` reports `UNSUPPORTED` for
//! the feature, so these are compared with `export::replay` (the kernel).

use crate::c2b::Builder;

/// `FEAT nested-inductive`, then `Nat`, `add`, `Eq`, `List`, `Vec`.
fn base() -> Builder {
    let mut b = Builder::new();
    b.raw("FEAT nested-inductive");
    b.ind(&[], 0, &[("Nat", "Type", &[("Nat.zero", "Nat"), ("Nat.succ", "(-> Nat Nat)")])]);
    b.def(
        "add",
        &[],
        "(-> Nat Nat Nat)",
        "(fun ((n Nat) (m Nat)) (Nat.rec.{1} (fun ((_ Nat)) Nat) m (fun ((k Nat) (ih Nat)) (Nat.succ ih)) n))",
    );
    b.ind(
        &["u"],
        2,
        &[(
            "Eq",
            "(pi ((α (Sort u))) (-> α α Prop))",
            &[("Eq.refl", "(pi ((α (Sort u)) (a α)) (Eq.{u} α a a))")],
        )],
    );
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
        &[],
        1,
        &[(
            "Vec",
            "(pi ((α Type)) (-> Nat Type))",
            &[
                ("Vec.nil", "(pi ((α Type)) (Vec α Nat.zero))"),
                ("Vec.cons", "(pi ((α Type) (k Nat) (a α) (v (Vec α k))) (Vec α (Nat.succ k)))"),
            ],
        )],
    );
    b
}

fn tree(b: &mut Builder, node: &str) {
    b.ind(&[], 0, &[("Tree", "Type", &[("Tree.node", node)])]);
}

fn reject_at(b: Builder, decl: &str) -> String {
    let l = b.line_of(decl);
    b.finish(&format!("REJECT {l}"))
}

/// `Tree.size` through `Tree.rec` and `Tree.rec_1`, and a theorem about it.
fn tree_size(stmt_rhs: &str) -> Builder {
    let mut b = base();
    tree(&mut b, "(-> (List.{0} Tree) Tree)");
    let motives = "(fun ((t Tree)) Nat) (fun ((l (List.{0} Tree))) Nat) \
        (fun ((a (List.{0} Tree)) (ih Nat)) (Nat.succ ih)) Nat.zero \
        (fun ((h Tree) (t (List.{0} Tree)) (i Nat) (j Nat)) (add i j))";
    b.def("size", &[], "(-> Tree Nat)", &format!("(fun ((x Tree)) (Tree.rec.{{1}} {motives} x))"));
    b.def(
        "sizeL",
        &[],
        "(-> (List.{0} Tree) Nat)",
        &format!("(fun ((x (List.{{0}} Tree))) (Tree.rec_1.{{1}} {motives} x))"),
    );
    b.def("leaf", &[], "Tree", "(Tree.node (List.nil.{0} Tree))");
    b.thm(
        "size_two",
        &[],
        &format!(
            "(Eq.{{1}} Nat (size (Tree.node (List.cons.{{0}} Tree leaf (List.cons.{{0}} Tree leaf (List.nil.{{0}} Tree))))) {stmt_rhs})"
        ),
        "(Eq.refl.{1} Nat (Nat.succ (Nat.succ (Nat.succ Nat.zero))))",
    );
    b.thm(
        "size_node",
        &[],
        "(pi ((l (List.{0} Tree))) (Eq.{1} Nat (size (Tree.node l)) (Nat.succ (sizeL l))))",
        "(fun ((l (List.{0} Tree))) (Eq.refl.{1} Nat (Nat.succ (sizeL l))))",
    );
    b
}

/// The cases: name and file.
pub fn cases() -> Vec<(&'static str, String)> {
    let mut v = Vec::new();

    v.push(("nested_tree_iota", tree_size("(Nat.succ (Nat.succ (Nat.succ Nat.zero)))").finish("ACCEPT")));
    v.push(("nested_tree_wrong", reject_at(tree_size("(Nat.succ (Nat.succ Nat.zero))"), "size_two")));

    let mut b = base();
    tree(&mut b, "(-> (-> (List.{0} Tree) Nat) Tree)");
    v.push(("nested_negative_domain", reject_at(b, "Tree")));

    let mut b = base();
    tree(&mut b, "(-> (List.{0} (-> Tree Nat)) Tree)");
    v.push(("nested_negative_param", reject_at(b, "Tree")));

    // IdxF : Type → Type | mk : IdxF Nat: `T` in an index.
    let mut b = base();
    b.ind(&[], 0, &[("IdxF", "(-> Type Type)", &[("IdxF.mk", "(IdxF Nat)")])]);
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (IdxF T) T)")])]);
    v.push(("nested_in_index", reject_at(b, "T")));

    let j2 = |b: &mut Builder| {
        b.ind(
            &[],
            1,
            &[("J2", "(pi ((α Type)) (-> Type Type))", &[("J2.mk", "(pi ((α Type)) (J2 α Nat))")])],
        );
    };
    let mut b = base();
    j2(&mut b);
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (J2 T T) T)")])]);
    v.push(("nested_param_and_index", reject_at(b, "T")));

    let mut b = base();
    j2(&mut b);
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (J2 Nat T) T)")])]);
    v.push(("nested_only_index", reject_at(b, "T")));

    let mut b = base();
    b.def("Neg", &[], "(-> Type Type)", "(fun ((X Type)) (-> X Nat))");
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (List.{0} (Neg T)) T)")])]);
    v.push(("nested_through_definition", reject_at(b, "T")));

    let mut b = base();
    b.def("MyList", &[], "(-> Type Type)", "(fun ((X Type)) (List.{0} X))");
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (MyList T) T)")])]);
    v.push(("nested_through_alias", reject_at(b, "T")));

    let mut b = base();
    b.ind(
        &[],
        1,
        &[("Pred", "(pi ((α Type)) Type)", &[("Pred.mk", "(pi ((α Type)) (-> (-> α Nat) (Pred α)))")])],
    );
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (Pred T) T)")])]);
    v.push(("nested_negative_parameter_use", reject_at(b, "T")));

    let mut b = base();
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(pi ((k Nat)) (-> (List.{0} (Vec T k)) T))")])]);
    v.push(("nested_parameters_with_locals", reject_at(b, "T")));

    // Ph (α : Type) (k : Nat) | mk : Ph α k: the parameters disappear from
    // the auxiliary block.
    let ph = |b: &mut Builder| {
        b.ind(
            &[],
            2,
            &[("Ph", "(pi ((α Type)) (-> Nat Type))", &[("Ph.mk", "(pi ((α Type) (k Nat)) (Ph α k))")])],
        );
    };
    let mut b = base();
    ph(&mut b);
    b.ind(&[], 0, &[("E", "Type", &[("E.mk", "(-> (Ph E (Nat.succ Nat)) E)")])]);
    v.push(("nested_dropped_ill_typed", reject_at(b, "E")));

    let mut b = base();
    ph(&mut b);
    b.ind(
        &[],
        1,
        &[("E", "(-> Nat Type)", &[("E.mk", "(pi ((k Nat)) (-> (Ph (E Nat.zero) Nat.zero) (E k)))")])],
    );
    v.push(("nested_dropped_nonuniform", reject_at(b, "E")));

    let mut b = base();
    ph(&mut b);
    b.ind(&[], 1, &[("E", "(-> Nat Type)", &[("E.mk", "(pi ((k Nat)) (-> (Ph (E k) Nat.zero) (E k)))")])]);
    b.def(
        "eUse",
        &[],
        "(pi ((k Nat)) (-> (Ph (E k) Nat.zero) Nat))",
        "(fun ((k Nat) (p (Ph (E k) Nat.zero))) \
           (E.rec_1.{1} k (fun ((e (E k))) Nat) (fun ((p (Ph (E k) Nat.zero))) Nat) \
              (fun ((p (Ph (E k) Nat.zero)) (ih Nat)) ih) (Nat.succ Nat.zero) p))",
    );
    v.push(("nested_dropped_ok", b.finish("ACCEPT")));

    let mut b = base();
    b.ind(&[], 0, &[("T", "Type", &[("T.mk", "(-> (List.{1} T) T)")])]);
    v.push(("nested_universe_mismatch", reject_at(b, "T")));

    let mut b = base();
    b.ind(&[], 0, &[("T", "(Sort 2)", &[("T.mk", "(-> (List.{1} T) T)")])]);
    v.push(("nested_universe_one", b.finish("ACCEPT")));

    let mut b = base();
    b.ind(
        &[],
        0,
        &[("U", "Type", &[("U.mk", "(-> (List.{0} U) U)"), ("U.bad", "(-> _nested.List_1 U)")])],
    );
    v.push(("nested_unknown_aux", reject_at(b, "U")));

    let mut b = base();
    b.ax("_nested.List_1", &[], "Type");
    b.ind(
        &[],
        0,
        &[("U", "Type", &[("U.mk", "(-> (List.{0} U) U)"), ("U.other", "(-> _nested.List_1 U)")])],
    );
    v.push(("nested_user_aux_name", b.finish("ACCEPT")));

    let mut b = base();
    b.ax("V.rec_1", &[], "Type");
    b.ind(&[], 0, &[("V", "Type", &[("V.mk", "(-> (List.{0} V) V)")])]);
    v.push(("nested_rec_name_taken", reject_at(b, "V")));

    let mut b = base();
    b.ind(&[], 0, &[("V", "Type", &[("V.mk", "(-> (List.{0} V) V)"), ("V.rec_1", "V")])]);
    v.push(("nested_rec_name_ctor", reject_at(b, "V")));

    // A nested proposition: `Or2 P True2`.
    let mut b = base();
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
    v.push(("nested_prop", b.finish("ACCEPT")));

    // A nested type whose auxiliary recursor is used by a later block.
    let mut b = base();
    b.ind(&[], 0, &[("A", "Type", &[("A.mk", "(-> (List.{0} A) A)")])]);
    b.ind(&[], 0, &[("B", "Type", &[("B.mk", "(-> (List.{0} B) (List.{0} A) B)")])]);
    v.push(("nested_two_blocks", b.finish("ACCEPT")));

    v
}

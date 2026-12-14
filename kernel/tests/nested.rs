//! Nested inductive types (Lean 4's `elim_nested_inductive`): acceptance,
//! the exact shape of the generated recursors, iota reduction through the
//! auxiliary recursors, and rejection of invalid nestings.

use kernel::env::{ConstantInfo, InductiveVal, RecursorVal};
use kernel::{BinderInfo, Constructor, Declaration, Environment, Expr, InductiveDecl, InductiveType, Level, Name, TypeChecker};

fn n(s: &str) -> Name {
    Name::from(s)
}
fn b(i: u32) -> Expr {
    Expr::bvar(i)
}
fn c(s: &str) -> Expr {
    Expr::cnst(n(s), Vec::<Level>::new())
}
fn cl(s: &str, ls: Vec<Level>) -> Expr {
    Expr::cnst(n(s), ls)
}
fn app(f: Expr, args: &[Expr]) -> Expr {
    Expr::apps(f, args.iter().cloned())
}
fn pi(x: &str, t: Expr, body: Expr) -> Expr {
    Expr::pi(n(x), BinderInfo::Default, t, body)
}
fn lam(x: &str, t: Expr, body: Expr) -> Expr {
    Expr::lam(n(x), BinderInfo::Default, t, body)
}
fn arr(a: Expr, b: Expr) -> Expr {
    Expr::arrow(a, b)
}
fn sort(l: Level) -> Expr {
    Expr::sort(l)
}
fn ty() -> Expr {
    sort(Level::one())
}
fn lp(s: &str) -> Level {
    Level::param(n(s))
}
fn z() -> Level {
    Level::zero()
}
fn nat() -> Expr {
    c("Nat")
}
fn zero() -> Expr {
    c("Nat.zero")
}
fn succ(e: Expr) -> Expr {
    Expr::app(c("Nat.succ"), e)
}
fn num(k: usize) -> Expr {
    (0..k).fold(zero(), |e, _| succ(e))
}
fn add(a: Expr, b: Expr) -> Expr {
    app(c("add"), &[a, b])
}
/// `List.{0} α`, `Option.{0} α`, `Prod.{0,0} α β`.
fn list(a: Expr) -> Expr {
    Expr::app(cl("List", vec![z()]), a)
}
fn nil(a: Expr) -> Expr {
    Expr::app(cl("List.nil", vec![z()]), a)
}
fn cons(a: Expr, h: Expr, t: Expr) -> Expr {
    app(cl("List.cons", vec![z()]), &[a, h, t])
}
fn option(a: Expr) -> Expr {
    Expr::app(cl("Option", vec![z()]), a)
}
fn prod(a: Expr, b: Expr) -> Expr {
    app(cl("Prod", vec![z(), z()]), &[a, b])
}

/// `(type name, type, [(constructor name, constructor type)])`.
type TypeSpec<'a> = (&'a str, Expr, Vec<(&'a str, Expr)>);

fn ind(lps: &[&str], nparams: u32, types: Vec<TypeSpec>) -> Declaration {
    Declaration::Inductive(InductiveDecl {
        lparams: lps.iter().map(|s| n(s)).collect(),
        nparams,
        types: types
            .into_iter()
            .map(|(name, t, ctors)| InductiveType {
                name: n(name),
                ty: t,
                ctors: ctors.into_iter().map(|(cn, ct)| Constructor { name: n(cn), ty: ct }).collect(),
            })
            .collect(),
    })
}
fn ind1(name: &str, t: Expr, ctors: Vec<(&str, Expr)>) -> Declaration {
    ind(&[], 0, vec![(name, t, ctors)])
}
fn ax(name: &str, t: Expr) -> Declaration {
    Declaration::Axiom { name: n(name), lparams: vec![], ty: t }
}
fn def(name: &str, t: Expr, v: Expr) -> Declaration {
    Declaration::Definition { name: n(name), lparams: vec![], ty: t, value: v, hint: None }
}

/// Nat, add, List, Option, Prod, Vec, False.
fn base() -> Environment {
    let mut env = Environment::new();
    env.add(ind1("Nat", ty(), vec![("Nat.zero", nat()), ("Nat.succ", arr(nat(), nat()))])).unwrap();
    // add m n := Nat.rec (fun _ => Nat) n (fun _ ih => succ ih) m
    let add_v = lam(
        "m",
        nat(),
        lam(
            "n",
            nat(),
            app(
                cl("Nat.rec", vec![Level::one()]),
                &[lam("x", nat(), nat()), b(0), lam("k", nat(), lam("ih", nat(), succ(b(0)))), b(1)],
            ),
        ),
    );
    env.add(def("add", arr(nat(), arr(nat(), nat())), add_v)).unwrap();

    let u = lp("u");
    let tu = sort(u.succ());
    let l = |a: Expr| Expr::app(cl("List", vec![u.clone()]), a);
    env.add(ind(
        &["u"],
        1,
        vec![(
            "List",
            pi("α", tu.clone(), tu.clone()),
            vec![
                ("List.nil", pi("α", tu.clone(), l(b(0)))),
                ("List.cons", pi("α", tu.clone(), pi("head", b(0), pi("tail", l(b(1)), l(b(2)))))),
            ],
        )],
    ))
    .unwrap();
    let o = |a: Expr| Expr::app(cl("Option", vec![u.clone()]), a);
    env.add(ind(
        &["u"],
        1,
        vec![(
            "Option",
            pi("α", tu.clone(), tu.clone()),
            vec![("Option.none", pi("α", tu.clone(), o(b(0)))), ("Option.some", pi("α", tu.clone(), pi("val", b(0), o(b(1)))))],
        )],
    ))
    .unwrap();
    let v = lp("v");
    let tv = sort(v.succ());
    let p = |a: Expr, bb: Expr| app(cl("Prod", vec![u.clone(), v.clone()]), &[a, bb]);
    env.add(ind(
        &["u", "v"],
        2,
        vec![(
            "Prod",
            pi("α", tu.clone(), pi("β", tv.clone(), sort(Level::max(&u, &v).succ()))),
            vec![("Prod.mk", pi("α", tu.clone(), pi("β", tv.clone(), pi("fst", b(1), pi("snd", b(1), p(b(3), b(2)))))))],
        )],
    ))
    .unwrap();
    // Vec (α : Type) : Nat → Type
    let vec_ = |a: Expr, k: Expr| app(c("Vec"), &[a, k]);
    env.add(ind(
        &[],
        1,
        vec![(
            "Vec",
            pi("α", ty(), arr(nat(), ty())),
            vec![
                ("Vec.nil", pi("α", ty(), vec_(b(0), zero()))),
                ("Vec.cons", pi("α", ty(), pi("k", nat(), pi("a", b(1), pi("v", vec_(b(2), b(1)), vec_(b(3), succ(b(2)))))))),
            ],
        )],
    ))
    .unwrap();
    env.add(ind1("False", Expr::prop(), vec![])).unwrap();
    env
}

fn rec<'e>(env: &'e Environment, s: &str) -> &'e RecursorVal {
    match env.get(&n(s)) {
        Some(ConstantInfo::Recursor(r)) => r,
        _ => panic!("no recursor {s}"),
    }
}
fn indv<'e>(env: &'e Environment, s: &str) -> &'e InductiveVal {
    match env.get(&n(s)) {
        Some(ConstantInfo::Inductive(r)) => r,
        _ => panic!("no inductive {s}"),
    }
}
fn reject(env: &Environment, d: Declaration) -> &'static str {
    let mut e = env.clone();
    match e.add(d) {
        Ok(()) => panic!("declaration unexpectedly accepted"),
        Err(err) => err.code(),
    }
}
fn no_aux_constants(env: &Environment) {
    for k in env.constants() {
        assert!(!k.name().to_string().starts_with("_nested"), "auxiliary constant {} leaked", k.name());
    }
}
/// `e` type-checks, has the type of `expected`, whnf changes it, and it is
/// definitionally equal to `expected`.
fn computes(env: &Environment, e: &Expr, expected: &Expr) {
    let mut tc = TypeChecker::new(env, &[]);
    let t = tc.infer(e).expect("term should type-check");
    let et = tc.infer(expected).expect("expected should type-check");
    assert!(tc.is_def_eq(&t, &et).unwrap(), "type mismatch: {t} vs {et}");
    assert_ne!(&tc.whnf(e).unwrap(), e, "no reduction happened");
    assert!(tc.is_def_eq(e, expected).unwrap(), "{e} should reduce to {expected}");
    assert!(!tc.is_def_eq(e, &succ(expected.clone())).unwrap());
}

// ---------------------------------------------------------------------------
// inductive Tree | node : List Tree → Tree

fn tree() -> Expr {
    c("Tree")
}
fn node(l: Expr) -> Expr {
    Expr::app(c("Tree.node"), l)
}
fn env_tree() -> Environment {
    let mut env = base();
    env.add(ind1("Tree", ty(), vec![("Tree.node", arr(list(tree()), tree()))])).unwrap();
    env
}

#[test]
fn tree_constants() {
    let env = env_tree();
    no_aux_constants(&env);
    let iv = indv(&env, "Tree");
    assert_eq!(iv.nnested, 1);
    assert!(iv.is_rec && !iv.is_prop && !iv.is_reflexive);
    assert_eq!(iv.all, vec![n("Tree")]);
    assert_eq!(iv.ctors, vec![n("Tree.node")]);
    // The constructor keeps the type the user wrote.
    assert_eq!(env.get(&n("Tree.node")).unwrap().ty(), &arr(list(tree()), tree()));
    assert!(env.structure_like(&n("Tree")).is_none());
    assert!(env.get(&n("Tree.rec_2")).is_none());

    let r = rec(&env, "Tree.rec");
    let r1 = rec(&env, "Tree.rec_1");
    for r in [r, r1] {
        assert_eq!(r.cval.lparams, vec![n("u")]);
        assert_eq!((r.nparams, r.nindices, r.nmotives, r.nminors), (0, 0, 2, 3));
        assert_eq!(r.all, vec![n("Tree")]);
        assert!(!r.k);
    }
    assert_eq!(r.induct, n("Tree"));
    assert_eq!(r1.induct, n("List"));
    assert_eq!(r.rules.iter().map(|x| x.ctor.clone()).collect::<Vec<_>>(), vec![n("Tree.node")]);
    assert_eq!(r1.rules.iter().map(|x| x.ctor.clone()).collect::<Vec<_>>(), vec![n("List.nil"), n("List.cons")]);
    assert_eq!(r1.rules.iter().map(|x| x.nfields).collect::<Vec<_>>(), vec![0, 2]);

    // What Lean 4 generates:
    // Tree.rec.{u} {motive_1 : Tree → Sort u} {motive_2 : List Tree → Sort u}
    //   (node : (a : List Tree) → motive_2 a → motive_1 (Tree.node a))
    //   (nil : motive_2 [])
    //   (cons : (head : Tree) → (tail : List Tree) → motive_1 head → motive_2 tail →
    //           motive_2 (head :: tail))
    //   (t : Tree) : motive_1 t
    // Tree.rec_1.{u} ... (t : List Tree) : motive_2 t
    let u = lp("u");
    let prefix = |major: Expr, result: Expr| {
        pi(
            "motive_1",
            arr(tree(), sort(u.clone())),
            pi(
                "motive_2",
                arr(list(tree()), sort(u.clone())),
                pi(
                    "node",
                    pi("a", list(tree()), pi("a_ih", Expr::app(b(1), b(0)), Expr::app(b(3), node(b(1))))),
                    pi(
                        "nil",
                        Expr::app(b(1), nil(tree())),
                        pi(
                            "cons",
                            pi(
                                "head",
                                tree(),
                                pi(
                                    "tail",
                                    list(tree()),
                                    pi(
                                        "head_ih",
                                        Expr::app(b(5), b(1)),
                                        pi("tail_ih", Expr::app(b(5), b(1)), Expr::app(b(6), cons(tree(), b(3), b(2)))),
                                    ),
                                ),
                            ),
                            pi("t", major, result),
                        ),
                    ),
                ),
            ),
        )
    };
    assert_eq!(r.cval.ty, prefix(tree(), Expr::app(b(5), b(0))), "got {}", r.cval.ty);
    assert_eq!(r1.cval.ty, prefix(list(tree()), Expr::app(b(4), b(0))), "got {}", r1.cval.ty);

    // Rules (as Lean): the IH calls go through Tree.rec / Tree.rec_1.
    let ms = [b(4), b(3), b(2), b(1), b(0)]; // motive_1 motive_2 node nil cons (under 5 binders)
    let shift = |k: u32| ms.iter().map(|e| Expr::bvar(e_idx(e) + k)).collect::<Vec<_>>();
    fn e_idx(e: &Expr) -> u32 {
        match e.kind() {
            kernel::ExprKind::BVar(i) => *i,
            _ => unreachable!(),
        }
    }
    let r_rec = |k: u32, major: Expr| app(cl("Tree.rec", vec![u.clone()]), &[shift(k), vec![major]].concat());
    let r_rec1 = |k: u32, major: Expr| app(cl("Tree.rec_1", vec![u.clone()]), &[shift(k), vec![major]].concat());
    let strip = |mut e: &Expr, k: usize| {
        for _ in 0..k {
            match e.kind() {
                kernel::ExprKind::Lam(_, _, _, body) => e = body,
                _ => panic!("expected a lambda"),
            }
        }
        e.clone()
    };
    // node rule: fun ms a => node a (Tree.rec_1 ms a)
    assert_eq!(strip(&r.rules[0].rhs, 6), app(b(3), &[b(0), r_rec1(1, b(0))]));
    // nil rule: fun ms => nil
    assert_eq!(strip(&r1.rules[0].rhs, 5), b(1));
    // cons rule: fun ms head tail => cons head tail (Tree.rec ms head) (Tree.rec_1 ms tail)
    assert_eq!(strip(&r1.rules[1].rhs, 7), app(b(2), &[b(1), b(0), r_rec(2, b(1)), r_rec1(2, b(0))]));
}

fn tree_size(major: Expr, rec_name: &str) -> Expr {
    let m1 = lam("t", tree(), nat());
    let m2 = lam("l", list(tree()), nat());
    let node_m = lam("a", list(tree()), lam("ih", nat(), succ(b(0))));
    let cons_m = lam("h", tree(), lam("t", list(tree()), lam("ih1", nat(), lam("ih2", nat(), add(b(1), b(0))))));
    app(cl(rec_name, vec![Level::one()]), &[m1, m2, node_m, zero(), cons_m, major])
}

#[test]
fn tree_iota() {
    let env = env_tree();
    let leaf = node(nil(tree()));
    let two = cons(tree(), leaf.clone(), cons(tree(), leaf.clone(), nil(tree())));
    let t = node(two.clone());
    computes(&env, &tree_size(leaf.clone(), "Tree.rec"), &num(1));
    computes(&env, &tree_size(t.clone(), "Tree.rec"), &num(3));
    computes(&env, &tree_size(two, "Tree.rec_1"), &num(2));
    computes(&env, &tree_size(node(cons(tree(), t, nil(tree()))), "Tree.rec"), &num(4));
    // Stuck on a variable; the rule for List.cons does not fire on List.nil.
    let mut env2 = env.clone();
    env2.add(ax("l", list(tree()))).unwrap();
    let mut tc = TypeChecker::new(&env2, &[]);
    let e = tree_size(c("l"), "Tree.rec_1");
    tc.infer(&e).unwrap();
    assert_eq!(tc.whnf(&e).unwrap(), e);
}

// ---------------------------------------------------------------------------
// Option / Prod nesting: inductive R | leaf : Nat → R | node : Option (Prod R R) → R

fn r_() -> Expr {
    c("R")
}

#[test]
fn rose_option_prod() {
    let mut env = base();
    env.add(ind1("R", ty(), vec![("R.leaf", arr(nat(), r_())), ("R.node", arr(option(prod(r_(), r_())), r_()))])).unwrap();
    no_aux_constants(&env);
    assert_eq!(indv(&env, "R").nnested, 2);
    let r1 = rec(&env, "R.rec_1");
    let r2 = rec(&env, "R.rec_2");
    assert_eq!((r1.induct.clone(), r2.induct.clone()), (n("Option"), n("Prod")));
    assert_eq!((r1.nmotives, r1.nminors), (3, 5));
    assert_eq!(r2.rules[0].ctor, n("Prod.mk"));
    assert!(env.get(&n("R.rec_3")).is_none());

    // leaves: leaf ↦ 1, none ↦ 0, some ↦ ih, mk ↦ ih1 + ih2
    let opt = option(prod(r_(), r_()));
    let pr = prod(r_(), r_());
    let args = |major: Expr| {
        vec![
            lam("t", r_(), nat()),
            lam("o", opt.clone(), nat()),
            lam("p", pr.clone(), nat()),
            lam("k", nat(), num(1)),
            lam("o", opt.clone(), lam("ih", nat(), b(0))),
            zero(),
            lam("p", pr.clone(), lam("ih", nat(), b(0))),
            lam("a", r_(), lam("b", r_(), lam("i", nat(), lam("j", nat(), add(b(1), b(0)))))),
            major,
        ]
    };
    let leaves = |rn: &str, major: Expr| app(cl(rn, vec![Level::one()]), &args(major));
    let leaf = Expr::app(c("R.leaf"), zero());
    let mkp = |a: Expr, bb: Expr| app(cl("Prod.mk", vec![z(), z()]), &[r_(), r_(), a, bb]);
    let some = |p: Expr| app(cl("Option.some", vec![z()]), &[pr.clone(), p]);
    let none = Expr::app(cl("Option.none", vec![z()]), pr.clone());
    let t1 = Expr::app(c("R.node"), some(mkp(leaf.clone(), leaf.clone())));
    let t2 = Expr::app(c("R.node"), some(mkp(t1.clone(), Expr::app(c("R.node"), none.clone()))));
    computes(&env, &leaves("R.rec", t1.clone()), &num(2));
    computes(&env, &leaves("R.rec", t2), &num(2));
    computes(&env, &leaves("R.rec_1", none), &num(0));
    computes(&env, &leaves("R.rec_2", mkp(t1, leaf)), &num(3));

    // Structure eta in iota, keyed on `induct = Prod` (as Lean's
    // `get_major_induct`): R.rec_2 on a variable p reduces through
    // `Prod.mk p.1 p.2`.
    env.add(ax("p", pr.clone())).unwrap();
    let e = leaves("R.rec_2", c("p"));
    let p0 = Expr::proj(n("Prod"), 0, c("p"));
    let p1 = Expr::proj(n("Prod"), 1, c("p"));
    let expected = add(leaves("R.rec", p0), leaves("R.rec", p1));
    let mut tc = TypeChecker::new(&env, &[]);
    tc.infer(&e).unwrap();
    assert_ne!(tc.whnf(&e).unwrap(), e);
    assert!(tc.is_def_eq(&e, &expected).unwrap());
}

// ---------------------------------------------------------------------------
// Two levels: inductive T2 | mk : List (List T2) → T2

#[test]
fn two_levels() {
    let mut env = base();
    let t2 = c("T2");
    env.add(ind1("T2", ty(), vec![("T2.mk", arr(list(list(t2.clone())), t2.clone()))])).unwrap();
    no_aux_constants(&env);
    assert_eq!(indv(&env, "T2").nnested, 2);
    let r1 = rec(&env, "T2.rec_1");
    let r2 = rec(&env, "T2.rec_2");
    assert_eq!((r1.induct.clone(), r2.induct.clone()), (n("List"), n("List")));
    assert_eq!((r1.nmotives, r1.nminors), (3, 5));
    // Major premises: List (List T2) and List T2.
    let major_ty = |r: &RecursorVal| {
        let mut t = &r.cval.ty;
        for _ in 0..r.major_idx() {
            t = match t.kind() {
                kernel::ExprKind::Pi(_, _, _, body) => body,
                _ => panic!(),
            };
        }
        match t.kind() {
            kernel::ExprKind::Pi(_, _, dom, _) => dom.clone(),
            _ => panic!(),
        }
    };
    assert_eq!(major_ty(r1), list(list(t2.clone())));
    assert_eq!(major_ty(r2), list(t2.clone()));

    // Count the nodes.
    let ll = list(list(t2.clone()));
    let l = list(t2.clone());
    let args = |major: Expr| {
        vec![
            lam("t", t2.clone(), nat()),
            lam("x", ll.clone(), nat()),
            lam("x", l.clone(), nat()),
            lam("a", ll.clone(), lam("ih", nat(), succ(b(0)))),
            zero(),
            lam("h", l.clone(), lam("t", ll.clone(), lam("i", nat(), lam("j", nat(), add(b(1), b(0)))))),
            zero(),
            lam("h", t2.clone(), lam("t", l.clone(), lam("i", nat(), lam("j", nat(), add(b(1), b(0)))))),
            major,
        ]
    };
    let leaf = Expr::app(c("T2.mk"), nil(l.clone()));
    let inner = cons(t2.clone(), leaf.clone(), cons(t2.clone(), leaf.clone(), nil(t2.clone())));
    let t = Expr::app(c("T2.mk"), cons(l.clone(), inner.clone(), cons(l.clone(), nil(t2.clone()), nil(l.clone()))));
    computes(&env, &app(cl("T2.rec", vec![Level::one()]), &args(t)), &num(3));
    computes(&env, &app(cl("T2.rec_2", vec![Level::one()]), &args(inner)), &num(2));
}

// ---------------------------------------------------------------------------
// Nested + mutual block: mutual A | a0 : A | a1 : List B → A ; B | b : A → B

#[test]
fn nested_mutual_block() {
    let mut env = base();
    env.add(ind(
        &[],
        0,
        vec![
            ("A", ty(), vec![("A.a0", c("A")), ("A.a1", arr(list(c("B")), c("A")))]),
            ("B", ty(), vec![("B.b", arr(c("A"), c("B")))]),
        ],
    ))
    .unwrap();
    no_aux_constants(&env);
    for s in ["A", "B"] {
        let iv = indv(&env, s);
        assert_eq!((iv.nnested, iv.all.clone()), (1, vec![n("A"), n("B")]));
    }
    // Auxiliary recursors are named after the first type of the block.
    let r1 = rec(&env, "A.rec_1");
    assert!(env.get(&n("B.rec_1")).is_none());
    assert_eq!((r1.induct.clone(), r1.nmotives, r1.nminors), (n("List"), 3, 5));
    assert_eq!(rec(&env, "B.rec").all, vec![n("A"), n("B")]);

    // count constructors of a value of B
    let lb = list(c("B"));
    let args = |major: Expr| {
        vec![
            lam("x", c("A"), nat()),
            lam("x", c("B"), nat()),
            lam("x", lb.clone(), nat()),
            num(1),
            lam("l", lb.clone(), lam("ih", nat(), succ(b(0)))),
            lam("a", c("A"), lam("ih", nat(), succ(b(0)))),
            zero(),
            lam("h", c("B"), lam("t", lb.clone(), lam("i", nat(), lam("j", nat(), add(b(1), b(0)))))),
            major,
        ]
    };
    let bb = Expr::app(c("B.b"), c("A.a0"));
    let a = Expr::app(c("A.a1"), cons(c("B"), bb.clone(), cons(c("B"), bb.clone(), nil(c("B")))));
    computes(&env, &app(cl("B.rec", vec![Level::one()]), &args(Expr::app(c("B.b"), a))), &num(6));
}

// ---------------------------------------------------------------------------
// Nesting through a mutual block J: EvenL / OddL

#[test]
fn nested_through_mutual_j() {
    let mut env = base();
    let even = |a: Expr| Expr::app(c("EvenL"), a);
    let odd = |a: Expr| Expr::app(c("OddL"), a);
    env.add(ind(
        &[],
        1,
        vec![
            (
                "EvenL",
                pi("α", ty(), ty()),
                vec![
                    ("EvenL.nil", pi("α", ty(), even(b(0)))),
                    ("EvenL.cons", pi("α", ty(), pi("x", b(0), pi("xs", odd(b(1)), even(b(2)))))),
                ],
            ),
            ("OddL", pi("α", ty(), ty()), vec![("OddL.cons", pi("α", ty(), pi("x", b(0), pi("xs", even(b(1)), odd(b(2))))))]),
        ],
    ))
    .unwrap();
    let t3 = c("T3");
    env.add(ind1("T3", ty(), vec![("T3.mk", arr(even(t3.clone()), t3.clone()))])).unwrap();
    no_aux_constants(&env);
    assert_eq!(indv(&env, "T3").nnested, 2);
    assert_eq!(rec(&env, "T3.rec_1").induct, n("EvenL"));
    assert_eq!(rec(&env, "T3.rec_2").induct, n("OddL"));
    assert_eq!(rec(&env, "T3.rec_2").rules[0].ctor, n("OddL.cons"));
    assert_eq!((rec(&env, "T3.rec").nmotives, rec(&env, "T3.rec").nminors), (3, 4));

    // count T3 nodes
    let (e3, o3) = (even(t3.clone()), odd(t3.clone()));
    let args = |major: Expr| {
        vec![
            lam("x", t3.clone(), nat()),
            lam("x", e3.clone(), nat()),
            lam("x", o3.clone(), nat()),
            lam("e", e3.clone(), lam("ih", nat(), succ(b(0)))),
            zero(),
            lam("x", t3.clone(), lam("xs", o3.clone(), lam("i", nat(), lam("j", nat(), add(b(1), b(0)))))),
            lam("x", t3.clone(), lam("xs", e3.clone(), lam("i", nat(), lam("j", nat(), add(b(1), b(0)))))),
            major,
        ]
    };
    let enil = Expr::app(c("EvenL.nil"), t3.clone());
    let leaf = Expr::app(c("T3.mk"), enil.clone());
    let ocons = app(c("OddL.cons"), &[t3.clone(), leaf.clone(), enil]);
    let t = Expr::app(c("T3.mk"), app(c("EvenL.cons"), &[t3.clone(), leaf, ocons]));
    computes(&env, &app(cl("T3.rec", vec![Level::one()]), &args(t)), &num(3));
}

// ---------------------------------------------------------------------------
// Universe-polymorphic, parametric: PTree.{u} (α : Type u) | node : α → List (PTree α) → PTree α

#[test]
fn parametric_universe_polymorphic() {
    let mut env = base();
    let u = lp("u");
    let tu = sort(u.succ());
    let pt = |a: Expr| Expr::app(cl("PTree", vec![u.clone()]), a);
    env.add(ind(
        &["u"],
        1,
        vec![(
            "PTree",
            pi("α", tu.clone(), tu.clone()),
            vec![("PTree.node", pi("α", tu.clone(), pi("x", b(0), pi("cs", Expr::app(cl("List", vec![u.clone()]), pt(b(1))), pt(b(2))))))],
        )],
    ))
    .unwrap();
    no_aux_constants(&env);
    let r1 = rec(&env, "PTree.rec_1");
    assert_eq!(r1.cval.lparams, vec![n("u_1"), n("u")]);
    assert_eq!((r1.nparams, r1.nmotives, r1.nminors), (1, 2, 3));

    // sum of the labels of a PTree Nat
    let ptn = Expr::app(cl("PTree", vec![z()]), nat());
    let lpt = list(ptn.clone());
    let args = |major: Expr| {
        vec![
            nat(),
            lam("t", ptn.clone(), nat()),
            lam("l", lpt.clone(), nat()),
            lam("x", nat(), lam("cs", lpt.clone(), lam("ih", nat(), add(b(2), b(0))))),
            zero(),
            lam("h", ptn.clone(), lam("t", lpt.clone(), lam("i", nat(), lam("j", nat(), add(b(1), b(0)))))),
            major,
        ]
    };
    let mk = |x: Expr, cs: Expr| app(cl("PTree.node", vec![z()]), &[nat(), x, cs]);
    let leaf = |x: Expr| mk(x, nil(ptn.clone()));
    let t = mk(num(1), cons(ptn.clone(), leaf(num(2)), cons(ptn.clone(), leaf(num(3)), nil(ptn.clone()))));
    computes(&env, &app(cl("PTree.rec", vec![Level::one(), z()]), &args(t)), &num(6));
}

// ---------------------------------------------------------------------------
// Nested occurrence in the codomain of a function field (reflexive):
// inductive F | leaf : F | mk : (Nat → List F) → F

#[test]
fn nested_reflexive() {
    let mut env = base();
    let f = c("F");
    env.add(ind1("F", ty(), vec![("F.leaf", f.clone()), ("F.mk", arr(arr(nat(), list(f.clone())), f.clone()))])).unwrap();
    assert!(indv(&env, "F").is_reflexive);
    // Count the nodes reachable through argument 0.
    let lf = list(f.clone());
    let args = |major: Expr| {
        vec![
            lam("x", f.clone(), nat()),
            lam("x", lf.clone(), nat()),
            num(1),
            lam("g", arr(nat(), lf.clone()), lam("ih", arr(nat(), nat()), succ(Expr::app(b(0), zero())))),
            zero(),
            lam("h", f.clone(), lam("t", lf.clone(), lam("i", nat(), lam("j", nat(), add(b(1), b(0)))))),
            major,
        ]
    };
    let leaf = c("F.leaf");
    let g = lam("k", nat(), cons(f.clone(), leaf.clone(), cons(f.clone(), leaf, nil(f.clone()))));
    computes(&env, &app(cl("F.rec", vec![Level::one()]), &args(Expr::app(c("F.mk"), g))), &num(3));
}

// ---------------------------------------------------------------------------
// Names

#[test]
fn names_of_nested_constants() {
    // A user constant that looks like an auxiliary name is left alone.
    let mut env = base();
    env.add(ax("_nested.List_1", ty())).unwrap();
    env.add(ind1(
        "T",
        ty(),
        vec![("T.mk", arr(list(c("T")), c("T"))), ("T.other", arr(c("_nested.List_1"), c("T")))],
    ))
    .unwrap();
    assert_eq!(env.get(&n("T.other")).unwrap().ty(), &arr(c("_nested.List_1"), c("T")));
    assert_eq!(rec(&env, "T.rec").rules[1].nfields, 1);
    assert_eq!(rec(&env, "T.rec_1").induct, n("List"));

    // A reference to an auxiliary type that does not exist is unknown.
    let base = base();
    let d = ind1("U", ty(), vec![("U.mk", arr(list(c("U")), c("U"))), ("U.bad", arr(c("_nested.List_1"), c("U")))]);
    assert_eq!(reject(&base, d), "UnknownConstant");

    // I.rec_k must be fresh.
    let mut e2 = base.clone();
    e2.add(ax("V.rec_1", ty())).unwrap();
    assert_eq!(reject(&e2, ind1("V", ty(), vec![("V.mk", arr(list(c("V")), c("V")))])), "AlreadyDeclared");
    let d = ind1("V", ty(), vec![("V.mk", arr(list(c("V")), c("V"))), ("V.rec_1", c("V"))]);
    assert_eq!(reject(&base, d), "AlreadyDeclared");
}

// ---------------------------------------------------------------------------
// Rejections

#[test]
fn reject_negative_nested() {
    let env = base();
    // node : (List Tree → Nat) → Tree
    let d = ind1("Tree", ty(), vec![("Tree.node", arr(arr(list(tree()), nat()), tree()))]);
    assert_eq!(reject(&env, d), "NonPositive");
    // node : List (Tree → Nat) → Tree
    let d = ind1("Tree", ty(), vec![("Tree.node", arr(list(arr(tree(), nat())), tree()))]);
    assert_eq!(reject(&env, d), "NonPositive");
}

#[test]
fn reject_nested_in_index() {
    let mut env = base();
    // IdxF : Type → Type | mk : IdxF Nat  (no parameters: T in the index)
    env.add(ind1("IdxF", arr(ty(), ty()), vec![("IdxF.mk", Expr::app(c("IdxF"), nat()))])).unwrap();
    let d = ind1("T", ty(), vec![("T.mk", arr(Expr::app(c("IdxF"), c("T")), c("T")))]);
    assert_eq!(reject(&env, d), "NonPositive");
    // J2 (α : Type) : Type → Type | mk : J2 α Nat
    env.add(ind(&[], 1, vec![("J2", pi("α", ty(), arr(ty(), ty())), vec![("J2.mk", pi("α", ty(), app(c("J2"), &[b(0), nat()])))])]))
        .unwrap();
    // nested in the parameter *and* the index
    let d = ind1("T", ty(), vec![("T.mk", arr(app(c("J2"), &[c("T"), c("T")]), c("T")))]);
    assert_eq!(reject(&env, d), "NonPositive");
    // only in the index
    let d = ind1("T", ty(), vec![("T.mk", arr(app(c("J2"), &[nat(), c("T")]), c("T")))]);
    assert_eq!(reject(&env, d), "NonPositive");
}

#[test]
fn reject_nested_through_definitions() {
    let mut env = base();
    // Neg X := X → Nat hides a negative occurrence inside List's parameter.
    env.add(def("Neg", arr(ty(), ty()), lam("X", ty(), arr(b(0), nat())))).unwrap();
    let d = ind1("T", ty(), vec![("T.mk", arr(list(Expr::app(c("Neg"), c("T"))), c("T")))]);
    assert_eq!(reject(&env, d), "NonPositive");
    // MyList := List: nesting must be syntactic, as in Lean.
    env.add(def("MyList", arr(ty(), ty()), lam("X", ty(), list(b(0))))).unwrap();
    let d = ind1("T", ty(), vec![("T.mk", arr(Expr::app(c("MyList"), c("T")), c("T")))]);
    assert_eq!(reject(&env, d), "NonPositive");
}

#[test]
fn reject_nested_negative_parameter_use() {
    let mut env = base();
    // Pred (α : Type) | mk : (α → Nat) → Pred α  — fine on its own ...
    env.add(ind(&[], 1, vec![("Pred", pi("α", ty(), ty()), vec![("Pred.mk", pi("α", ty(), arr(arr(b(0), nat()), Expr::app(c("Pred"), b(0)))))])]))
        .unwrap();
    // ... but nesting T in it puts T to the left of an arrow.
    let d = ind1("T", ty(), vec![("T.mk", arr(Expr::app(c("Pred"), c("T")), c("T")))]);
    assert_eq!(reject(&env, d), "NonPositive");
}

#[test]
fn reject_nested_parameters_with_locals() {
    let env = base();
    // mk : (k : Nat) → List (Vec T k) → T
    let d = ind1("T", ty(), vec![("T.mk", pi("k", nat(), arr(list(app(c("Vec"), &[c("T"), b(0)])), c("T"))))]);
    assert_eq!(reject(&env, d), "NonPositive");
}

#[test]
fn reject_dropped_parameters() {
    let mut env = base();
    // Ph (α : Type) (k : Nat) | mk : Ph α k  — the constructor uses no parameter,
    // so `Ds` vanish from the auxiliary block.
    env.add(ind(
        &[],
        2,
        vec![("Ph", pi("α", ty(), arr(nat(), ty())), vec![("Ph.mk", pi("α", ty(), pi("k", nat(), app(c("Ph"), &[b(1), b(0)]))))])],
    ))
    .unwrap();
    // Ill-typed dropped parameter: Ph E (Nat.succ Nat).
    let d = ind1("E", ty(), vec![("E.mk", arr(app(c("Ph"), &[c("E"), succ(nat())]), c("E")))]);
    assert_eq!(reject(&env, d), "AppTypeMismatch");
    // Non-uniform occurrence in a dropped parameter: E (k : Nat) | mk : Ph (E 0) 0 → E k.
    let e_ = |a: Expr| Expr::app(c("E"), a);
    let d = ind(&[], 1, vec![("E", arr(nat(), ty()), vec![("E.mk", pi("k", nat(), arr(app(c("Ph"), &[e_(zero()), zero()]), e_(b(0)))))])]);
    assert_eq!(reject(&env, d), "BadConstructor");
    // The well-formed version is accepted and gets an auxiliary recursor.
    let d = ind(&[], 1, vec![("E", arr(nat(), ty()), vec![("E.mk", pi("k", nat(), arr(app(c("Ph"), &[e_(b(0)), zero()]), e_(b(0)))))])]);
    env.add(d).unwrap();
    assert_eq!(rec(&env, "E.rec_1").rules[0].ctor, n("Ph.mk"));
    assert_eq!(rec(&env, "E.rec_1").rules[0].nfields, 0);
}

#[test]
fn reject_nested_universe_mismatch() {
    let env = base();
    // List.{1} T for T : Type is ill-typed.
    let d = ind1("T", ty(), vec![("T.mk", arr(Expr::app(cl("List", vec![Level::one()]), c("T")), c("T")))]);
    assert_eq!(reject(&env, d), "AppTypeMismatch");
    // T : Type 1 nested in List.{1}: the auxiliary type lives in Type 1, fine.
    let mut env2 = env.clone();
    let t1 = sort(Level::of_nat(2));
    env2.add(ind1("T", t1, vec![("T.mk", arr(Expr::app(cl("List", vec![Level::one()]), c("T")), c("T")))])).unwrap();
    assert_eq!(rec(&env2, "T.rec_1").induct, n("List"));
}

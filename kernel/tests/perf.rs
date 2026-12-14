//! Timing of a large synthetic environment. Ignored by default; run with
//! `cargo test -p prover-kernel --release --test perf -- --ignored --nocapture`.

use kernel::nat::NatOp;
use kernel::{BinderInfo, Constructor, Declaration, Environment, Expr, InductiveDecl, InductiveType, Level, Name};
use num_bigint::BigUint;
use std::time::Instant;

fn n(s: &str) -> Name {
    Name::from(s)
}
fn c(s: &str) -> Expr {
    Expr::cnst(n(s), Vec::<Level>::new())
}
fn nat() -> Expr {
    c("Nat")
}
fn lit(k: u64) -> Expr {
    Expr::nat_lit(BigUint::from(k))
}
fn lam(x: &str, t: Expr, b: Expr) -> Expr {
    Expr::lam(n(x), BinderInfo::Default, t, b)
}
fn pi(x: &str, t: Expr, b: Expr) -> Expr {
    Expr::pi(n(x), BinderInfo::Default, t, b)
}
fn call(f: &str, args: &[Expr]) -> Expr {
    Expr::apps(c(f), args.iter().cloned())
}
fn ind(lparams: Vec<Name>, nparams: u32, types: Vec<InductiveType>) -> Declaration {
    Declaration::Inductive(InductiveDecl { lparams, nparams, types })
}
fn def(name: &str, ty: Expr, value: Expr) -> Declaration {
    Declaration::Definition { name: n(name), lparams: vec![], ty, value, hint: None }
}
fn thm(name: &str, ty: Expr, value: Expr) -> Declaration {
    Declaration::Theorem { name: n(name), lparams: vec![], ty, value }
}
/// `@Eq Nat a b` and `@Eq.refl Nat a`.
fn eq_nat(a: Expr, b: Expr) -> Expr {
    Expr::apps(Expr::cnst(n("Eq"), vec![Level::one()]), [nat(), a, b])
}
fn refl_nat(a: Expr) -> Expr {
    Expr::apps(Expr::cnst(n("Eq.refl"), vec![Level::one()]), [nat(), a])
}

fn base() -> Vec<Declaration> {
    let mut ds = vec![ind(
        vec![],
        0,
        vec![InductiveType {
            name: n("Nat"),
            ty: Expr::sort(Level::one()),
            ctors: vec![
                Constructor { name: n("Nat.zero"), ty: nat() },
                Constructor { name: n("Nat.succ"), ty: Expr::arrow(nat(), nat()) },
            ],
        }],
    )];
    let u = Level::param(n("u"));
    let alpha = Expr::bvar(0);
    let eq_ty = Expr::pi(
        n("α"),
        BinderInfo::Implicit,
        Expr::sort(u.clone()),
        pi("a", alpha.clone(), pi("b", Expr::bvar(1), Expr::prop())),
    );
    let refl_ty = Expr::pi(
        n("α"),
        BinderInfo::Implicit,
        Expr::sort(u.clone()),
        pi(
            "a",
            Expr::bvar(0),
            Expr::apps(Expr::cnst(n("Eq"), vec![u.clone()]), [Expr::bvar(1), Expr::bvar(0), Expr::bvar(0)]),
        ),
    );
    ds.push(ind(
        vec![n("u")],
        2,
        vec![InductiveType { name: n("Eq"), ty: eq_ty, ctors: vec![Constructor { name: n("Eq.refl"), ty: refl_ty }] }],
    ));
    ds.push(ind(
        vec![],
        0,
        vec![InductiveType {
            name: n("Bool"),
            ty: Expr::sort(Level::one()),
            ctors: vec![Constructor { name: n("Bool.false"), ty: c("Bool") }, Constructor { name: n("Bool.true"), ty: c("Bool") }],
        }],
    ));
    for op in NatOp::ALL {
        ds.push(def(&op.name().to_string(), op.ref_type(), op.ref_value()));
    }
    ds
}

/// 2000 definitions in a chain, each with a theorem checked by computation.
fn definitions(k: usize) -> Vec<Declaration> {
    let mut ds = Vec::new();
    let nn = Expr::arrow(nat(), nat());
    ds.push(def("d0", nn.clone(), lam("x", nat(), Expr::bvar(0))));
    for i in 1..k {
        // d_i x := let y := d_{i-1} x; Nat.add y 1
        let prev = format!("d{}", i - 1);
        let body = Expr::let_(n("y"), nat(), call(&prev, &[Expr::bvar(0)]), call("Nat.add", &[Expr::bvar(0), lit(1)]));
        ds.push(def(&format!("d{i}"), nn.clone(), lam("x", nat(), body)));
        if i % 10 == 0 {
            let lhs = call(&format!("d{i}"), &[lit(5)]);
            ds.push(thm(&format!("d{i}_spec"), eq_nat(lhs.clone(), lit(5 + i as u64)), refl_nat(lhs)));
        }
    }
    ds
}

/// Big-number arithmetic and unary (non-accelerated) arithmetic.
fn arithmetic() -> Vec<Declaration> {
    let mut ds = Vec::new();
    // slow.add: the reference body of Nat.add under another name (unary).
    let slow_add = NatOp::Add.ref_value();
    ds.push(def("slow.add", NatOp::Add.ref_type(), slow_add));
    for i in 0..20u64 {
        let lhs = call("slow.add", &[lit(1000 + i), lit(2000)]);
        ds.push(thm(&format!("slow{i}"), eq_nat(lhs.clone(), lit(3000 + i)), refl_nat(lhs)));
        let p = call("Nat.pow", &[lit(3), lit(4000 + i)]);
        let e = call("Nat.sub", &[call("Nat.mul", &[p.clone(), lit(7)]), call("Nat.add", &[p, lit(1)])]);
        let v: BigUint = BigUint::from(3u32).pow(4000 + i as u32) * 6u32 - 1u32;
        ds.push(thm(&format!("big{i}"), eq_nat(e.clone(), Expr::nat_lit(v)), refl_nat(e)));
    }
    ds
}

/// `blocks` mutual blocks of `width` types with `nctors` constructors each,
/// every constructor taking a field of each type of the block.
fn mutual_blocks(blocks: usize, width: usize, nctors: usize) -> Vec<Declaration> {
    let mut ds = Vec::new();
    for b in 0..blocks {
        let tn = |j: usize| format!("M{b}_{j}");
        let types = (0..width)
            .map(|j| InductiveType {
                name: n(&tn(j)),
                ty: pi("α", Expr::sort(Level::one()), Expr::sort(Level::one())),
                ctors: (0..nctors)
                    .map(|k| {
                        // (α : Type) → α → M_0 α → … → M_{w-1} α → M_j α
                        let mut fields: Vec<Expr> = vec![Expr::bvar(0)];
                        for t in 0..width {
                            fields.push(Expr::app(c(&tn(t)), Expr::bvar(fields.len() as u32)));
                        }
                        let res = Expr::app(c(&tn(j)), Expr::bvar(fields.len() as u32));
                        let body = fields.iter().rev().fold(res, |acc, f| pi("f", f.clone(), acc));
                        Constructor { name: n(&format!("{}.c{k}", tn(j))), ty: pi("α", Expr::sort(Level::one()), body) }
                    })
                    .collect(),
            })
            .collect();
        ds.push(ind(vec![], 1, types));
        // A structure with many fields, too.
        let sname = format!("S{b}");
        let nf = 30;
        let fields_ty = (0..nf).fold(c(&sname), |acc, _| pi("x", nat(), acc));
        ds.push(ind(
            vec![],
            0,
            vec![InductiveType {
                name: n(&sname),
                ty: Expr::sort(Level::one()),
                ctors: vec![Constructor { name: n(&format!("{sname}.mk")), ty: fields_ty }],
            }],
        ));
    }
    ds
}

/// Many small inductives added to an already big environment (the cost of
/// each should not grow with the environment).
fn small_inductives(k: usize) -> Vec<Declaration> {
    (0..k)
        .map(|i| {
            let t = format!("E{i}");
            let ctors = (0..4).map(|j| Constructor { name: n(&format!("{t}.c{j}")), ty: c(&t) }).collect();
            ind(vec![], 0, vec![InductiveType { name: n(&t), ty: Expr::sort(Level::one()), ctors }])
        })
        .collect()
}

fn run(label: &str, env: &mut Environment, ds: Vec<Declaration>) {
    let k = ds.len();
    let t = Instant::now();
    for d in ds {
        let name = d.name();
        if let Err(e) = env.add(d) {
            panic!("{label}: `{name}` rejected: {e}");
        }
    }
    eprintln!("{label:<28} {k:>5} decls  {:>9.1} ms", t.elapsed().as_secs_f64() * 1e3);
}

#[test]
#[ignore]
fn large_environment_timings() {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(|| {
            let total = Instant::now();
            let mut env = Environment::new();
            run("base (Nat, Eq, Nat ops)", &mut env, base());
            run("2000 definitions + rfl", &mut env, definitions(2000));
            run("arithmetic", &mut env, arithmetic());
            run("mutual blocks", &mut env, mutual_blocks(60, 8, 6));
            run("small inductives", &mut env, small_inductives(2000));
            eprintln!("{:<28} {:>5} consts {:>9.1} ms", "total", env.len(), total.elapsed().as_secs_f64() * 1e3);
        })
        .unwrap()
        .join()
        .unwrap();
}

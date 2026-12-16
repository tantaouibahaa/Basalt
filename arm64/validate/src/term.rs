//! Test vectors as kernel terms: `Arm64.runVector v` and
//! `Arm64.runFpVector v` for a vector of `arm64/VECTORS.md`, built from the
//! model's own constructors (`Arm64.Vector.mk`, `Arm64.Item.X`, ...) and
//! `BitVec.ofNat`. They are the terms `tactic/tests/arm64_model.rs` writes
//! as Lean source (`runVector ⟨…⟩`), and the kernel type-checks them in
//! [`crate::check::kernel_verdict`].

use basalt_arm64::vectors::{Item, Vector};
use kernel::{Expr, Level, Name};
use num_bigint::BigUint;

fn c(n: &str) -> Expr {
    Expr::cnst(Name::from(n), Vec::<Level>::new())
}

pub fn nat(n: u128) -> Expr {
    Expr::nat_lit(BigUint::from(n))
}

/// `BitVec.ofNat w v`.
pub fn bv(w: u32, v: u128) -> Expr {
    Expr::apps(c("BitVec.ofNat"), [nat(w as u128), nat(v)])
}

fn bv_ty(w: u32) -> Expr {
    Expr::app(c("BitVec"), nat(w as u128))
}

/// `[x₁, …, xₙ] : List ty` (every list here is over a type in `Type`).
fn list(ty: Expr, xs: Vec<Expr>) -> Expr {
    let lz = || vec![Level::zero()];
    let nil = Expr::app(Expr::cnst(Name::from("List.nil"), lz()), ty.clone());
    xs.into_iter().rev().fold(nil, |acc, x| Expr::apps(Expr::cnst(Name::from("List.cons"), lz()), [ty.clone(), x, acc]))
}

fn sys_name(r: &str) -> Result<Expr, String> {
    if basalt_arm64::vectors::SYSREGS.contains(&r) {
        Ok(c(&format!("Arm64.SysName.{r}")))
    } else {
        Err(format!("unknown system register {r}"))
    }
}

fn item(i: &Item) -> Result<Expr, String> {
    let n = |v: u64| nat(v as u128);
    Ok(match i {
        Item::X(r, v) => Expr::apps(c("Arm64.Item.X"), [n(*r as u64), bv(64, *v as u128)]),
        Item::Nzcv(v) => Expr::app(c("Arm64.Item.NZCV"), n(*v as u64)),
        Item::Daif(v) => Expr::app(c("Arm64.Item.DAIF"), n(*v as u64)),
        Item::El(v) => Expr::app(c("Arm64.Item.EL"), n(*v as u64)),
        Item::SpSel(v) => Expr::app(c("Arm64.Item.SPSEL"), n(*v as u64)),
        Item::Pc(v) => Expr::app(c("Arm64.Item.PC"), bv(64, *v as u128)),
        Item::Sys(r, v) => Expr::apps(c("Arm64.Item.SYS"), [sys_name(r)?, bv(64, *v as u128)]),
        Item::Mem(a, bytes) => Expr::apps(
            c("Arm64.Item.MEM"),
            [bv(64, *a as u128), list(c("Nat"), bytes.iter().map(|b| n(*b as u64)).collect())],
        ),
        Item::Q(..) => return Err("Q items are not core items".into()),
    })
}

fn item_name(s: &str) -> Result<Expr, String> {
    Ok(if let Some(r) = s.strip_prefix("SYS ") {
        Expr::app(c("Arm64.ItemName.SYS"), sys_name(r)?)
    } else if let Some(k) = s.strip_prefix('X') {
        let k: u128 = k.parse().map_err(|_| format!("bad item name {s}"))?;
        Expr::app(c("Arm64.ItemName.X"), nat(k))
    } else {
        match s {
            "NZCV" | "DAIF" | "EL" | "SPSEL" | "PC" => c(&format!("Arm64.ItemName.{s}")),
            _ => return Err(format!("bad item name {s}")),
        }
    })
}

/// Whether the vector is evaluated by `runFpVector` (it has `Q` items).
pub fn is_fp(v: &Vector) -> bool {
    v.pre.iter().chain(&v.post).any(|i| matches!(i, Item::Q(..)))
}

/// The core `Arm64.Vector` of a vector (its `Q` items left out).
pub fn vector(v: &Vector, reserved: &[String]) -> Result<Expr, String> {
    let core = |l: &[Item]| -> Result<Expr, String> {
        let xs = l.iter().filter(|i| !matches!(i, Item::Q(..))).map(item).collect::<Result<Vec<_>, _>>()?;
        Ok(list(c("Arm64.Item"), xs))
    };
    let insns = list(bv_ty(32), v.insns.iter().map(|(w, _)| bv(32, *w as u128)).collect());
    let res = reserved
        .iter()
        .filter_map(|r| r.strip_prefix('X'))
        .map(|k| k.parse::<u128>().map(nat).map_err(|_| format!("bad reserved register {k}")))
        .collect::<Result<Vec<_>, _>>()?;
    let unchecked = v.unchecked.iter().map(|(n, _)| item_name(n)).collect::<Result<Vec<_>, _>>()?;
    Ok(Expr::apps(
        c("Arm64.Vector.mk"),
        [insns, list(c("Nat"), res), core(&v.pre)?, core(&v.post)?, list(c("Arm64.ItemName"), unchecked)],
    ))
}

/// The `Arm64.FpVector` of a vector with `Q` items.
pub fn fp_vector(v: &Vector, reserved: &[String]) -> Result<Expr, String> {
    let pair_ty = Expr::apps(Expr::cnst(Name::from("Prod"), vec![Level::zero(), Level::zero()]), [c("Nat"), bv_ty(128)]);
    let qs = |l: &[Item]| -> Expr {
        let xs = l
            .iter()
            .filter_map(|i| match i {
                Item::Q(n, x) => Some(Expr::apps(
                    Expr::cnst(Name::from("Prod.mk"), vec![Level::zero(), Level::zero()]),
                    [c("Nat"), bv_ty(128), nat(*n as u128), bv(128, *x)],
                )),
                _ => None,
            })
            .collect();
        list(pair_ty.clone(), xs)
    };
    Ok(Expr::apps(c("Arm64.FpVector.mk"), [vector(v, reserved)?, qs(&v.pre), qs(&v.post)]))
}

/// `Arm64.runVector v` or `Arm64.runFpVector v`: `Bool.true` iff the model
/// agrees with the vector.
pub fn run_term(v: &Vector, reserved: &[String]) -> Result<Expr, String> {
    Ok(if is_fp(v) {
        Expr::app(c("Arm64.runFpVector"), fp_vector(v, reserved)?)
    } else {
        Expr::app(c("Arm64.runVector"), vector(v, reserved)?)
    })
}

/// `Arm64.vectorDiffs v` (core vectors): the codes of the items on which
/// the model disagrees.
pub fn diffs_term(v: &Vector, reserved: &[String]) -> Result<Expr, String> {
    Ok(Expr::app(c("Arm64.vectorDiffs"), vector(v, reserved)?))
}

/// `Arm64.decode (BitVec.ofNat 32 w)`.
pub fn decode_term(w: u32) -> Expr {
    Expr::app(c("Arm64.decode"), bv(32, w as u128))
}

/// `Arm64.decodeFpPair (BitVec.ofNat 32 w)`.
pub fn decode_fp_term(w: u32) -> Expr {
    Expr::app(c("Arm64.decodeFpPair"), bv(32, w as u128))
}

/// `Arm64.decodeSimd (BitVec.ofNat 32 w)`.
pub fn decode_simd_ctor_term(w: u32) -> Expr {
    Expr::app(c("Arm64.decodeSimd"), bv(32, w as u128))
}

/// `Option.getD (Arm64.decodeSimd (BitVec.ofNat 32 w)) (Arm64.SimdOp.dupD 0 0 0)`:
/// the instruction, for a word `decodeSimd` accepts.
pub fn simd_op_term(w: u32) -> Expr {
    let op = c("Arm64.SimdOp");
    let dflt = Expr::apps(c("Arm64.SimdOp.dupD"), [nat(0), nat(0), nat(0)]);
    Expr::apps(Expr::cnst(Name::from("Option.getD"), vec![Level::zero()]), [op, decode_simd_ctor_term(w), dflt])
}

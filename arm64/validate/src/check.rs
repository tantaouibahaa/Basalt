//! Checking one vector against the model: the fast path ([`fast_verdict`],
//! `runVector` evaluated by `basalt-eval`) and the kernel path
//! ([`kernel_verdict`], the same term type-checked and reduced by the
//! kernel's `TypeChecker`).

use crate::term;
use basalt_arm64::vectors::Vector;
use eval::{EvalError, Evaluator, Value};
use kernel::{Environment, Expr, Name, TypeChecker};

/// The model's verdict on a vector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Agree,
    Disagree,
    /// The term did not evaluate to a Boolean.
    Error(String),
}

fn bool_of(ev: &Evaluator, v: Result<Value, EvalError>) -> Verdict {
    match v {
        Ok(v) => match ev.as_bool(&v) {
            Some(true) => Verdict::Agree,
            Some(false) => Verdict::Disagree,
            None => Verdict::Error("not a Boolean".into()),
        },
        Err(e) => Verdict::Error(e.to_string()),
    }
}

/// `runVector v` (or `runFpVector v`) by the evaluator.
pub fn fast_verdict(ev: &Evaluator, v: &Vector, reserved: &[String]) -> Verdict {
    match term::run_term(v, reserved) {
        Ok(t) => bool_of(ev, ev.eval(&t)),
        Err(e) => Verdict::Error(e),
    }
}

/// The same term, type-checked by the kernel (its type must be `Bool`)
/// and reduced by the kernel's `whnf`.
pub fn kernel_verdict(env: &Environment, v: &Vector, reserved: &[String]) -> Verdict {
    let t = match term::run_term(v, reserved) {
        Ok(t) => t,
        Err(e) => return Verdict::Error(e),
    };
    kernel_bool(env, &t)
}

/// A closed term of type `Bool`, reduced by the kernel.
pub fn kernel_bool(env: &Environment, t: &Expr) -> Verdict {
    let mut tc = TypeChecker::new(env, &[]);
    match tc.infer(t) {
        Ok(ty) if ty.is_const_named(&Name::from("Bool")) => {}
        Ok(_) => return Verdict::Error("the term is not a Boolean".into()),
        Err(e) => return Verdict::Error(format!("kernel: {e:?}")),
    }
    match tc.whnf(t) {
        Ok(r) if r.is_const_named(&Name::from("Bool.true")) => Verdict::Agree,
        Ok(r) if r.is_const_named(&Name::from("Bool.false")) => Verdict::Disagree,
        Ok(_) => Verdict::Error("the kernel's whnf is not a Boolean literal".into()),
        Err(e) => Verdict::Error(format!("kernel: {e:?}")),
    }
}

/// The item codes `vectorDiffs` reports (core vectors), rendered:
/// `X3`, `NZCV`, ..., `SYS ESR_EL1`, `MEM`.
pub fn diffs(ev: &Evaluator, v: &Vector, reserved: &[String]) -> Result<Vec<String>, String> {
    let t = term::diffs_term(v, reserved)?;
    let r = ev.eval(&t).map_err(|e| e.to_string())?;
    let codes = ev.list(&r).map_err(|e| e.to_string())?;
    let mut out = vec![];
    for code in codes {
        let n = Evaluator::as_nat(&code).ok_or("not a Nat")?;
        let n: u64 = n.try_into().map_err(|_| "code too large")?;
        out.push(match n {
            0..=30 => format!("X{n}"),
            31 => "NZCV".into(),
            32 => "DAIF".into(),
            33 => "EL".into(),
            34 => "SPSEL".into(),
            35 => "PC".into(),
            40..=49 => format!("SYS {}", basalt_arm64::vectors::SYSREGS[(n - 40) as usize]),
            100 => "MEM".into(),
            _ => format!("code {n}"),
        });
    }
    Ok(out)
}

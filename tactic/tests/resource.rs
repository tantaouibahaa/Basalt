//! The elaborator's recursion budget (`elab::depth`): reductions too deep
//! for it are resource errors, never a stack overflow, and an aborted
//! operation leaves the elaborator usable with its full budget.

mod common;

use common::{big_stack, render_errors, with_stdlib};

/// `decide` and `rfl` on `1073741824 % 4096` under a free variable that
/// matters (`n % 1` is stuck on `n`): no big-integer evaluation (the term is
/// not closed), so unary evaluation, which used to overflow the stack and
/// abort the process.
const UNARY_UNDER_FVAR: &str = "import UInt
structure Ctx where
  ov : Bool
  RAM_START : UInt64
def Ctx.virt (ov : Bool) : Ctx := { ov := ov, RAM_START := (1073741824 : UInt64) }
theorem t1 (n : Nat) : (n % 1 + (Ctx.virt false).RAM_START.toNat) % 4096 = 0 := by decide
theorem t2 (n : Nat) : (n % 1 + (Ctx.virt false).RAM_START.toNat) % 4096 = 0 := rfl
theorem t3 (n : Nat) : (n % 1 + (Ctx.virt false).RAM_START.toNat) % 4096 = 0 := by rfl
theorem t4 (n : Nat) : (n % 1 + (Ctx.virt false).RAM_START.toNat) % 4096 = 0 := by exact rfl
";

/// The same numerals under a local that does not matter (`Ctx.virt ov`
/// ignores `ov` in the field read): `decide` and the `rfl` tactic close the
/// proposition (`tactic/src/decide.rs`) and evaluate it with big integers.
/// The term `rfl` is plain unification: the elaborator evaluates the open
/// `%` with big integers too (`elab/src/whnf.rs`, `reduce_nat`), but both
/// kernels evaluate only closed applications (DESIGN.md §9a), and
/// re-checking that term runs into the kernel's recursion limit.
const IRRELEVANT_FVAR: &str = "import UInt
structure Ctx where
  ov : Bool
  RAM_START : UInt64
def Ctx.virt (ov : Bool) : Ctx := { ov := ov, RAM_START := (1073741824 : UInt64) }
theorem t1 (ov : Bool) : (Ctx.virt ov).RAM_START.toNat % 4096 = 0 := by decide
theorem t2 (ov : Bool) : (Ctx.virt ov).RAM_START.toNat % 4096 = 0 := rfl
theorem t3 (ov : Bool) : (Ctx.virt ov).RAM_START.toNat % 4096 = 0 := by rfl
theorem t4 (ov : Bool) : (Ctx.virt ov).RAM_START.toNat % 4096 = 0 := by exact rfl
";

fn run(src: &str) -> (elab::Frontend, Vec<String>) {
    let mut fe = with_stdlib();
    let msgs = fe.process_source(src);
    let errs = render_errors(src, &msgs);
    (fe, errs)
}

#[test]
fn deep_reduction_under_a_free_variable_is_a_resource_error() {
    big_stack(|| {
        let (fe, errs) = run(UNARY_UNDER_FVAR);
        let limit = elab::depth::limit_message();
        for (line, what) in [
            (6, "decide failed: reducing the `Decidable` instance"),
            (7, "type mismatch"),
            (8, "rfl"),
            (9, "type mismatch"),
        ] {
            let at = format!("{line}:");
            assert!(errs.iter().any(|e| e.starts_with(&at) && e.contains(what)), "line {line}: {errs:#?}");
            assert!(errs.iter().any(|e| e.starts_with(&at) && e.contains(&limit)), "line {line}: {errs:#?}");
        }
        for t in ["t1", "t2", "t3", "t4"] {
            assert!(fe.env.get(&kernel::Name::from(t)).is_none(), "{t} was added");
        }
    });
}

#[test]
fn irrelevant_free_variables_are_closed_by_decide_and_rfl() {
    big_stack(|| {
        let (fe, errs) = run(IRRELEVANT_FVAR);
        let limit = elab::depth::limit_message();
        for line in [6, 8] {
            assert!(!errs.iter().any(|e| e.starts_with(&format!("{line}:"))), "line {line}: {errs:#?}");
        }
        // Pins the kernels' side of §9a: the elaborator accepts the term,
        // the kernel does not get through the unary evaluation.
        for line in [7, 9] {
            let at = format!("{line}:");
            assert!(
                errs.iter().any(|e| e.starts_with(&at) && e.contains("(kernel)") && e.contains("DeepRecursion")),
                "line {line}: {errs:#?}"
            );
            assert!(!errs.iter().any(|e| e.starts_with(&at) && e.contains(&limit)), "line {line}: {errs:#?}");
        }
        for (t, ok) in [("t1", true), ("t2", false), ("t3", true), ("t4", false)] {
            assert_eq!(fe.env.get(&kernel::Name::from(t)).is_some(), ok, "{t}");
        }
        common::round_trip(&fe, "irrelevant free variables");
    });
}

#[test]
fn the_budget_is_restored_after_an_abort() {
    big_stack(|| {
        let mut fe = with_stdlib();
        let errs = render_errors(UNARY_UNDER_FVAR, &fe.process_source(UNARY_UNDER_FVAR));
        assert!(!errs.is_empty());
        // The same frontend, right after: the closed version evaluates with
        // big integers, and a unary evaluation that fits the budget works.
        let src = "theorem c1 : (Ctx.virt false).RAM_START.toNat % 4096 = 0 := by decide
theorem c2 (b : Bool) : (b, 200).2 % 7 = 4 := by decide
";
        let errs = render_errors(src, &fe.process_source(src));
        assert!(errs.is_empty(), "{errs:#?}");
    });
}

#[test]
fn a_smaller_budget_is_respected_and_can_be_raised_again() {
    big_stack(|| {
        let mut fe = with_stdlib();
        let def = "def cnt : Nat → Nat\n  | 0 => 0\n  | n + 1 => cnt n + 1\n";
        assert!(render_errors(def, &fe.process_source(def)).is_empty());
        // Term-mode `rfl`: `cnt 300` is 300 nested unfoldings (under the
        // free variable `b`, which does not matter).
        let src = "theorem c2 (b : Bool) : cnt (b, 300).2 % 7 = 6 := rfl\n";
        elab::depth::set_max_rec_depth(100);
        let errs = render_errors(src, &fe.process_source(src));
        elab::depth::set_max_rec_depth(elab::depth::DEFAULT_MAX_REC_DEPTH);
        assert!(errs.iter().any(|e| e.contains("elaborator recursion depth exceeds 100")), "{errs:#?}");
        let errs = render_errors(src, &fe.process_source(src));
        assert!(errs.is_empty(), "{errs:#?}");
    });
}

#[test]
fn the_default_budget_fits_a_64_mib_stack() {
    // The CLI and the LSP run the elaborator on 256 MiB stacks; the
    // default budget needs far less (see `elab::depth`).
    let r = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let (_, errs) = run(UNARY_UNDER_FVAR);
            errs.iter().any(|e| e.contains(&elab::depth::limit_message()))
        })
        .expect("spawn")
        .join()
        .expect("elaboration thread panicked");
    assert!(r);
}

/// An evaluation within the elaborator's budget but too deep for the
/// kernel's (DESIGN.md §7a): `decide` and the `rfl` tactic check their
/// proof with the kernel's limits and fail at the tactic, naming the limit,
/// instead of the declaration being rejected by the kernel afterwards. The
/// same evaluation, shallow enough, is accepted.
#[test]
fn evaluation_too_deep_for_the_kernel_fails_at_the_tactic() {
    big_stack(|| {
        let src = "def addU (n : Nat) : Nat → Nat
  | 0 => n
  | m + 1 => Nat.succ (addU n m)
theorem t1 : addU 0 5000 = 5000 := by decide
theorem t2 : addU 0 5000 = 5000 := by rfl
theorem t3 : addU 0 5000 = 5000 := by trivial
theorem t4 : addU 0 5000 = 5000 := rfl
theorem s1 : addU 0 1000 = 1000 := by decide
theorem s2 : addU 0 1000 = 1000 := by rfl
";
        let (fe, errs) = run(src);
        let limit = format!("the kernel's recursion limit is {}", kernel::tc::DEFAULT_MAX_REC_DEPTH);
        for (line, what) in [(4, "decide failed"), (5, "The rfl tactic failed")] {
            let at = format!("{line}:");
            assert!(
                errs.iter().any(|e| e.starts_with(&at)
                    && e.contains(what)
                    && e.contains("checking the proof exceeds the kernel's resource limits")
                    && e.contains(&limit)),
                "line {line}: {errs:#?}"
            );
            assert!(!errs.iter().any(|e| e.starts_with(&at) && e.contains("(kernel)")), "line {line}: {errs:#?}");
        }
        // `trivial` fails (it tries `rfl` and `decide`); the term `rfl` is
        // left to the kernel.
        assert!(errs.iter().any(|e| e.starts_with("6:")), "{errs:#?}");
        assert!(errs.iter().any(|e| e.starts_with("7:") && e.contains("DeepRecursion")), "{errs:#?}");
        assert_eq!(errs.len(), 4, "{errs:#?}");
        for (t, ok) in [("t1", false), ("t2", false), ("t3", false), ("t4", false), ("s1", true), ("s2", true)] {
            assert_eq!(fe.env.get(&kernel::Name::from(t)).is_some(), ok, "{t}");
        }
        common::round_trip(&fe, "kernel limit");
    });
}

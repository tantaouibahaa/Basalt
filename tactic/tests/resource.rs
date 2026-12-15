//! The elaborator's recursion budget (`elab::depth`): reductions too deep
//! for it are resource errors, never a stack overflow, and an aborted
//! operation leaves the elaborator usable with its full budget.

mod common;

use common::{big_stack, render_errors, with_stdlib};

/// `decide` and `rfl` on `1073741824 % 4096` under a free variable: no
/// big-integer evaluation (the term is not closed), so unary evaluation,
/// which used to overflow the stack and abort the process.
const UNARY_UNDER_FVAR: &str = "import UInt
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
        let src = "theorem c2 (b : Bool) : (b, 200).2 % 7 = 4 := by decide\n";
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

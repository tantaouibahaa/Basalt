//! Planted translator bugs. The translator's output is all that the proofs
//! see of it, so a bug is planted there: each mutant is the text a wrong
//! translator would have written.

/// A bug, and the texts it replaces in `PtOs/Generated/Frame.lean`. Each
/// text must occur; all its occurrences are replaced.
pub struct Mutant {
    pub bug: &'static str,
    pub replace: &'static [(&'static str, &'static str)],
}

const fn m(bug: &'static str, replace: &'static [(&'static str, &'static str)]) -> Mutant {
    Mutant { bug, replace }
}

/// Wrong versions of primitives of `Rust.Core`, for the mutants that call
/// them.
pub const BAD_CORE: &str = "
namespace BadRust
def readUsize (m : Rust.Mem) (a : UInt64) : Rust.Out UInt64 :=
  Rust.readUsize (fun x => m (a.toNat + 7 - (x - a.toNat))) a
def writeUsize (m : Rust.Mem) (a v : UInt64) : Rust.Out Rust.Mem :=
  Rust.bind (Rust.writeUsize m a v) (fun m' => .ok (fun x => if x = a.toNat + 7 then m x else m' x))
def nextMultipleOf (ov : Rust.Overflow) (a b : UInt64) : Rust.Out UInt64 :=
  Rust.bind (Rust.sub ov a (a % b)) (fun d => Rust.add ov d b)
end BadRust
";

pub const FRAME: &[Mutant] = &[
    m("a write to a struct field is dropped", &[("let p_4 := { p with bump := t_7 }", "let p_4 := p")]),
    m("a write to an array element is dropped", &[("{ self with used := a }", "self")]),
    m("a write through a raw pointer is dropped", &[("let st_3 := { st with mem := m }", "let st_3 := st")]),
    m("a `static`'s new value is not stored", &[("let st_4 := { st_3 with POOL := p_3 }", "let st_4 := st_3")]),
    m("write_bytes is dropped", &[("let st_4 := { st_3 with mem := m_1 }", "let st_4 := st_3")]),
    m("write_bytes writes the count's bytes too few", &[("(0 : UInt8) (FRAME_SIZE c)", "(0 : UInt8) (FRAME_SIZE c - 8)")]),
    m("a raw write runs after the variable it reads is assigned", &[(
        "Rust.writeUsize st.mem pa p_1.free_list",
        "Rust.writeUsize st.mem pa ({ p_1 with free_list := pa } : Pool).free_list",
    )]),
    m("a raw read runs after the write that follows it", &[(
        "Rust.bind (Rust.readUsize st.mem pa) (fun t_4 =>",
        "Rust.bind (Rust.writeBytes st.mem pa (0 : UInt8) (FRAME_SIZE c)) (fun m0 =>\n    Rust.bind (Rust.readUsize m0 pa) (fun t_4 =>",
    ), ("    .ok (Option.some pa_2, st_2)))))", "    .ok (Option.some pa_2, st_2))))))")]),
    m("overflow always wraps", &[("Rust.sub c.ov", "Rust.sub .wrap"), ("Rust.nextMultipleOf c.ov", "Rust.nextMultipleOf .wrap")]),
    m("overflow always panics", &[("Rust.nextMultipleOf c.ov", "Rust.nextMultipleOf .panic")]),
    m("a comparison is not strict", &[("decide (pa < self.bump)", "decide (pa ≤ self.bump)")]),
    m("a comparison is strict", &[("decide (self.start ≤ pa)", "decide (self.start < pa)")]),
    m("a comparison is of the wrong operands", &[("decide (p.bump < p.«end»)", "decide (p.«end» < p.bump)")]),
    m("a condition of `&&` is dropped", &[("(Rust.isMultipleOf pa (FRAME_SIZE c)) && ", "")]),
    m("`&&` skips its right side when the left is true", &[("(if t_3 = true then", "(if t = true then")]),
    m("an `assert!` is dropped", &[("(if t_3 = true then", "(if true = true then")]),
    m("the branches of an `if` are swapped", &[("(if used = true then", "(if used = false then")]),
    m("`!` on an integer is dropped", &[("(~~~m)", "m")]),
    m("the operands of `-` are swapped", &[("Rust.sub c.ov pa c.RAM_START", "Rust.sub c.ov c.RAM_START pa")]),
    m("`max` becomes `min`", &[("Rust.max end_ start", "Rust.min end_ start")]),
    m("a shift has the wrong amount", &[("(i % (64 : UInt64))", "(i % (32 : UInt64))")]),
    m("a constant is wrong", &[("(4096 : UInt64)", "(4088 : UInt64)")]),
    m("a tuple's components are swapped", &[("let text_end := kernel_text.2", "let text_end := kernel_text.1")]),
    m("two struct fields are swapped", &[("{ total := t_1, free := p.free }", "{ total := p.free, free := t_1 }")]),
    m("a `match` arm returns another variant", &[("Rust.Result.err FreeError.DoubleFree", "Rust.Result.err FreeError.BadFrame")]),
    m("a panicking `match` arm returns", &[("| .err .DoubleFree =>\n  .panic", "| .err .DoubleFree =>\n  .ok ((), st_1)")]),
    m("an array's length is wrong", &[("(Rust.constDivCeil (MAX_FRAMES c) (64 : UInt64)).toNat", "8")]),
    m("a raw read is big-endian", &[("Rust.readUsize", "BadRust.readUsize")]),
    m("a raw write loses its last byte", &[("Rust.writeUsize", "BadRust.writeUsize")]),
    m("`next_multiple_of` moves a multiple", &[("Rust.nextMultipleOf", "BadRust.nextMultipleOf")]),
];

impl Mutant {
    pub fn apply(&self, text: &str) -> Result<String, String> {
        let mut s = text.to_string();
        for (from, to) in self.replace {
            if !s.contains(from) {
                return Err(format!("\"{}\": the translation has no `{from}`", self.bug));
            }
            s = s.replace(from, to);
        }
        Ok(s)
    }
}

//! Planted translator bugs. The translator's output is all that the proofs
//! see of it, so a bug is planted there: each mutant is the text a wrong
//! translator would have written.

/// A bug, and the texts it replaces in the unit's translation. Each text must
/// occur; all its occurrences are replaced.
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

pub const MMU: &[Mutant] = &[
    // Instructions.
    m("an instruction of an `asm!` block is dropped", &[("Rust.Arm.Insn.tlbiVmalle1is, Rust.Arm.Insn.dsbIsh,", "Rust.Arm.Insn.tlbiVmalle1is,")]),
    m("an `asm!` block's instructions are reordered", &[(
        "Rust.Arm.Insn.dsbIshst, Rust.Arm.Insn.msrTtbr0 value",
        "Rust.Arm.Insn.msrTtbr0 value, Rust.Arm.Insn.dsbIshst",
    )]),
    m("a barrier has the wrong domain", &[("Rust.Arm.Insn.dsbIshst, Rust.Arm.Insn.tlbiAside1is", "Rust.Arm.Insn.dsbIsh, Rust.Arm.Insn.tlbiAside1is")]),
    m("an `asm!` operand is not shifted", &[("Rust.Arm.Insn.tlbiAside1is ((Rust.u8ToU64 asid) <<< (48 : UInt64))", "Rust.Arm.Insn.tlbiAside1is (Rust.u8ToU64 asid)")]),
    m("an `asm!` block replaces the log", &[("asm := st_4.asm ++ [Rust.Arm.Insn.dsbIsh, Rust.Arm.Insn.icIalluis", "asm := [Rust.Arm.Insn.dsbIsh, Rust.Arm.Insn.icIalluis")]),
    m("an `asm!` block without operands is dropped", &[("let st_8 := { st_7 with asm := st_7.asm ++ [Rust.Arm.Insn.dsbIshst] }", "let st_8 := st_7")]),
    // Calls and state.
    m("a called function's effect is lost", &[("Rust.bind (asid_free c asid st_9) (fun t_9 =>\n      let st_10 := t_9.2", "Rust.bind (asid_free c asid st_9) (fun t_9 =>\n      let st_10 := st_9")]),
    m("a call to another unit loses its memory", &[("let st_2 := { st_1 with POOL := t_4.2.POOL, mem := t_4.2.mem }", "let st_2 := { st_1 with POOL := t_4.2.POOL }")]),
    m("a call to another unit loses its `static`", &[("let st_3 := { st_2 with POOL := t_2.2.POOL, mem := t_2.2.mem }", "let st_3 := { st_2 with mem := t_2.2.mem }")]),
    m("a call is made twice", &[(
        "Rust.bind (tlb_flush_page c self.asid va_1 st_2) (fun t_3 =>",
        "Rust.bind (tlb_flush_page c self.asid va_1 st_2) (fun t_0 =>\n    Rust.bind (tlb_flush_page c self.asid va_1 t_0.2) (fun t_3 =>",
    ), ("    .ok (true, self_1, st_4)))))))", "    .ok (true, self_1, st_4))))))))")]),
    m("a call gets the wrong argument", &[("tlb_flush_page c self.asid va_1 st_2", "tlb_flush_page c self.asid e st_2")]),
    m("a write through `&mut self` is dropped", &[(".ok (Rust.Result.ok pa, self_1, st_4)", ".ok (Rust.Result.ok pa, self, st_4)")]),
    m("a loop's last state is lost", &[("Rust.loopThen t_9 (fun s_2 =>\n  let st_6 := s_2", "Rust.loopThen t_9 (fun s_2 =>\n  let st_6 := st_3")]),
    // Loops.
    m("a `for` loop stops one early", &[("(@Rust.forRange St (Unit × AddressSpace × St) (0 : UInt64) (512 : UInt64) st_2", "(@Rust.forRange St (Unit × AddressSpace × St) (0 : UInt64) (511 : UInt64) st_2")]),
    m("a `for` loop starts one late", &[("(0 : UInt64) (512 : UInt64) st_3 (fun j", "(1 : UInt64) (512 : UInt64) st_3 (fun j")]),
    m("`continue` leaves the loop", &[("  .ok (Rust.Ctl.next st_3)\nelse", "  .ok (Rust.Ctl.brk st_3)\nelse")]),
    m("`break` continues the loop", &[(".ok (Rust.Ctl.brk (a_2, st_3))", ".ok (Rust.Ctl.next (a_2, st_3))")]),
    m("a loop's exit forgets the last iteration", &[("Rust.loopThen t_3 (fun s_2 =>\nlet a_4 := s_2.1\nlet st_4 := s_2.2", "Rust.loopThen t_3 (fun s_2 =>\nlet a_4 := s_2.1\nlet st_4 := st")]),
    m("`return` in a loop returns the wrong variable", &[("Option.some (Rust.u64ToU8 id)", "Option.some (Rust.u64ToU8 i)")]),
    // Control flow.
    m("`?` ignores an error", &[("    | .err e_2 =>\n      .ok (Rust.Result.err e_2, self, st_1))", "    | .err e_2 =>\n      .ok (Rust.Result.ok va, self, st_1))")]),
    m("`let … else` misses its clean-up", &[(
        "Rust.bind (PtOs.Frame.free_frame c.frame l1 ({ POOL := st_3.POOL, mem := st_3.mem } : PtOs.Frame.St)) (fun t_8 =>\n      let st_9 := { st_3 with POOL := t_8.2.POOL, mem := t_8.2.mem }",
        "Rust.bind (.ok ((), st_3)) (fun t_8 =>\n      let st_9 := t_8.2",
    )]),
    m("an early `return` is not taken", &[("(if (perms.write && perms.exec) = true then", "(if false = true then")]),
    m("two early `return`s are swapped", &[
        ("(if (perms.write && perms.exec) = true then\n  .ok (Rust.Result.err VmError.WriteExec,", "(if (!(Rust.isMultipleOf va (PAGE_SIZE c))) = true then\n  .ok (Rust.Result.err VmError.BadAddress,"),
        ("(if (!(Rust.isMultipleOf va (PAGE_SIZE c))) = true then\n    .ok (Rust.Result.err VmError.BadAddress,", "(if (perms.write && perms.exec) = true then\n    .ok (Rust.Result.err VmError.WriteExec,"),
    ]),
    m("`debug_assert!` runs without debug assertions", &[("| .wrap =>\n  Rust.bind (Rust.shl c.ov (1 : UInt64) (id_1 % (64 : UInt64))) (fun t_1 =>", "| .wrap =>\n  Rust.bind (Rust.sub .panic (a.used (id_1 / 64).toNat &&& (1 <<< (id_1 % 64))) 1) (fun _ => Rust.bind (Rust.shl c.ov (1 : UInt64) (id_1 % (64 : UInt64))) (fun t_1 =>"), ("  .ok ((), st_2)))))))", "  .ok ((), st_2))))))))")]),
    m("`debug_assert!` is dropped", &[(
        "(((Rust.isMultipleOf start ((1 : UInt64) <<< (21 : UInt64))) && (Rust.isMultipleOf end_ ((1 : UInt64) <<< (21 : UInt64)))) && (decide (end_ ≤ ((1 : UInt64) <<< (30 : UInt64)))))",
        "true",
    )]),
    m("a range includes its end", &[("decide (va < (USER_END c))", "decide (va ≤ (USER_END c))")]),
    m("a range's start is not checked", &[("decide ((USER_BASE c) ≤ va) && ", "")]),
    // Expressions.
    m("a mask is dropped", &[(".ok (pa &&& (ADDR_MASK c))", ".ok pa")]),
    m("a descriptor bit is missing", &[("((l2 ||| (VALID_TABLE c)) ||| (PXN_TABLE c))", "(l2 ||| (VALID_TABLE c))")]),
    m("the branches of an `if` expression are swapped", &[("(if perms.write = true then (AP_EL0_RW c) else (AP_EL0_RO c))", "(if perms.write = true then (AP_EL0_RO c) else (AP_EL0_RW c))")]),
    m("a `bool` field is swapped with another", &[("(if perms.exec = true then (0 : UInt64)", "(if perms.write = true then (0 : UInt64)")]),
    m("`==` becomes `!=`", &[("exec := decide ((e &&& (UXN c)) = (0 : UInt64))", "exec := decide ((e &&& (UXN c)) ≠ (0 : UInt64))")]),
    m("a constant's shift is wrong", &[("def NG (c : Ctx) : UInt64 := ((1 : UInt64) <<< (11 : UInt64))", "def NG (c : Ctx) : UInt64 := ((1 : UInt64) <<< (12 : UInt64))")]),
    m("a hexadecimal constant loses a digit", &[("(17592186044415 : UInt64)", "(1099511627775 : UInt64)")]),
    m("a `>>` has the wrong amount", &[("(off >>> (21 : UInt64))", "(off >>> (20 : UInt64))")]),
    m("a pointer steps by bytes", &[("Rust.ptrAdd 8 t_7 l3i", "Rust.ptrAdd 1 t_7 (l3i <<< 2)")]),
    m("`saturating_add` wraps", &[("Rust.satAdd start len", "(start + len)")]),
    m("`checked_add` wraps", &[("(Rust.checkedAdd a_2 line)", "(if a_2 = 0 then Option.none else Option.some (a_2 + line))")]),
    m("a `u8` is widened after the shift", &[("((Rust.u8ToU64 self.asid) <<< (48 : UInt64))", "(Rust.u8ToU64 (self.asid <<< 48))")]),
    m("a `static`'s initializer is wrong", &[("[(1 : UInt64), (0 : UInt64), (0 : UInt64), (0 : UInt64)]", "[(0 : UInt64), (0 : UInt64), (0 : UInt64), (0 : UInt64)]")]),
    m("an array index is wrong", &[("(Rust.update (4 : UInt64).toNat a_1.used (id / (64 : UInt64)) (t_7 ||| t_6))", "(Rust.update (4 : UInt64).toNat a_1.used (id % (4 : UInt64)) (t_7 ||| t_6))")]),
    m("enum variants are swapped", &[("Rust.okOr t.1 VmError.NoAsid", "Rust.okOr t.1 VmError.OutOfMemory")]),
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

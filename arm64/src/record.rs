//! Turning harness frames into test vectors and vectors back into cases.

use crate::cases::{Case, RESERVED_REGS};
use crate::encode::Insn;
use crate::frame::*;
use crate::vectors::{Item, State, VecFile, Vector, post_items};

/// The `RESERVED` header of integer vector files.
pub fn int_reserved() -> Vec<String> {
    let mut r: Vec<String> = RESERVED_REGS.iter().map(|n| format!("X{n}")).collect();
    r.push("SP".into());
    r
}

fn is_reserved(n: usize) -> bool {
    RESERVED_REGS.contains(&n)
}

/// The resolved state of an integer frame, pre (`post` false) or post.
pub fn int_state(f: &Frame, post: bool, with_mem: bool) -> State {
    let mut s = State::default();
    for n in 0..31 {
        if !is_reserved(n) {
            s.x[n] = Some(if post { f.post_x(n) } else { f.x(n) });
        }
    }
    s.nzcv = Some(if post { f.post_nzcv() } else { f.nzcv() });
    if with_mem {
        let mem = if post { f.post_mem() } else { f.mem() };
        for (i, b) in mem.iter().enumerate() {
            s.mem.insert(SANDBOX + i as u64, *b);
        }
    }
    s
}

/// PRE items for an integer frame: registers that differ from their fill
/// value, NZCV, and the sandbox when the class uses memory.
pub fn int_pre_items(f: &Frame, with_mem: bool) -> Vec<Item> {
    let mut pre = vec![];
    for n in 0..31 {
        if !is_reserved(n) && f.x(n) != fill(n) {
            pre.push(Item::X(n as u8, f.x(n)));
        }
    }
    pre.push(Item::Nzcv(f.nzcv()));
    if with_mem {
        pre.push(Item::Mem(SANDBOX, f.mem().to_vec()));
    }
    pre
}

/// Whether vectors of `class` record the memory sandbox.
pub fn class_uses_mem(class: &str) -> bool {
    class == "ldst"
}

/// Build the vector for an integer case and its post-state frame.
pub fn int_vector(index: usize, case: &Case, out: &Frame, with_mem: bool) -> Vector {
    let pre_state = int_state(&case.frame, false, with_mem);
    let post_state = int_state(out, true, with_mem);
    let mut v = Vector {
        index,
        insns: case.insns.iter().map(|i| (i.encode(), i.text())).collect(),
        pre: int_pre_items(&case.frame, with_mem),
        post: post_items(&pre_state, &post_state),
        unobserved: vec![],
    };
    v.canonicalize();
    v
}

/// Rebuild an integer case (harness input) from a vector.
pub fn case_from_vector(file: &VecFile, v: &Vector) -> Result<Case, String> {
    let pre = v.pre_state(&file.reserved);
    let mut frame = Frame::new();
    for n in 0..31 {
        frame.set_x(n, pre.x[n].unwrap_or(0));
    }
    frame.set_nzcv(pre.nzcv.unwrap_or(0));
    for (a, b) in &pre.mem {
        let off = a.wrapping_sub(SANDBOX);
        if off >= SANDBOX_LEN as u64 {
            return Err(format!("vector {}: memory at {a:#x} is outside the sandbox", v.index));
        }
        frame.mem_mut()[off as usize] = *b;
    }
    let insns = v.insns.iter().map(|(e, t)| Insn::Raw { enc: *e, text: t.clone() }).collect();
    Ok(Case { insns, frame })
}

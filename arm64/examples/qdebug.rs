use prover_arm64::{cases, frame::*, qemu};
fn main() {
    let cs = cases::generate("alu", 1, 3).unwrap();
    let out = qemu::run_int(&cs).unwrap();
    for f in &out {
        println!("status {} pc {:#x} esr {:#x} far {:#x} elr {:#x} spsr {:#x} el {} pc0 {:#x}", f.get(P_STATUS), f.get(P_PC), f.get(P_ESR), f.get(P_FAR), f.get(P_ELR), f.get(P_SPSR), f.get(P_EL), f.get(P_PC0));
    }
}

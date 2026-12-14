use prover_arm64::cases;
use prover_arm64::native;
#[test]
#[ignore]
fn smoke() {
    let cs = cases::generate("alu", 1, 5).unwrap();
    let fr = native::run(&cs, 1000).unwrap();
    for (c, f) in cs.iter().zip(&fr) {
        println!("{}", c.insns[0].text());
        for r in 0..31 { if f.x(r) != f.post_x(r) { println!("  x{r}: {:#x} -> {:#x}", f.x(r), f.post_x(r)); } }
        println!("  nzcv {:x} -> {:x}", f.nzcv(), f.post_nzcv());
    }
}

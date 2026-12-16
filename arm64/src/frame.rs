//! The binary frame each harness reads a test case's pre-state from and
//! dumps its post-state into. One frame is [`FRAME`] bytes, little endian,
//! laid out as the `F_*`/`P_*` offsets below. The same layout is used by the
//! native (EL0) and the QEMU (EL1) harness; the native one ignores the
//! system-register slots.

/// Size of a frame in bytes (a power of two, so frames stay 16-byte aligned
/// when SP points at them).
pub const FRAME: usize = 1024;
/// Size of the memory sandbox in bytes.
pub const SANDBOX_LEN: usize = 64;
/// Virtual address of the memory sandbox, identical natively (a fixed mmap)
/// and under QEMU (mapped by the harness's stage-1 tables), so vectors that
/// touch memory replay unchanged on both.
pub const SANDBOX: u64 = 0x0000_0008_0000_0000;

// Pre-state.
pub const F_X: usize = 0; // X0..X30
pub const F_NZCV: usize = 248; // NZCV as read by `mrs` (bits 31:28)
pub const F_MEM: usize = 256; // sandbox bytes
pub const F_MODE: usize = 320; // 0: run at EL1 (QEMU) / EL0 (native); 1: eret to EL0 first (QEMU); 2: probe (QEMU)
pub const F_DAIF: usize = 328; // DAIF as read by `mrs` (bits 9:6)
pub const F_TPIDR: usize = 336;
pub const F_ELR: usize = 344;
pub const F_SPSR: usize = 352;
pub const F_EL0OFF: usize = 360; // EL0 entry, as an offset from the stub's return address
// Post-state.
pub const P_BASE: usize = 384;
pub const P_X: usize = P_BASE; // X0..X30
pub const P_NZCV: usize = 632;
pub const P_MEM: usize = 640;
pub const P_DAIF: usize = 704;
pub const P_TPIDR: usize = 712;
pub const P_ELR: usize = 720;
pub const P_SPSR: usize = 728;
pub const P_ESR: usize = 736;
pub const P_FAR: usize = 744;
pub const P_PC: usize = 752; // PC after the step when the harness knows it (exceptions, eret)
pub const P_EL: usize = 760; // CurrentEL >> 2
pub const P_SPSEL: usize = 768;
pub const P_STATUS: usize = 776; // see STATUS_*
pub const P_PC0: usize = 784; // address of the first test instruction
pub const P_MARK_SPSR: usize = 792; // SPSR of the EL0 landing trampoline's SVC
/// Configuration registers read back after the step: VBAR_EL1, SCTLR_EL1,
/// TCR_EL1, MAIR_EL1, TTBR0_EL1 (8 bytes each, in this order).
pub const P_CONFIG: usize = 824;
pub const CONFIG_REGS: [&str; 5] = ["VBAR_EL1", "SCTLR_EL1", "TCR_EL1", "MAIR_EL1", "TTBR0_EL1"];
/// SIMD&FP pair cases (`fppair`, QEMU only): `t | t2 << 8 | 1 << 16`, the
/// two registers the stub loads from F_Q1/F_Q2 before the instruction and
/// stores to P_Q1/P_Q2 after it; 0 for every other case.
pub const F_QREGS: usize = 864;
/// Bytes of stub code between the harness's return and the first test
/// instruction beyond the usual (the `fppair` register loads).
pub const F_PC0ADJ: usize = 872;
pub const F_Q1: usize = 880;
pub const F_Q2: usize = 896;
pub const P_Q1: usize = 912;
pub const P_Q2: usize = 928;
/// Probe cases (`F_MODE` 2, QEMU only): the instruction word the harness
/// places at `qemu::PROBE_PC` before running there.
pub const F_PROBE: usize = 944;
// Scratch used by the exception handler.
pub const S_X0: usize = 800;
pub const S_X1: usize = 808;
pub const S_NZCV: usize = 816;

/// The step completed and fell through to the harness.
pub const STATUS_DONE: u64 = 1;
/// The step took an exception; P_PC is the vector address.
pub const STATUS_EXC: u64 = 2;
/// An `eret` landed at the EL1 landing pad.
pub const STATUS_EL1_LAND: u64 = 3;
/// An `eret` landed at the EL0 landing pad.
pub const STATUS_EL0_LAND: u64 = 4;

/// The default value of an unlisted general register in a vector: distinct
/// per register and unlikely to arise by accident.
pub fn fill(n: usize) -> u64 {
    0x5a5a_5a5a_5a5a_5a00 | n as u64
}

/// A frame as a byte buffer with typed accessors.
#[derive(Clone)]
pub struct Frame(pub Vec<u8>);

impl Default for Frame {
    fn default() -> Self {
        Self::new()
    }
}

impl Frame {
    pub fn new() -> Frame {
        Frame(vec![0; FRAME])
    }
    pub fn get(&self, off: usize) -> u64 {
        u64::from_le_bytes(self.0[off..off + 8].try_into().unwrap())
    }
    pub fn set(&mut self, off: usize, v: u64) {
        self.0[off..off + 8].copy_from_slice(&v.to_le_bytes());
    }
    pub fn x(&self, n: usize) -> u64 {
        self.get(F_X + 8 * n)
    }
    pub fn set_x(&mut self, n: usize, v: u64) {
        self.set(F_X + 8 * n, v)
    }
    pub fn post_x(&self, n: usize) -> u64 {
        self.get(P_X + 8 * n)
    }
    pub fn mem(&self) -> &[u8] {
        &self.0[F_MEM..F_MEM + SANDBOX_LEN]
    }
    pub fn mem_mut(&mut self) -> &mut [u8] {
        &mut self.0[F_MEM..F_MEM + SANDBOX_LEN]
    }
    pub fn post_mem(&self) -> &[u8] {
        &self.0[P_MEM..P_MEM + SANDBOX_LEN]
    }
    /// NZCV as a 4-bit value (N=8, Z=4, C=2, V=1).
    pub fn nzcv(&self) -> u8 {
        (self.get(F_NZCV) >> 28) as u8 & 15
    }
    pub fn set_nzcv(&mut self, v: u8) {
        self.set(F_NZCV, ((v & 15) as u64) << 28)
    }
    pub fn post_nzcv(&self) -> u8 {
        (self.get(P_NZCV) >> 28) as u8 & 15
    }
    pub fn get128(&self, off: usize) -> u128 {
        u128::from_le_bytes(self.0[off..off + 16].try_into().unwrap())
    }
    pub fn set128(&mut self, off: usize, v: u128) {
        self.0[off..off + 16].copy_from_slice(&v.to_le_bytes());
    }
}

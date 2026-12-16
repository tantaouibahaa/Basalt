//! The standard library (`stdlib/*.lean`), compiled into the binaries so
//! that `basalt my.lean` finds the Prelude and `import BitVec` from any
//! directory.

/// `stdlib/Prelude.lean`.
pub const PRELUDE: &str = include_str!("../../stdlib/Prelude.lean");

/// The other modules of `stdlib/`, by the name they are imported with.
pub const MODULES: &[(&str, &str)] = &[
    ("BitVec", include_str!("../../stdlib/BitVec.lean")),
    ("Classical", include_str!("../../stdlib/Classical.lean")),
    ("Fin", include_str!("../../stdlib/Fin.lean")),
    ("Int", include_str!("../../stdlib/Int.lean")),
    ("NatLemmas", include_str!("../../stdlib/NatLemmas.lean")),
    ("UInt", include_str!("../../stdlib/UInt.lean")),
];

/// The modules as [`elab::Frontend::embedded_modules`] expects them.
pub fn embedded_modules() -> Vec<(String, String)> {
    MODULES.iter().map(|(m, s)| (m.to_string(), s.to_string())).collect()
}

#[cfg(test)]
mod tests {
    /// Every module of `stdlib/` is embedded (a new one must be added to
    /// `MODULES`).
    #[test]
    fn every_stdlib_module_is_embedded() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../stdlib");
        let mut on_disk: Vec<String> = std::fs::read_dir(&dir)
            .expect("stdlib/")
            .map(|e| e.expect("entry").path())
            .filter(|p| p.extension().is_some_and(|x| x == "lean"))
            .filter_map(|p| p.file_stem().map(|s| s.to_string_lossy().into_owned()))
            .filter(|m| m != "Prelude")
            .collect();
        on_disk.sort();
        let embedded: Vec<String> = super::MODULES.iter().map(|(m, _)| m.to_string()).collect();
        assert_eq!(on_disk, embedded, "stdlib/ and tactic::stdlib::MODULES differ");
    }
}

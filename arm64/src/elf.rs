//! A minimal ELF64 little-endian reader: section headers, the symbol table
//! and the bytes at a virtual address. Enough to pull a function out of
//! the pt-os kernel image; written by hand (the format is simple) so the
//! extractor needs no third-party crate.

/// A section header (the fields the extractor uses).
#[derive(Clone, Debug)]
pub struct Section {
    pub name: String,
    pub kind: u32,
    pub flags: u64,
    pub addr: u64,
    pub offset: u64,
    pub size: u64,
    pub link: u32,
    pub entsize: u64,
}

/// A symbol table entry.
#[derive(Clone, Debug)]
pub struct Symbol {
    pub name: String,
    pub value: u64,
    pub size: u64,
    /// `st_info & 0xf` (STT_*).
    pub kind: u8,
    /// `st_info >> 4` (STB_*).
    pub bind: u8,
    pub shndx: u16,
}

/// A parsed ELF64 file (borrowing its bytes).
pub struct Elf<'a> {
    pub data: &'a [u8],
    pub machine: u16,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
}

const SHT_NOBITS: u32 = 8;
const SHT_SYMTAB: u32 = 2;
/// `e_machine` for AArch64.
pub const EM_AARCH64: u16 = 183;

fn rd<const N: usize>(d: &[u8], off: u64) -> Result<[u8; N], String> {
    let o = usize::try_from(off).map_err(|_| "offset overflow".to_string())?;
    d.get(o..o + N)
        .and_then(|s| s.try_into().ok())
        .ok_or_else(|| format!("truncated ELF: {N} bytes at {off:#x}"))
}
fn u16_at(d: &[u8], off: u64) -> Result<u16, String> {
    rd::<2>(d, off).map(u16::from_le_bytes)
}
fn u32_at(d: &[u8], off: u64) -> Result<u32, String> {
    rd::<4>(d, off).map(u32::from_le_bytes)
}
fn u64_at(d: &[u8], off: u64) -> Result<u64, String> {
    rd::<8>(d, off).map(u64::from_le_bytes)
}

/// The NUL-terminated string at `off` in the string table section `tab`.
fn cstr(d: &[u8], tab: &Section, off: u32) -> Result<String, String> {
    let start = tab.offset + u64::from(off);
    let end = tab.offset + tab.size;
    let s = usize::try_from(start).map_err(|_| "offset overflow")?;
    let e = usize::try_from(end).map_err(|_| "offset overflow")?;
    let bytes = d.get(s..e.min(d.len())).ok_or("string table out of range")?;
    let n = bytes.iter().position(|&b| b == 0).ok_or("unterminated string")?;
    Ok(String::from_utf8_lossy(&bytes[..n]).into_owned())
}

impl<'a> Elf<'a> {
    pub fn parse(data: &'a [u8]) -> Result<Elf<'a>, String> {
        if data.get(0..4) != Some(b"\x7fELF".as_slice()) {
            return Err("not an ELF file".into());
        }
        if data.get(4) != Some(&2) {
            return Err("not ELF64 (EI_CLASS != ELFCLASS64)".into());
        }
        if data.get(5) != Some(&1) {
            return Err("not little-endian (EI_DATA != ELFDATA2LSB)".into());
        }
        let machine = u16_at(data, 18)?;
        let shoff = u64_at(data, 0x28)?;
        let shentsize = u64::from(u16_at(data, 0x3a)?);
        let shnum = u64::from(u16_at(data, 0x3c)?);
        let shstrndx = u64::from(u16_at(data, 0x3e)?);
        if shentsize < 64 {
            return Err(format!("e_shentsize {shentsize} < 64"));
        }
        let mut raw = Vec::new();
        for i in 0..shnum {
            let b = shoff + i * shentsize;
            raw.push((
                u32_at(data, b)?,
                Section {
                    name: String::new(),
                    kind: u32_at(data, b + 4)?,
                    flags: u64_at(data, b + 8)?,
                    addr: u64_at(data, b + 0x10)?,
                    offset: u64_at(data, b + 0x18)?,
                    size: u64_at(data, b + 0x20)?,
                    link: u32_at(data, b + 0x28)?,
                    entsize: u64_at(data, b + 0x38)?,
                },
            ));
        }
        let shstr = raw.get(shstrndx as usize).map(|(_, s)| s.clone()).ok_or("bad e_shstrndx")?;
        let mut sections = Vec::new();
        for (n, mut s) in raw {
            s.name = cstr(data, &shstr, n)?;
            sections.push(s);
        }
        let mut symbols = Vec::new();
        if let Some(st) = sections.iter().find(|s| s.kind == SHT_SYMTAB) {
            let strtab = sections.get(st.link as usize).ok_or("bad sh_link of .symtab")?;
            let ent = if st.entsize == 0 { 24 } else { st.entsize };
            for i in 0..st.size / ent {
                let b = st.offset + i * ent;
                let info = rd::<1>(data, b + 4)?[0];
                symbols.push(Symbol {
                    name: cstr(data, strtab, u32_at(data, b)?)?,
                    kind: info & 0xf,
                    bind: info >> 4,
                    shndx: u16_at(data, b + 6)?,
                    value: u64_at(data, b + 8)?,
                    size: u64_at(data, b + 16)?,
                });
            }
        }
        Ok(Elf { data, machine, sections, symbols })
    }

    pub fn symbol(&self, name: &str) -> Option<&Symbol> {
        self.symbols.iter().find(|s| s.name == name)
    }

    /// The address range `[start, end)` of a function symbol. A symbol with
    /// `st_size = 0` (as `global_asm!` labels are) ends at the next symbol
    /// in the same section (mapping symbols `$x`/`$d` excluded), or at the
    /// section end.
    pub fn symbol_range(&self, sym: &Symbol) -> Result<(u64, u64, &'static str), String> {
        if sym.size != 0 {
            return Ok((sym.value, sym.value + sym.size, "st_size"));
        }
        let sec = self.sections.get(sym.shndx as usize).ok_or("symbol has no section")?;
        let next = self
            .symbols
            .iter()
            .filter(|s| s.shndx == sym.shndx && s.value > sym.value && !s.name.starts_with('$') && !s.name.is_empty())
            .map(|s| s.value)
            .min();
        match next {
            Some(n) => Ok((sym.value, n, "next symbol")),
            None => Ok((sym.value, sec.addr + sec.size, "section end")),
        }
    }

    /// The file bytes backing `[addr, addr + len)`, from the section that
    /// contains it.
    pub fn bytes_at(&self, addr: u64, len: u64) -> Result<&'a [u8], String> {
        let sec = self
            .sections
            .iter()
            .find(|s| s.kind != SHT_NOBITS && s.flags & 2 != 0 && s.addr <= addr && addr + len <= s.addr + s.size)
            .ok_or_else(|| format!("no allocated section holds [{addr:#x}, {:#x})", addr + len))?;
        let off = usize::try_from(sec.offset + (addr - sec.addr)).map_err(|_| "offset overflow")?;
        let n = usize::try_from(len).map_err(|_| "length overflow")?;
        self.data.get(off..off + n).ok_or_else(|| "section data out of range".to_string())
    }

    /// The section containing `addr`, by name.
    pub fn section_of(&self, sym: &Symbol) -> Option<&Section> {
        self.sections.get(sym.shndx as usize)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A tiny hand-built ELF64: one `.text` section with two symbols.
    fn sample() -> Vec<u8> {
        let text: [u8; 12] = [0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6, 0x00, 0x00, 0x20, 0xd4];
        let shstr = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
        let strtab = b"\0f\0g\0$x\0";
        let mut sym = vec![0u8; 24]; // the null symbol
        for (name, value) in [(1u32, 0x1000u64), (5, 0x1000), (3, 0x1008)] {
            let mut e = vec![0u8; 24];
            e[0..4].copy_from_slice(&name.to_le_bytes());
            e[4] = 0x10; // GLOBAL NOTYPE
            e[6..8].copy_from_slice(&1u16.to_le_bytes());
            e[8..16].copy_from_slice(&value.to_le_bytes());
            sym.extend(e);
        }
        let mut f = vec![0u8; 64];
        f[0..4].copy_from_slice(b"\x7fELF");
        f[4] = 2;
        f[5] = 1;
        f[18..20].copy_from_slice(&EM_AARCH64.to_le_bytes());
        let text_off = f.len() as u64;
        f.extend(text);
        let sym_off = f.len() as u64;
        f.extend(&sym);
        let str_off = f.len() as u64;
        f.extend(strtab);
        let shstr_off = f.len() as u64;
        f.extend(shstr);
        while !f.len().is_multiple_of(8) {
            f.push(0);
        }
        let shoff = f.len() as u64;
        let sh = |name: u32, kind: u32, flags: u64, addr: u64, off: u64, size: u64, link: u32, ent: u64| {
            let mut h = vec![0u8; 64];
            h[0..4].copy_from_slice(&name.to_le_bytes());
            h[4..8].copy_from_slice(&kind.to_le_bytes());
            h[8..16].copy_from_slice(&flags.to_le_bytes());
            h[16..24].copy_from_slice(&addr.to_le_bytes());
            h[24..32].copy_from_slice(&off.to_le_bytes());
            h[32..40].copy_from_slice(&size.to_le_bytes());
            h[40..44].copy_from_slice(&link.to_le_bytes());
            h[56..64].copy_from_slice(&ent.to_le_bytes());
            h
        };
        f.extend(vec![0u8; 64]);
        f.extend(sh(1, 1, 6, 0x1000, text_off, text.len() as u64, 0, 0));
        f.extend(sh(7, SHT_SYMTAB, 0, 0, sym_off, sym.len() as u64, 3, 24));
        f.extend(sh(15, 3, 0, 0, str_off, strtab.len() as u64, 0, 0));
        f.extend(sh(23, 3, 0, 0, shstr_off, shstr.len() as u64, 0, 0));
        f[0x28..0x30].copy_from_slice(&shoff.to_le_bytes());
        f[0x3a..0x3c].copy_from_slice(&64u16.to_le_bytes());
        f[0x3c..0x3e].copy_from_slice(&5u16.to_le_bytes());
        f[0x3e..0x40].copy_from_slice(&4u16.to_le_bytes());
        f
    }

    #[test]
    fn reads_sections_symbols_and_ranges() {
        let data = sample();
        let elf = Elf::parse(&data).unwrap();
        assert_eq!(elf.machine, EM_AARCH64);
        let names: Vec<&str> = elf.sections.iter().map(|s| s.name.as_str()).collect();
        assert_eq!(names, ["", ".text", ".symtab", ".strtab", ".shstrtab"]);
        let f = elf.symbol("f").unwrap();
        // `$x` at the same address is a mapping symbol: the range ends at `g`.
        assert_eq!(elf.symbol_range(f).unwrap(), (0x1000, 0x1008, "next symbol"));
        let g = elf.symbol("g").unwrap();
        assert_eq!(elf.symbol_range(g).unwrap(), (0x1008, 0x100c, "section end"));
        assert_eq!(elf.bytes_at(0x1004, 4).unwrap(), [0xc0, 0x03, 0x5f, 0xd6]);
        assert!(elf.bytes_at(0x100a, 4).is_err());
        assert!(Elf::parse(b"\x7fELF\x01\x01").is_err());
    }
}

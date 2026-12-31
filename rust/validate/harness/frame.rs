
// Runs calls read from stdin on pt-os's `src/mem/frame.rs`, compiled by
// rustc, and prints what `lean/frame.lean` prints for the translation.

fn main() {
    map_memory();
    std::panic::set_hook(Box::new(|_| {}));
    let initial = frame::probe_save();
    let mut words: Vec<usize> = vec![];
    let mut stopped = false;
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let (call, look) = line.split_once('|').unwrap_or((&line, ""));
        let nums = |s: &str| -> Vec<usize> { s.split_whitespace().map(|x| x.parse().unwrap()).collect() };
        let (name, args) = call.split_once(' ').unwrap_or((call, ""));
        let a = nums(args);
        if name == "words" {
            words = a;
            continue;
        }
        if name == "sequence" {
            frame::probe_restore(&initial);
            fill_memory();
            stopped = false;
            writeln!(out, "sequence").unwrap();
            continue;
        }
        if stopped {
            continue;
        }
        let r = std::panic::catch_unwind(|| -> Vec<u64> {
            match name {
                "init" => {
                    inputs::set(&a);
                    frame::init();
                    vec![]
                }
                "alloc" => frame::alloc_frame().map_or(vec![0], |pa| vec![1, pa as u64]),
                "tryFree" => vec![match frame::try_free_frame(a[0]) {
                    Ok(()) => 0,
                    Err(frame::FreeError::BadFrame) => 1,
                    Err(frame::FreeError::DoubleFree) => 2,
                }],
                "free" => {
                    frame::free_frame(a[0]);
                    vec![]
                }
                "stats" => {
                    let s = frame::frame_stats();
                    vec![s.total as u64, s.free as u64]
                }
                "poke" => {
                    assert!(WINDOW.contains(&a[0]) && WINDOW.contains(&(a[0] + 7)));
                    unsafe { (a[0] as *mut u64).write(a[1] as u64) };
                    vec![]
                }
                _ => std::process::exit(4),
            }
        });
        match r {
            Err(_) => {
                stopped = true;
                writeln!(out, "1").unwrap();
            }
            Ok(vals) => {
                write!(out, "0").unwrap();
                for v in vals.into_iter().chain(frame::probe_state(&words)) {
                    write!(out, " {v}").unwrap();
                }
                for x in nums(look) {
                    assert!(WINDOW.contains(&x) && WINDOW.contains(&(x + 7)));
                    write!(out, " {}", unsafe { (x as *const u64).read() }).unwrap();
                }
                writeln!(out).unwrap();
            }
        }
    }
}

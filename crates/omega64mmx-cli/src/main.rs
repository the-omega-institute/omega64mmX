#![forbid(unsafe_code)]
use std::{env, fs, io::Read, path::Path, process::ExitCode};

// verus-boundary 7601b985a3a6fe0085c33807b95c6acba1df89ff8382e6bea4ee4ffec7a3584d Opens bounded files and reports the first difference returned by the verified comparator.
fn compare(path: &Path, expected: &str) -> Result<(), String> {
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|f| f.take(expected.len() as u64 + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("{} {e}", path.display()))?;
    if let Some(i) = omega64mmx_core::mismatch(expected.as_bytes(), &bytes) {
        return Err(format!("unexpected {} at byte {i}", path.display()));
    }
    Ok(())
}

// 3*2^256 loses its single factor of 3, then one factor of 2 per step.
// Division by 4 is never tried until neither 3 nor 2 divides the state.
// verus-boundary e2173062c1277874e1918603078fa638b148acf22c9616401030a006a51ad545 Renders the independently specified powers of two and three as source, node table and output bytes. This finite fixture is checked by integer reasoning, mutation and replay, not a general proof.
fn trajectory(dir: &Path) -> Result<(), String> {
    compare(Path::new("tests/ordered.rules"), "1280\n0 1024\n0 1\n0 2\n")?;
    compare(
        &dir.join("trajectory"),
        concat!(
            "0 0 383 0 128 1280 129 continue\n",
            "1 383 384 128 128 129 1 continue\n",
            "2 767 6 256 1 1 0 halt\n"
        ),
    )?;
    for (part, range) in [0..128, 128..256, 256..258].into_iter().enumerate() {
        let (mut source, mut goals, mut nodes) = (String::new(), String::new(), String::new());
        let mut prior = None;
        let mut row = 0;
        for t in range {
            let x = if t == 0 { 1280 } else { 257 - t };
            let (operand, refs, raw) = match prior {
                Some(prev) => (format!("${prev}"), 1, prev),
                None => (x.to_string(), 0, x),
            };
            let attempts: &[(&str, u32, u32)] = match t {
                0 => &[("hit", 1024, 1), ("step", 1024, 256)],
                257 => &[("hit", 1024, 0), ("hit", 1, 0), ("hit", 2, 0)],
                _ => &[("hit", 1024, 0), ("hit", 1, 1), ("step", 1, x - 1)],
            };
            for &(op, d, value) in attempts {
                let view = if op == "step" {
                    prior = Some(row);
                    "prime64"
                } else {
                    "bool1"
                };
                source += &format!("{op} {operand} 0 {d}\n");
                goals += &format!("{op} {x} 0 {d} {value}\n");
                nodes += &format!(
                    "{row} {} {op} {view} {refs} {raw} 0 {d} {x} 0 {d} {value}\n",
                    row + 1
                );
                row += 1;
            }
        }
        for (ext, expected) in [("o64", source), ("nodes", nodes), ("actual", goals)] {
            compare(&dir.join(format!("part{part}.{ext}")), &expected)?;
        }
    }
    Ok(())
}

// verus-boundary acadeaa9b56093920c9181cfb37d92ee0ee22bb8bbb3f28d00ddd36cb188b9ae Reads Rust output and reports the position returned by the verified comparison.
fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let first = args.next();
    if first.as_deref() == Some(std::ffi::OsStr::new("--trajectory")) {
        let (Some(root), None) = (args.next(), args.next()) else {
            return ExitCode::from(2);
        };
        if let Err(error) = trajectory(Path::new(&root)) {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
        println!("3 ordered parts, 773 rows, 257 transitions, 516 guards, final state 0");
        return ExitCode::SUCCESS;
    }
    let (Some(path), None) = (first, args.next()) else {
        return ExitCode::from(2);
    };
    let Ok(actual) = fs::read(path) else {
        return ExitCode::from(2);
    };
    let expected = include_bytes!("../../../tests/ch38.goal");
    if let Some(i) = omega64mmx_core::mismatch(expected, &actual) {
        let line = 1 + expected[..i].iter().filter(|b| **b == b'\n').count();
        eprintln!("unexpected observation at line {line}, byte {i}");
        return ExitCode::FAILURE;
    }
    println!("Rust output matches every expected observation");
    ExitCode::SUCCESS
}

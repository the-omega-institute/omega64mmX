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

// Keep complete groups with local references. The extra rows probe the
// reverse direction and word boundaries absent from the book program.
// verus-boundary e612e9b3d5196cfeb41633ade79ccee78471dcc612f4333eec2b86993609df13 Selects complete book groups, rebases earlier references and appends fixed boundary cases. Verification of the resulting certificate is separate.
fn selector_inputs(src: &str, goals: &str) -> Result<(String, String), String> {
    use std::fmt::Write;
    let mut source = String::new();
    let mut target = String::new();
    let mut ops = src
        .lines()
        .map(|line| line.split('#').next().unwrap().trim())
        .filter(|s| !s.is_empty());
    let mut outputs = goals.lines();
    let mut indices = [None; 75];
    let mut local = 0usize;
    for i in 0..75usize {
        let line = ops.next().ok_or("missing node")?;
        let goal = outputs.next().ok_or("missing goal")?;
        if !matches!(i, 0..=11 | 31..=46 | 49..=74) {
            continue;
        }
        let mut parts = line.split_ascii_whitespace();
        let op = parts.next().ok_or("missing opcode")?;
        if goal.split_ascii_whitespace().next() != Some(op) {
            return Err(format!("opcode mismatch at {i}"));
        }
        source.push_str(op);
        for _ in 0..3 {
            let token = parts.next().ok_or("missing slot")?;
            source.push(' ');
            if let Some(raw) = token.strip_prefix('$') {
                let k = raw.parse::<usize>().map_err(|_| "bad reference")?;
                let index = indices
                    .get(k)
                    .copied()
                    .flatten()
                    .ok_or_else(|| format!("external selector reference at {i}"))?;
                source.push('$');
                write!(source, "{index}").unwrap();
            } else {
                source.push_str(token);
            }
        }
        if parts.next().is_some() {
            return Err("extra slot".into());
        }
        source.push('\n');
        writeln!(target, "{goal}").unwrap();
        indices[i] = Some(local);
        local += 1;
    }
    if ops.next().is_some() || outputs.next().is_some() {
        return Err("unexpected ch38 length".into());
    }
    for (node, goal) in [
        ("neg 1 0 0", "neg 1 0 0 18446744073709551615"),
        ("neg 0 0 0", "neg 0 0 0 0"),
        (
            "count 18446744073709551615 0 0",
            "count 18446744073709551615 0 0 64",
        ),
        ("eyes 0 0 0", "eyes 0 0 0 30"),
        ("plane 32 0 0", "plane 32 0 0 4294967295"),
        ("meet $51 $58 0", "meet 4398048608256 4294967295 0 2097152"),
        ("and 3 6 0", "and 3 6 0 2"),
        ("xor 3 6 0", "xor 3 6 0 5"),
        ("shl 1 63 0", "shl 1 63 0 9223372036854775808"),
        (
            "plus 18446744073709551615 1 0",
            "plus 18446744073709551615 1 0 0",
        ),
        ("hit 511 1 1024", "hit 511 1 1024 0"),
        ("step 511 1 1024", "step 511 1 1024 511"),
        ("hit 256 255 1", "hit 256 255 1 1"),
        ("step 256 255 1", "step 256 255 1 510"),
    ] {
        writeln!(source, "{node}").unwrap();
        writeln!(target, "{goal}").unwrap();
    }
    Ok((source, target))
}

// verus-boundary 22934d42c0d539b747ed129f9cd1f9f470f385741c66cdef3b543ec4d30e21b0 Writes fresh selector input files or compares submitted files against the local source and goals.
fn selectors(root: &Path, produce: bool) -> Result<(), String> {
    let (source, goal) = selector_inputs(
        include_str!("../../../tests/ch38.o64"),
        include_str!("../../../tests/ch38.goal"),
    )?;
    for (name, data) in [("selector.o64", &source), ("selector.goal", &goal)] {
        let file = root.join(name);
        if produce {
            use std::io::Write;
            fs::File::create_new(file)
                .and_then(|mut f| f.write_all(data.as_bytes()))
                .map_err(|e| e.to_string())?;
        } else {
            compare(&file, data)?;
        }
    }
    if !produce {
        compare(&root.join("selector.actual"), &goal)?;
    }
    Ok(())
}

#[cfg(test)]
mod selector_tests {
    use super::selector_inputs;
    const SRC: &str = include_str!("../../../tests/ch38.o64");
    const GOAL: &str = include_str!("../../../tests/ch38.goal");

    #[test]
    fn both_directions_and_full_words() {
        let (src, goal) = selector_inputs(SRC, GOAL).unwrap();
        assert_eq!(src.lines().count(), 68);
        assert_eq!(src.lines().nth(10), Some("hit $9 0x4000000100000 0x401"));
        assert_eq!(src.lines().nth(11), Some("step $9 0x4000000100000 0x401"));
        assert_eq!(src.lines().nth(53), Some("meet $51 $52 0"));
        assert_eq!(src.lines().nth(59), Some("meet $51 $58 0"));
        for (i, mask) in [
            (2, 8),
            (3, 56),
            (15, 1),
            (16, 42),
            (17, 47),
            (18, 2),
            (38, 1u64 << 42),
            (51, (1 << 21) | (1 << 42)),
            (53, 1 << 42),
            (56, 64),
            (57, 30),
            (59, 1 << 21),
            (62, 1 << 63),
            (63, 0),
            (64, 0),
            (65, 511),
            (66, 1),
            (67, 510),
        ] {
            assert_eq!(
                goal.lines()
                    .nth(i)
                    .unwrap()
                    .split_whitespace()
                    .last()
                    .unwrap()
                    .parse::<u64>()
                    .unwrap(),
                mask
            );
        }
    }
    #[test]
    fn only_backward_local_references() {
        for end in [
            "meet $48 $73 0",
            "meet $12 $73 0",
            "meet $74 $73 0",
            "meet $75 $73 0",
            "meet $72 $73 0 0",
            "",
        ] {
            assert!(selector_inputs(&SRC.replace("meet $72 $73 0", end), GOAL).is_err());
        }
        assert!(selector_inputs(SRC, &format!("{GOAL}\nextra")).is_err());
    }
}

// verus-boundary 09506ee40b545756957478e8a628b746d802a8809991a3a6fda0a5d6e25009ed Dispatches the supplied bundle paths and reports external comparison failures.
fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let first = args.next();
    let mode = first.as_deref().and_then(|s| s.to_str());
    if matches!(mode, Some("--selector-inputs" | "--selectors")) {
        let (Some(root), None) = (args.next(), args.next()) else {
            return ExitCode::from(2);
        };
        if let Err(error) = selectors(Path::new(&root), mode == Some("--selector-inputs")) {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
        return ExitCode::SUCCESS;
    }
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

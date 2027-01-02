#![forbid(unsafe_code)]
mod claims;
mod finite;
mod progress;
mod tick;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum Finding {
    Invalid = 1,
    Empty = 3,
    Unknown = 4,
    OutOfRange = 5,
    Counterexample = 6,
}

type Verdict<T> = Result<T, (Finding, String)>;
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
// verus-boundary a3790918abdeee38e1824f7b9ac5350d977676dff0d1d66ce8026bafcde27881 Renders the independently specified powers of two and three as source, node table and output bytes. This finite fixture is checked by integer reasoning, mutation and replay, not a general proof.
fn trajectory(dir: &Path, prepare: bool) -> Result<(), String> {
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
        if prepare {
            use std::io::Write;
            fs::File::create_new(dir.join(format!("part{part}.goal")))
                .and_then(|mut file| file.write_all(goals.as_bytes()))
                .map_err(|e| e.to_string())?;
        }
        for (ext, expected) in [("o64", source), ("nodes", nodes), ("actual", goals)] {
            if prepare && ext == "actual" {
                continue;
            }
            compare(&dir.join(format!("part{part}.{ext}")), &expected)?;
        }
    }
    if !prepare {
        progress::verify(dir, include_str!("../../../tests/ordered.rules"))?;
    }
    Ok(())
}

// Preserve every book row and reference. The extra rows probe the
// reverse direction and word boundaries absent from the book program.
// verus-boundary 1a772ced28a0a766e06b095caca958ae6e009b3ff145b33ffd94f6c2136a3531 Builds the extension and calls the verified graph check on both source texts. Input selection and serialization remain external.
fn selector_inputs(src: &str, goals: &str) -> Result<(String, String), String> {
    use std::fmt::Write;
    let mut source = String::new();
    let mut target = String::new();
    let mut ops = src
        .lines()
        .map(|line| line.split('#').next().unwrap().trim())
        .filter(|s| !s.is_empty());
    let mut outputs = goals.lines();
    for i in 0..75usize {
        let line = ops.next().ok_or("missing node")?;
        let goal = outputs.next().ok_or("missing goal")?;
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
                if k >= i {
                    return Err(format!("forward selector reference at {i}"));
                }
            }
            source.push_str(token);
        }
        if parts.next().is_some() {
            return Err("extra slot".into());
        }
        source.push('\n');
        writeln!(target, "{goal}").unwrap();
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
        ("meet $72 $79 0", "meet 4398048608256 4294967295 0 2097152"),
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
        ("plus 0 1 0", "plus 0 1 0 1"),
        ("shl 1 $89 0", "shl 1 1 0 2"),
        ("plane $90 $90 0", "plane 2 2 0 14757395258967641292"),
        (
            "shr $91 $89 0",
            "shr 14757395258967641292 1 0 7378697629483820646",
        ),
        (
            "dot 0x8000800080008000 0x8000800080008000 0",
            "dot 9223512776490647552 9223512776490647552 0 4294967296",
        ),
        ("times $93 $93 0", "times 4294967296 4294967296 0 0"),
        ("tick 0 1 0", "tick 0 1 0 1"),
        ("div 0 1 0", "div 0 1 0 0"),
        (
            "rem 1 18446744073709551615 0",
            "rem 1 18446744073709551615 0 1",
        ),
    ] {
        writeln!(source, "{node}").unwrap();
        writeln!(target, "{goal}").unwrap();
    }
    claims::verify(&source, &target)?;
    if !omega64mmx_core::claims::book_source(src.as_bytes(), false) {
        return Err("section 38.25 book graph mismatch".into());
    }
    Ok((source, target))
}

// verus-boundary 7279dbc16ff362dcb2ba9fa6be4350d394bffae76d06a817044084ff793f123f Writes the selector inputs or checks the node file and outputs against the local request.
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
        tick::verify_file(&root.join("selector.nodes"), &source, &goal)
            .map_err(|(_, error)| error)?;
        let mask = goal
            .lines()
            .nth(71)
            .and_then(|row| row.split_ascii_whitespace().nth(4))
            .and_then(|word| word.parse::<u64>().ok())
            .ok_or("missing No11 mask")?;
        let addresses: Vec<_> = (0..64).filter(|i| mask & (1u64 << i) != 0).collect();
        println!("No11 node 71 = {addresses:?}");
    }
    Ok(())
}

#[cfg(test)]
mod selector_tests {
    use super::selector_inputs;
    const SRC: &str = include_str!("../../../tests/ch38.o64");
    const GOAL: &str = include_str!("../../../tests/ch38.goal");

    #[test]
    fn contract_is_independent_of_candidate_targets() {
        let (src, goal) = selector_inputs(SRC, GOAL).unwrap();
        let rewired = src.replace("meet $72 $73 0", "meet $72 $54 0");
        assert!(selector_inputs(
            &rewired.lines().take(75).collect::<Vec<_>>().join("\n"),
            include_str!("../../../tests/ch38.goal")
        )
        .unwrap_err()
        .contains("node 74"));
        let reversed = SRC.replace("plane 32 32 0\nmeet $72 $73", "plane 32 0 0\nmeet $72 $73");
        let changed = GOAL.replace(
            "plane 32 32 0 18446744069414584320\nmeet 4398048608256 18446744069414584320 0 4398046511104",
            "plane 32 0 0 4294967295\nmeet 4398048608256 4294967295 0 2097152",
        );
        assert_ne!(reversed, SRC);
        assert!(changed.lines().take(73).eq(GOAL.lines().take(73)));
        assert!(changed.lines().skip(73).eq(goal.lines().skip(79).take(2)));
        assert_eq!(
            selector_inputs(&reversed, &changed).unwrap_err(),
            "section 38.25 graph mismatch at node 73"
        );
        let wrong_total = goal.replace("minus 512 343 0 169", "minus 512 343 0 170");
        assert_ne!(goal, wrong_total);
        assert!(super::claims::verify(&src, &wrong_total).is_err());
        let weak = goal.replace("4398046511104\n", "5497558138880\n");
        assert_eq!(
            super::claims::verify(&src, &weak).unwrap_err(),
            "node 59 first disagreement at address 40"
        );
        assert!(
            super::claims::verify(&src.lines().take(75).collect::<Vec<_>>().join("\n"), &goal)
                .unwrap_err()
                .contains("node 79")
        );
    }

    #[test]
    fn both_directions_and_full_words() {
        let (src, goal) = selector_inputs(SRC, GOAL).unwrap();
        assert_eq!(src.lines().count(), 98);
        let original = SRC
            .lines()
            .map(|l| l.split('#').next().unwrap().trim())
            .filter(|l| !l.is_empty());
        assert!(src.lines().take(75).eq(original));
        assert!(goal.lines().take(75).eq(GOAL.lines()));
        assert_eq!(src.lines().nth(80), Some("meet $72 $79 0"));
        for (i, mask) in [
            (2, 8),
            (3, 56),
            (12, 18),
            (14, 108),
            (19, 7),
            (20, 8),
            (22, 64),
            (23, 47),
            (24, 55),
            (25, 8),
            (27, 8),
            (28, 0),
            (29, 1),
            (30, u64::MAX),
            (34, 1),
            (35, 42),
            (36, 47),
            (37, 2),
            (59, 1u64 << 42),
            (72, (1 << 21) | (1 << 42)),
            (74, 1 << 42),
            (77, 64),
            (78, 30),
            (80, 1 << 21),
            (83, 1 << 63),
            (84, 0),
            (85, 0),
            (86, 511),
            (87, 1),
            (88, 510),
            (93, 1 << 32),
            (94, 0),
            (95, 1),
            (96, 0),
            (97, 1),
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
    fn shifted_selector_uses_the_original_graph() {
        let (src, goal) = selector_inputs(SRC, GOAL).unwrap();
        let book = omega64mmx_core::claims::book_source;
        assert!(book(SRC.as_bytes(), false) && book(src.as_bytes(), true));
        assert!(!book(SRC.as_bytes(), true) && !book(src.as_bytes(), false));
        assert!(!book(
            src.lines()
                .take(97)
                .collect::<Vec<_>>()
                .join("\n")
                .as_bytes(),
            true
        ));
        for (line, changed, node) in [
            ("minus 512 343 0", "minus 513 344 0", 39),
            ("plane 42 42 0", "plane 40 40 0", 41),
            ("count $43 0 0", "count $42 0 0", 44),
            ("count $43 0 0", "count 7932808202039 0 0", 44),
            ("meet $42 $43 0", "meet $42 $42 0", 45),
            ("shr $45 42 0", "shr $45 42 1", 46),
            ("meet $72 $73 0", "meet $72 $54 0", 74),
            ("meet $72 $73 0", "meet $72 $72 0", 74),
            ("plane 32 32 0\nmeet $72", "plane 32 0 0\nmeet $72", 73),
            ("meet $72 $79 0", "meet $72 $73 0", 80),
        ] {
            let altered = src.replace(line, changed);
            assert_ne!(altered, src);
            assert!(
                !book(altered.as_bytes(), true),
                "accepted altered selector node {node}"
            );
            if node < 75 {
                let changed_book = SRC.replace(line, changed);
                assert_ne!(changed_book, SRC);
                assert!(
                    !book(changed_book.as_bytes(), false),
                    "accepted altered book node {node}"
                );
            }
            assert!(
                super::claims::verify(&altered, &goal).is_err(),
                "accepted altered node {node}"
            );
        }
    }
    #[test]
    fn only_backward_local_references() {
        for end in [
            "meet $x $73 0",
            "meet $72 $74 0",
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

// verus-boundary c2d119a1a1530e258444eff2be0775b13229b2f1e87b3b76be5521b02fdb4222 Dispatches the supplied bundle paths and reports external comparison failures.
fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let first = args.next();
    let mode = first.as_deref().and_then(|s| s.to_str());
    if matches!(
        mode,
        Some("--throat42-nodes" | "--agency-gain-nodes" | "--agency-boundary-nodes")
    ) {
        let (Some(name), Some(nodes), None) = (args.next(), args.next(), args.next()) else {
            return ExitCode::from(2);
        };
        macro_rules! fixture {
            ($prefix:literal, $id:literal) => {
                (
                    include_str!(concat!("../../../tests/observer/", $prefix, $id, ".o64")),
                    include_str!(concat!("../../../tests/observer/", $prefix, $id, ".goal")),
                )
            };
        }
        let (source, goal) = match (mode, name.to_str()) {
            (Some("--throat42-nodes"), Some("step")) => fixture!("throat42-", "step"),
            (Some("--throat42-nodes"), Some("memory")) => fixture!("throat42-", "memory"),
            (Some("--throat42-nodes"), Some("agency")) => fixture!("throat42-", "agency"),
            (Some("--throat42-nodes"), Some("fold")) => fixture!("throat42-", "fold"),
            (Some("--throat42-nodes"), Some("hot")) => fixture!("throat42-", "hot"),
            (Some("--agency-gain-nodes"), Some("live")) => fixture!("agency-gain-", "live"),
            (Some("--agency-gain-nodes"), Some("cut")) => fixture!("agency-gain-", "cut"),
            (Some("--agency-boundary-nodes"), Some("cold")) => fixture!("agency-boundary-", "cold"),
            (Some("--agency-boundary-nodes"), Some("bath")) => fixture!("agency-boundary-", "bath"),
            _ => return ExitCode::from(2),
        };
        return match tick::verify_file(Path::new(&nodes), source, goal) {
            Ok(_) => ExitCode::SUCCESS,
            Err((kind, error)) => {
                eprintln!("{error}");
                ExitCode::from(kind as u8)
            }
        };
    }
    if mode == Some("--tick-check") {
        let (Some(nodes), None) = (args.next(), args.next()) else {
            return ExitCode::from(2);
        };
        match tick::verify_file(
            Path::new(&nodes),
            include_str!("../../../tests/ch38.o64"),
            include_str!("../../../tests/ch38.goal"),
        ) {
            Ok(stats) if stats.clocks == 2 && stats.steps == 9 => {
                println!("Book tick: nodes 25 and 26, 9 checked remainder steps");
                return ExitCode::SUCCESS;
            }
            Ok(stats) => eprintln!("Unexpected book tick totals: {stats:?}"),
            Err((kind, error)) => {
                eprintln!("{error}");
                return ExitCode::from(kind as u8);
            }
        }
        return ExitCode::FAILURE;
    }
    if matches!(mode, Some("--finite-inputs" | "--finite-check")) {
        let (Some(root), None) = (args.next(), args.next()) else {
            return ExitCode::from(2);
        };
        let result = if mode == Some("--finite-inputs") {
            finite::write(Path::new(&root)).map_err(|e| (Finding::Unknown, e.to_string()))
        } else {
            finite::verify(Path::new(&root))
        };
        if let Err((kind, message)) = result {
            eprintln!("{message}");
            return ExitCode::from(kind as u8);
        }
        return ExitCode::SUCCESS;
    }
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
    if matches!(mode, Some("--trajectory" | "--trajectory-inputs")) {
        let (Some(root), None) = (args.next(), args.next()) else {
            return ExitCode::from(2);
        };
        if let Err(error) = trajectory(Path::new(&root), mode == Some("--trajectory-inputs")) {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
        if mode == Some("--trajectory") {
            println!("3 ordered parts, 773 rows, 257 transitions, 516 guards, final state 0");
        }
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

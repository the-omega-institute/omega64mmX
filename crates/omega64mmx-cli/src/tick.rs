use super::{Finding, Verdict};
use omega64lang_core::{layout, Layout};
use omega64mmx_core::arithmetic_source::rust_names;
use std::{fs::File, io::Read, path::Path};

const MAX_ROWS: usize = 4096;
const MAX_BYTES: u64 = 512 * 1024;

#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Statistics {
    pub clocks: usize,
    pub steps: usize,
    pub long_clocks: Vec<(u64, u64, usize)>,
}

// verus-boundary 6f2bcfc7fec9128fba23a969fc64f158325881b100811178489a8fb8d0745d21 Reads bounded external bytes and associates replay diagnostics with the file.
pub(super) fn verify_file(path: &Path, source: &str, goals: &str) -> Verdict<Statistics> {
    let mut bytes = Vec::new();
    File::open(path)
        .and_then(|file| file.take(MAX_BYTES + 1).read_to_end(&mut bytes))
        .map_err(|error| (Finding::Unknown, format!("{}: {error}", path.display())))?;
    if bytes.len() as u64 > MAX_BYTES {
        return Err((
            Finding::OutOfRange,
            format!("{}: exceeds 512 KiB", path.display()),
        ));
    }
    let nodes = std::str::from_utf8(&bytes)
        .map_err(|error| (Finding::Invalid, format!("{}: {error}", path.display())))?;
    verify(source, goals, nodes)
        .map_err(|error| (Finding::Invalid, format!("{}: {error}", path.display())))
}

// verus-boundary 812b995f101bf6124a38bb5fbd7a0b12e2b897f0160e461316cf1bc38a99bfdd Parses the word literals in the receiver's committed or generated source.
fn source_word(token: &str) -> Option<u64> {
    if let Some(hex) = token.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).ok()
    } else {
        decimal(token)
    }
}

// verus-boundary 281263ea3876ae5ed32968b601508773be27beb5933c70c1f0feed2bf3c88600 Uses the standard library to parse and check canonical decimal node words.
fn decimal(token: &str) -> Option<u64> {
    let value: u64 = token.parse().ok()?;
    (value.to_string() == token).then_some(value)
}

// Binary GCD gives an independent invariant for the ordinary-remainder trace.
// verus-boundary 6d75d96e5e08c00effd2e2447d7c29a5267349d196be87a0bc5f608de7ee475e Computes the independent GCD by shifts and subtraction for the concrete trace checks.
fn gcd(mut a: u64, mut b: u64) -> u64 {
    if a == 0 || b == 0 {
        return a | b;
    }
    let shared_twos = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    while b != 0 {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
    }
    a << shared_twos
}

// verus-boundary ef9e578156bc289fe1a80c14e1f3712b929225de2fbdbffa461281f35b36607b Checks every submitted remainder, descent, GCD and natural stop before accepting the result count.
fn remainders(mut a: u64, mut b: u64, out: u64, trace: &[&str]) -> Result<(), String> {
    if b == 0 {
        return Err("zero initial divisor".into());
    }
    let common = gcd(a, b);
    for (i, token) in trace.iter().enumerate() {
        let step = i + 1;
        if b == 0 {
            return Err(format!("step {step}: extra remainder after termination"));
        }
        let r = decimal(token).ok_or_else(|| format!("step {step}: invalid remainder {token}"))?;
        let expected = a % b;
        if r != expected {
            return Err(format!(
                "step {step}: expected remainder {expected}, got {r}"
            ));
        }
        if r >= b || gcd(b, r) != common {
            return Err(format!("step {step}: descent or common divisors changed"));
        }
        (a, b) = (b, r);
    }
    if b != 0 {
        return Err(format!(
            "step {}: missing remainder, divisor {b} is still nonzero",
            trace.len() + 1
        ));
    }
    if trace.len() as u64 != out {
        return Err(format!("{} steps, expected {out}", trace.len()));
    }
    Ok(())
}

// verus-boundary f25e2241649eeb5cd77e808a087103a96f866a721846c21d7743626e07567b97 Decodes the node text, reconstructs source references and compares the declared views with layout results.
fn verify(source: &str, goals: &str, nodes: &str) -> Result<Statistics, String> {
    let mut goal_rows = goals.lines();
    let mut node_rows = nodes.split_inclusive('\n');
    let mut outputs = Vec::new();
    let mut views = Vec::new();
    let names = rust_names();
    let mut stats = Statistics::default();
    for (index, line) in source.lines().enumerate() {
        let physical = index + 1;
        let code = line.split_once('#').map_or(line, |(code, _)| code);
        let source_fields: Vec<_> = code.split_ascii_whitespace().collect();
        if source_fields.is_empty() {
            continue;
        }
        let row = outputs.len();
        let location = format!("node {row} source line {physical}");
        if row == MAX_ROWS {
            return Err(format!("{location}: exceeds 4096 rows"));
        }
        let &[op, x, y, z] = source_fields.as_slice() else {
            return Err(format!(
                "{location}: expected opcode and three source operands"
            ));
        };
        let (mut refs, mut raw, mut resolved) = (0, [0; 3], [0; 3]);
        let mut inputs = [None; 3];
        for (slot, token) in [x, y, z].into_iter().enumerate() {
            let reference = token.strip_prefix('$');
            let value = match reference {
                Some(token) => token.parse().ok(),
                None => source_word(token),
            }
            .ok_or_else(|| format!("{location}: invalid source operand {}", slot + 1))?;
            raw[slot] = value;
            resolved[slot] = if reference.is_some() {
                refs |= 1 << slot;
                let prior = usize::try_from(value)
                    .ok()
                    .filter(|&i| i < outputs.len())
                    .ok_or_else(|| format!("{location}: invalid prior row {value}"))?;
                inputs[slot] = Some(views[prior]);
                outputs[prior]
            } else {
                value
            };
        }
        let goal = goal_rows
            .next()
            .ok_or_else(|| format!("{location}: missing goal"))?;
        let goal_fields: Vec<_> = goal.split_ascii_whitespace().collect();
        let &[name, a, b, c, out] = goal_fields.as_slice() else {
            return Err(format!("{location}: invalid goal shape"));
        };
        if name != op || [a, b, c].map(decimal) != resolved.map(Some) {
            return Err(format!(
                "{location}: goal operation or resolved operands differ"
            ));
        }
        let out = decimal(out).ok_or_else(|| format!("{location}: invalid goal result"))?;
        let supplied = node_rows
            .next()
            .and_then(|line| line.strip_suffix('\n'))
            .ok_or_else(|| format!("{location}: missing or unterminated node row"))?;
        let fields: Vec<_> = supplied.split_ascii_whitespace().collect();
        let [ordinal, original, operation, view, reference_bits, rx, ry, rz, ax, ay, az, result, trace @ ..] =
            fields.as_slice()
        else {
            return Err(format!("{location}: expected twelve node fields"));
        };
        if decimal(ordinal) != Some(row as u64) || decimal(original) != Some(physical as u64) {
            return Err(format!("{location}: ordinal or original line differs"));
        }
        if *operation != op {
            return Err(format!("{location}: operation differs"));
        }
        if decimal(reference_bits) != Some(refs) || [*rx, *ry, *rz].map(decimal) != raw.map(Some) {
            return Err(format!("{location}: reference bits or raw operands differ"));
        }
        if [*ax, *ay, *az].map(decimal) != resolved.map(Some) || decimal(result) != Some(out) {
            return Err(format!("{location}: resolved operands or result differ"));
        }
        let code = names
            .iter()
            .position(|&name| name == op.as_bytes())
            .ok_or_else(|| format!("{location}: unknown operation {op}"))?;
        let [x, y, z] = inputs;
        let result_view = layout(code as u64 + 1, x, y, z)
            .map_err(|slot| format!("{location}: incompatible layout at operand {slot}"))?;
        let expected = match result_view {
            Layout::Matrix => "matrix64",
            Layout::Board => "board64",
            Layout::Cell => "cell6",
            Layout::Slots => "slots64",
            Layout::Prime => "prime64",
            Layout::Bool => "bool1",
            Layout::Signed => "signed64",
            Layout::Word => "word64",
        };
        if *view != expected {
            return Err(format!("{location}: expected view {expected}, got {view}"));
        }

        if op == "tick" {
            if refs & 4 != 0 || raw[2] != 0 {
                return Err(format!(
                    "{location}: tick requires literal zero third operand"
                ));
            }
            remainders(resolved[0], resolved[1], out, trace)
                .map_err(|error| format!("{location}: {error}"))?;
            stats.clocks += 1;
            stats.steps += trace.len();
            if trace.len() >= 8 {
                stats
                    .long_clocks
                    .push((resolved[0], resolved[1], trace.len()));
            }
        } else if !trace.is_empty() {
            return Err(format!("{location}: unexpected trace on {op}"));
        }
        outputs.push(out);
        views.push(result_view);
    }
    if goal_rows.next().is_some() || node_rows.next().is_some() {
        return Err(format!(
            "unexpected goal or node after {} rows",
            outputs.len()
        ));
    }
    Ok(stats)
}

#[cfg(test)]
mod tests {
    use super::{verify, Statistics};

    const SOURCE: &str = "# receiver\nplus 0x37 0 0\n\ntick $0 34 0\ntick 64 8 0\n";
    const GOAL: &str = "plus 55 0 0 55\ntick 55 34 0 8\ntick 64 8 0 1\n";
    const NODES: &str = concat!(
        "0 2 plus word64 0 55 0 0 55 0 0 55\n",
        "1 4 tick word64 1 0 34 0 55 34 0 8 21 13 8 5 3 2 1 0\n",
        "2 5 tick word64 0 64 8 0 64 8 0 1 0\n"
    );

    #[test]
    fn closed_clock_rows_bind_physical_lines_and_references() {
        assert_eq!(
            verify(SOURCE, GOAL, NODES).unwrap(),
            Statistics {
                clocks: 2,
                steps: 9,
                long_clocks: vec![(55, 34, 8)],
            }
        );
        assert_eq!(
            verify(
                "tick 0 1 0\n",
                "tick 0 1 0 1\n",
                "0 1 tick word64 0 0 1 0 0 1 0 1 0\n"
            )
            .unwrap()
            .steps,
            1
        );
        assert_eq!(super::gcd(u64::MAX, u64::MAX), u64::MAX);
        assert_eq!(super::gcd(1 << 63, 1 << 62), 1 << 62);
    }

    #[test]
    fn rejects_first_trace_error() {
        for (from, to, first) in [
            (
                "21 13 8",
                "21 12 8",
                "step 2: expected remainder 13, got 12",
            ),
            ("21 13 8", "21 8", "step 2: expected remainder 13, got 8"),
            ("2 1 0\n", "2 1\n", "step 8: missing remainder"),
            (
                "21 13 8 5 3 2 1 0",
                "21 0",
                "step 2: expected remainder 13, got 0",
            ),
            ("2 1 0\n", "2 1 0 0\n", "step 9: extra remainder"),
            ("55 0 0 55\n", "55 0 0 55 0\n", "unexpected trace on plus"),
        ] {
            let error = verify(SOURCE, GOAL, &NODES.replace(from, to)).unwrap_err();
            assert!(error.contains(first), "{error}");
        }
        let error = verify(
            SOURCE,
            &GOAL.replace("34 0 8", "34 0 7"),
            &NODES.replace("34 0 8 21", "34 0 7 21"),
        )
        .unwrap_err();
        assert!(error.contains("8 steps, expected 7"), "{error}");
    }

    #[test]
    fn rejects_forged_binding_even_with_correct_remainders() {
        for (from, to, first) in [
            ("1 4 tick", "1 3 tick", "ordinal or original line"),
            ("1 4 tick", "1 4 rem", "operation differs"),
            (
                "tick word64 1 0",
                "tick word64 0 55",
                "reference bits or raw operands",
            ),
            (
                "tick word64 1 0",
                "tick word64 1 1",
                "reference bits or raw operands",
            ),
            ("55 34 0 8", "54 34 0 8", "resolved operands or result"),
            ("55 34 0 8", "55 34 0 7", "resolved operands or result"),
            ("1 4 tick word64", "1 4 tick bool1", "expected view word64"),
        ] {
            let error = verify(SOURCE, GOAL, &NODES.replace(from, to)).unwrap_err();
            assert!(error.starts_with("node 1 source line 4"), "{error}");
            assert!(error.contains(first), "{error}");
        }
        assert!(verify(
            SOURCE,
            GOAL,
            &NODES.lines().take(2).collect::<Vec<_>>().join("\n")
        )
        .unwrap_err()
        .contains("missing or unterminated"));
    }

    #[test]
    fn layout_follows_references_even_when_words_are_equal() {
        let src = "plane 32 32 0\nplane 32 32 0\nmeet $0 $1 0\nshr $2 42 0\n";
        let high = 0xffff_ffff_0000_0000u64;
        let goal = format!(
            "plane 32 32 0 {high}\nplane 32 32 0 {high}\nmeet {high} {high} 0 {high}\nshr {high} 42 0 4194303\n"
        );
        let nodes = format!(
            "0 1 plane board64 0 32 32 0 32 32 0 {high}\n\
             1 2 plane board64 0 32 32 0 32 32 0 {high}\n\
             2 3 meet board64 3 0 1 0 {high} {high} 0 {high}\n\
             3 4 shr board64 1 2 42 0 {high} 42 0 4194303\n"
        );
        verify(src, &goal, &nodes).unwrap();
        for (from, to, reason) in [
            (
                "meet board64 3 0 1",
                "meet board64 3 0 0",
                "node 2 source line 3: reference bits",
            ),
            (
                "shr board64",
                "shr word64",
                "node 3 source line 4: expected view board64",
            ),
        ] {
            let altered = nodes.replace(from, to);
            assert_ne!(altered, nodes);
            assert!(verify(src, &goal, &altered)
                .unwrap_err()
                .starts_with(reason));
        }
    }
}

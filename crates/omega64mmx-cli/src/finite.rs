use super::{Finding, Verdict};
use std::{
    fs,
    io::{self, Read, Write},
    path::Path,
};

use omega64mmx_core::claims::{check_domain, check_equivalence, DomainError};

use super::claims::cover_points;

const FINITE_BASE_ROWS: usize = 729 + 60 + 2016 + 2 * 64;
const WIDTH: u8 = 6;
const POINTS: u64 = 1 << WIDTH;
const MAX_ROWS: usize = 4096;
const MAX_BYTES: u64 = 512 * 1024;

struct DomainRow {
    source: String,
    operands: String,
    value: u64,
    mask: bool,
    require_nonempty: bool,
    label: &'static str,
}

#[derive(Default)]
struct Graph(Vec<DomainRow>);

impl Graph {
    // verus-boundary 5c8e7abe17102c6e075513fcfddf730375e0468b3f4f2b1de56716c0ec814470 Appends the receiver's text and expected value for an absolute output row.
    fn push(
        &mut self,
        source: String,
        operands: String,
        value: u64,
        mask: bool,
        label: &'static str,
    ) -> usize {
        let row = FINITE_BASE_ROWS + self.0.len();
        self.0.push(DomainRow {
            source,
            operands,
            value,
            mask,
            require_nonempty: false,
            label,
        });
        row
    }

    // verus-boundary 2d364f6786121607d1418471e21c31ebf99012fc8dec7870ef81302ba65043de Looks up a previously appended row when rendering its resolved operand.
    fn value(&self, row: usize) -> u64 {
        self.0[row - FINITE_BASE_ROWS].value
    }

    // verus-boundary af4e7a3dee152b15394186e14d7c7b3ee74e2123fcf71eb2f5f3ab3c9e41b00a Renders the fixed plane operation and its separately enumerated word.
    fn plane(&mut self, mask: u64, value: u64, expected: u64, label: &'static str) -> usize {
        let operands = format!("plane {mask} {value} 0");
        self.push(operands.clone(), operands, expected, true, label)
    }

    // verus-boundary c2686d5f7ccd9403ac5caf1818c3b4ad0591fbcb1e36a2d9a72489b3ff695ea9 Renders the complement with an explicit reference to the fixed filter and records the expected word.
    fn bad(&mut self, filter: usize, universe: u64, expected: u64, label: &'static str) -> usize {
        self.push(
            format!("xor ${filter} {universe} 0"),
            format!("xor {} {universe} 0", self.value(filter)),
            expected,
            true,
            label,
        )
    }

    // verus-boundary 2a0ffbe1542cd43e09c2e0addca2d0962a620ab4c052bf3a0b562925df6cc9c4 Renders a meet with references to the prior remainder and the fixed filter.
    fn intersect(
        &mut self,
        previous: usize,
        filter: usize,
        expected: u64,
        label: &'static str,
    ) -> usize {
        self.push(
            format!("meet ${previous} ${filter} 0"),
            format!("meet {} {} 0", self.value(previous), self.value(filter)),
            expected,
            true,
            label,
        )
    }

    // verus-boundary 4c27181fffaa2bca04daa5b0228d6bf147810fdf2970438762250fa0025cea13 Renders a count row tied to the specified remainder.
    fn count(&mut self, allowed: usize, count: u64, label: &'static str) {
        self.push(
            format!("count ${allowed} 0 0"),
            format!("count {} 0 0", self.value(allowed)),
            count,
            false,
            label,
        );
    }
}

// verus-boundary 88d4eebef168d54ad97d9cd3718f366128e809ebb7f55e7cfb84e8cec41908fa Enumerates the receiver's predicate at each of the 64 fixed addresses to prepare its expected word.
fn mask_of(predicate: impl Fn(u64) -> bool) -> u64 {
    (0..POINTS)
        .filter(|&point| predicate(point))
        .fold(0, |mask, point| mask | (1 << point))
}

// verus-boundary 6e8bfd44b611f101770dbb29e23efda1b86a89e4594e7a2258d6832ead322cfb Binds the fixed closure graph and independently enumerated goals before calling the core verdict.
fn domain_graph() -> io::Result<Vec<DomainRow>> {
    let universe = cover_points(WIDTH, 0..POINTS).map_err(|(_, msg)| io::Error::other(msg))?;
    let mut graph = Graph::default();
    // These rows explicitly identify every address. Bit w denotes address w,
    // with B0 as the low bit, regardless of the order in a submitted list.
    for point in 0..POINTS {
        let operands = format!("plus {point} 0 0");
        graph.push(operands.clone(), operands, point, false, "domain point");
    }
    let all = graph.plane(0, 0, universe, "universe");
    let low_zero = |w: u64| w % 2 == 0;
    let second_zero = |w: u64| (w / 2) % 2 == 0;
    let both_zero = |w| low_zero(w) && second_zero(w);
    let filter0 = graph.plane(1, 0, mask_of(low_zero), "filter B0=0");
    let filter1 = graph.plane(2, 0, mask_of(second_zero), "filter B1=0");
    let opposite = graph.plane(1, 1, mask_of(|w| !low_zero(w)), "filter B0=1");
    let bad0 = graph.bad(filter0, universe, mask_of(|w| !low_zero(w)), "bad B0=0");
    let bad1 = graph.bad(filter1, universe, mask_of(|w| !second_zero(w)), "bad B1=0");
    let bad_opposite = graph.bad(opposite, universe, mask_of(low_zero), "bad B0=1");

    let mut allowed = all;
    for (filter, bad, expected, label) in [
        (filter0, bad0, mask_of(low_zero), "U1 B0=0"),
        (filter0, bad0, mask_of(low_zero), "U2 duplicate B0=0"),
        (filter1, bad1, mask_of(both_zero), "U3 B1=0"),
        (opposite, bad_opposite, 0, "U4 contradictory B0=1"),
    ] {
        let verdict = check_domain(expected, graph.value(bad), 0);
        let required = if expected == 0 {
            Err(DomainError::Empty)
        } else {
            Ok(())
        };
        if verdict != required {
            return Err(io::Error::other(format!("{label}: {verdict:?}")));
        }
        allowed = graph.intersect(allowed, filter, expected, label);
        graph.count(allowed, u64::from(expected.count_ones()), label);
    }

    let swapped = graph.intersect(all, filter1, mask_of(second_zero), "swapped U1");
    let swapped = graph.intersect(swapped, filter0, mask_of(both_zero), "swapped U2");
    let swapped = graph.intersect(swapped, filter0, mask_of(both_zero), "swapped U3");
    graph.count(swapped, 16, "swapped U3");
    let swapped = graph.intersect(swapped, opposite, 0, "swapped U4");
    graph.count(swapped, 0, "swapped U4");

    let low_pair = graph.plane(3, 3, mask_of(|w| w % 4 == 3), "non-affine bad");
    let non_affine = graph.bad(
        low_pair,
        universe,
        mask_of(|w| w % 4 != 3),
        "non-affine filter",
    );
    graph.count(non_affine, 48, "non-affine count");
    let even = graph.plane(21, 0, mask_of(|w| w & 21 == 0), "unique even bits");
    let odd = graph.plane(42, 42, mask_of(|w| w & 42 == 42), "unique odd bits");
    let unique = graph.intersect(even, odd, mask_of(|w| w == 42), "unique address 42");
    graph.0[unique - FINITE_BASE_ROWS].require_nonempty = true;
    let unique_bad = graph.bad(unique, universe, mask_of(|w| w != 42), "unique bad");
    check_domain(graph.value(unique), graph.value(unique_bad), 42)
        .map_err(|error| io::Error::other(format!("unique address 42: {error:?}")))?;
    graph.count(unique, 1, "unique count");
    if FINITE_BASE_ROWS + graph.0.len() > MAX_ROWS {
        return Err(io::Error::other("finite domain graph exceeds 4096 rows"));
    }
    Ok(graph.0)
}

// verus-boundary 38fd1623a65aeb09622d92dcd03048b31794fcb7ae333ccd390609adfb6f30b0 Bounds external filesystem input and decodes it as UTF-8.
fn read_batch(dir: &Path, file: &str) -> Verdict<String> {
    let mut bytes = Vec::new();
    fs::File::open(dir.join(file))
        .and_then(|input| input.take(MAX_BYTES + 1).read_to_end(&mut bytes))
        .map_err(|error| (Finding::Unknown, format!("{file}: {error}")))?;
    if bytes.len() as u64 > MAX_BYTES {
        return Err((Finding::OutOfRange, format!("{file}: exceeds 512 KiB")));
    }
    String::from_utf8(bytes).map_err(|error| (Finding::Invalid, format!("{file}: {error}")))
}

// verus-boundary b535f3a26c95a2a1622f9042f6f08dde54c3d41a37afa4139a66c159eec7569b Checks the finite rows before binding the actual node table and the exhaustive clock totals.
pub(super) fn verify(dir: &Path) -> Verdict<()> {
    let (source, goals) = verify_rows(dir)?;
    let stats = super::tick::verify_file(&dir.join("finite.nodes"), &source, &goals)?;
    if stats.clocks != 2016 || stats.steps != 6404 || stats.long_clocks != [(55, 34, 8)] {
        return Err((
            Finding::Invalid,
            format!("Unexpected finite tick totals: {stats:?}"),
        ));
    }
    println!(
        "Finite tick: 2016 inputs, 6404 checked remainder steps, only (55,34) takes eight steps"
    );
    Ok(())
}

// verus-boundary 5c617f1781b6e99326d833a05fcd3ba1ef682c4f7085cc7c8cd07355529a4893 Binds external source, goals and observations to the receiver's rows before applying the core mask verdict.
fn verify_rows(dir: &Path) -> Verdict<(String, String)> {
    let graph = domain_graph().map_err(|error| (Finding::Unknown, error.to_string()))?;
    let mut expected_source = Vec::new();
    let mut expected_goal = Vec::new();
    finite_prefix(&mut expected_source, &mut expected_goal)
        .map_err(|error| (Finding::Unknown, error.to_string()))?;
    let source_text = read_batch(dir, "finite.o64")?;
    let goal_text = read_batch(dir, "finite.goal")?;
    let actual = read_batch(dir, "finite.actual")?;
    for (file, text, prefix, source) in [
        ("finite.o64", &source_text, &expected_source, true),
        ("finite.goal", &goal_text, &expected_goal, false),
        ("finite.actual", &actual, &expected_goal, false),
    ] {
        let (prefix_text, suffix) =
            text.as_bytes()
                .split_at_checked(prefix.len())
                .ok_or_else(|| {
                    (
                        Finding::Unknown,
                        format!("{file}: incomplete fixed finite batch"),
                    )
                })?;
        if prefix_text != prefix {
            let first = prefix_text
                .iter()
                .zip(prefix)
                .take_while(|(a, b)| a == b)
                .count();
            return Err((
                Finding::Invalid,
                format!("{file}: fixed finite batch differs at byte {first}"),
            ));
        }
        let suffix = std::str::from_utf8(suffix)
            .map_err(|error| (Finding::Invalid, format!("{file}: {error}")))?;
        let mut points = Vec::new();
        for row in suffix.lines().take_while(|row| row.starts_with("plus ")) {
            let field = if source { 1 } else { 4 };
            let point = row
                .split_ascii_whitespace()
                .nth(field)
                .and_then(|field| field.parse().ok())
                .ok_or_else(|| {
                    (
                        Finding::Invalid,
                        format!(
                            "{file}: invalid domain point at row {}",
                            FINITE_BASE_ROWS + points.len()
                        ),
                    )
                })?;
            points.push(point);
        }
        let universe = cover_points(WIDTH, points)
            .map_err(|(kind, reason)| (kind, format!("{file}: {reason}")))?;
        let mut supplied = suffix.split_inclusive('\n');
        for (offset, expected) in graph.iter().enumerate() {
            let row = FINITE_BASE_ROWS + offset;
            let location = || format!("{file}: row {row} ({})", expected.label);
            let line = supplied
                .next()
                .ok_or_else(|| (Finding::Unknown, format!("{}: missing row", location())))?;
            if source {
                if line.strip_suffix('\n') != Some(expected.source.as_str()) {
                    return Err((
                        Finding::Invalid,
                        format!("{}: wrong operation, operands or references", location()),
                    ));
                }
                continue;
            }
            let word = line
                .strip_suffix('\n')
                .and_then(|line| line.strip_prefix(expected.operands.as_str()))
                .and_then(|line| line.strip_prefix(' '))
                .and_then(|word| word.parse::<u64>().ok())
                .ok_or_else(|| {
                    (
                        Finding::Invalid,
                        format!("{}: wrong operation, operands or result format", location()),
                    )
                })?;
            if expected.mask {
                if expected.require_nonempty && word == 0 {
                    return Err((
                        Finding::Empty,
                        format!("{}: promised singleton is empty", location()),
                    ));
                }
                match check_equivalence(universe, word, expected.value, 0) {
                    Ok(()) => (),
                    Err(DomainError::Counterexample(point)) => {
                        return Err((
                            Finding::Counterexample,
                            format!("{}: first disagreement at address {point}", location()),
                        ));
                    }
                    Err(error) => {
                        return Err((Finding::Invalid, format!("{}: {error:?}", location())))
                    }
                }
            } else if word != expected.value {
                return Err((
                    Finding::Invalid,
                    format!("{}: expected {}, got {word}", location(), expected.value),
                ));
            }
            if line != format!("{} {word}\n", expected.operands) {
                return Err((
                    Finding::Invalid,
                    format!("{}: noncanonical result", location()),
                ));
            }
        }
        if supplied.next().is_some() {
            return Err((
                Finding::Invalid,
                format!("{file}: unexpected row {}", FINITE_BASE_ROWS + graph.len()),
            ));
        }
    }
    Ok((source_text, goal_text))
}

// verus-boundary 76db8b1332363f9b854b5d5bedd6e273e5dccfe1840bdfbb07b13b67687f4ead Enumerates the existing finite control cases and renders their source and goals.
fn finite_prefix(mut source: impl Write, mut goal: impl Write) -> io::Result<()> {
    for mask in 0u64..64 {
        for value in 0u64..64 {
            if value & !mask != 0 {
                continue;
            }
            let word = (0..64)
                .filter(|w| w & mask == value)
                .fold(0u64, |m, w| m | (1 << w));
            writeln!(source, "plane {mask} {value} 0")?;
            writeln!(goal, "plane {mask} {value} 0 {word}")?;
        }
    }
    for i in 0..60 {
        let row = format!("crt {} {} {}", i % 3, i % 4, i % 5);
        writeln!(source, "{row}")?;
        writeln!(goal, "{row} {i}")?;
    }
    for n in 2..=64 {
        for d in 1..n {
            let (mut a, mut b, mut steps) = (n, d, 0);
            while b != 0 {
                (a, b) = (b, a % b);
                steps += 1;
            }
            writeln!(source, "tick {n} {d} 0")?;
            writeln!(goal, "tick {n} {d} 0 {steps}")?;
        }
    }
    for w in 0..64 {
        let (g, p) = (w % 8, w / 8);
        let addr = (g ^ p) * 8 + g;
        writeln!(source, "cell {g} {p} 0")?;
        writeln!(goal, "cell {g} {p} 0 {addr}")?;
        writeln!(source, "shadow {w} 0 0")?;
        writeln!(goal, "shadow {w} 0 0 {}", 8 * p)?;
    }
    Ok(())
}

// verus-boundary 8fd15bb0e75b1c286aae44dcc43ff5d5de37c8e8bc5e226fa474289548bade44 Creates the finite source, goals, and rejection fixtures in the supplied directory.
pub(super) fn write(dir: &Path) -> io::Result<()> {
    let mut source = fs::File::create_new(dir.join("finite.o64"))?;
    let mut goal = fs::File::create_new(dir.join("finite.goal"))?;
    finite_prefix(&mut source, &mut goal)?;
    for row in domain_graph()? {
        writeln!(source, "{}", row.source)?;
        writeln!(goal, "{} {}", row.operands, row.value)?;
    }
    for i in 0..6 {
        let unit = 1024u64.pow(i);
        let mut src = fs::File::create_new(dir.join(format!("lane{i}.o64")))?;
        let mut dst = fs::File::create_new(dir.join(format!("lane{i}.goal")))?;
        for x in 0..512 {
            for a in 0..2 {
                for d in 0..2 {
                    let hit = x >= d;
                    let next = if hit { x - d + a } else { x };
                    let args = format!("{} {} {}", x * unit, a * unit, d * unit);
                    // An invalid pair is checked separately, including rejection diagnostics.
                    if next == 512 {
                        continue;
                    }
                    writeln!(src, "hit {args}\nstep {args}")?;
                    writeln!(
                        dst,
                        "hit {args} {}\nstep {args} {}",
                        u64::from(hit),
                        next * unit
                    )?;
                }
            }
        }
        // A miss takes precedence over overflow in another lane.
        let args = format!("{} {unit} {}", 511 * unit, 1024u64.pow((i + 1) % 6));
        writeln!(src, "hit {args}\nstep {args}")?;
        writeln!(dst, "hit {args} 0\nstep {args} {}", 511 * unit)?;
        for (kind, x, add) in [("overflow", 511, unit), ("guard", 512, 0)] {
            for op in ["step", "hit"] {
                let mut file = fs::File::create_new(dir.join(format!("{kind}-{op}-{i}.o64")))?;
                writeln!(file, "{op} {} {add} 0", x * unit)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn complete_input_batches() {
        let dir = std::env::temp_dir().join(format!("omega64-domains-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        write(&dir).unwrap();
        let words = std::fs::read_to_string(dir.join("finite.goal")).unwrap();
        assert_eq!(
            words
                .lines()
                .take(FINITE_BASE_ROWS)
                .filter(|s| s.starts_with("plane "))
                .count(),
            729
        );
        assert_eq!(words.lines().filter(|s| s.starts_with("crt ")).count(), 60);
        assert_eq!(
            words.lines().filter(|s| s.starts_with("tick ")).count(),
            2016
        );
        assert_eq!(
            words
                .lines()
                .filter(|s| s.ends_with(" 8") && s.starts_with("tick "))
                .collect::<Vec<_>>(),
            ["tick 55 34 0 8"]
        );
        assert!(words.contains("cell 2 7 0 42\n"));
        for i in 0..6 {
            let batch = std::fs::read_to_string(dir.join(format!("lane{i}.goal"))).unwrap();
            assert_eq!(batch.lines().count(), 4096);
            assert!(batch.contains(&format!("step 0 0 {} 0\n", 1u64 << (10 * i))));
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}

#[cfg(test)]
mod domain_regression {
    use super::*;

    struct Fixture(std::path::PathBuf);

    impl Fixture {
        fn new(name: &str) -> Self {
            let dir =
                std::env::temp_dir().join(format!("omega64-domain-{name}-{}", std::process::id()));
            fs::create_dir(&dir).unwrap();
            write(&dir).unwrap();
            fs::copy(dir.join("finite.goal"), dir.join("finite.actual")).unwrap();
            Self(dir)
        }

        fn change(&self, file: &str, row: usize, replacement: Option<&str>) {
            let path = self.0.join(file);
            let original = fs::read_to_string(&path).unwrap();
            let mut rows: Vec<_> = original.lines().collect();
            if let Some(line) = replacement {
                rows[row] = line;
            } else {
                rows.remove(row);
            }
            fs::write(path, rows.join("\n") + "\n").unwrap();
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    #[test]
    fn finite_workload_contains_closed_domain_rows() {
        let fixture = Fixture::new("rows");
        let source = fs::read_to_string(fixture.0.join("finite.o64")).unwrap();
        let goal = fs::read_to_string(fixture.0.join("finite.goal")).unwrap();
        assert!(source.lines().count() > 2933, "missing closed domain graph");
        assert!(source.lines().count() <= 4096);
        assert_eq!(source.lines().count(), goal.lines().count());
        verify_rows(&fixture.0).unwrap();
        let (kind, message) = verify(&fixture.0).unwrap_err();
        assert_eq!(kind, Finding::Unknown);
        assert!(message.contains("finite.nodes"));
        assert_eq!(
            goal.lines()
                .filter(|line| line.starts_with("count "))
                .map(|line| line.split_ascii_whitespace().last().unwrap())
                .collect::<Vec<_>>(),
            ["32", "32", "16", "0", "16", "0", "48", "1"]
        );
    }

    #[test]
    fn coverage_rejects_missing_duplicate_and_out_of_range_points() {
        for (label, replacement, kind, expected) in [
            ("missing", None, Finding::Unknown, "missing domain point 1"),
            (
                "duplicate",
                Some("plus 0 0 0 0"),
                Finding::Invalid,
                "duplicate domain point 0",
            ),
            (
                "outside",
                Some("plus 64 0 0 64"),
                Finding::OutOfRange,
                "domain point 64 outside",
            ),
        ] {
            let fixture = Fixture::new(label);
            fixture.change("finite.actual", FINITE_BASE_ROWS + 1, replacement);
            let (actual, detail) = verify(&fixture.0).unwrap_err();
            assert_eq!(actual, kind);
            assert!(detail.contains(expected));
        }
        assert_eq!(cover_points(WIDTH, (0..POINTS).rev()), Ok(u64::MAX));
        assert!(cover_points(7, []).unwrap_err().1.contains("width 7"));
        let universe = cover_points(1, [0, 1]).unwrap();
        assert_eq!(
            check_domain(universe, 2, 0),
            Err(DomainError::Counterexample(1))
        );
        assert_eq!(check_domain(0, 0, 0), Err(DomainError::Empty));
        assert_eq!(
            check_domain(universe, 0, 64),
            Err(DomainError::InvalidWitness)
        );
    }

    #[test]
    fn receiver_rejects_synchronised_bad_substitution_and_reports_first_bit() {
        let fixture = Fixture::new("bad");
        let row = FINITE_BASE_ROWS + POINTS as usize + 4;
        let filter = row - 3;
        let fake_source = format!("xor ${filter} ${filter} 0");
        let fake_result = "xor 6148914691236517205 6148914691236517205 0 0";
        fixture.change("finite.o64", row, Some(&fake_source));
        fixture.change("finite.goal", row, Some(fake_result));
        fixture.change("finite.actual", row, Some(fake_result));
        let (kind, error) = verify(&fixture.0).unwrap_err();
        assert_eq!(kind, Finding::Invalid);
        assert!(
            error.contains("bad B0=0") && error.contains("wrong operation"),
            "{error}"
        );

        let fixture = Fixture::new("bad-bit");
        for file in ["finite.goal", "finite.actual"] {
            fixture.change(
                file,
                row,
                Some("xor 6148914691236517205 18446744073709551615 0 0"),
            );
        }
        let (kind, error) = verify(&fixture.0).unwrap_err();
        assert_eq!(kind, Finding::Counterexample);
        assert!(
            error.contains("bad B0=0") && error.ends_with("address 1"),
            "{error}"
        );
    }

    #[test]
    fn singleton_and_contradiction_must_match_the_receiver() {
        let fixture = Fixture::new("singleton");
        let row = FINITE_BASE_ROWS + POINTS as usize + 26;
        let goal = fs::read_to_string(fixture.0.join("finite.goal")).unwrap();
        let line = goal.lines().nth(row).unwrap().rsplit_once(' ').unwrap().0;
        fixture.change("finite.actual", row, Some(&format!("{line} 0")));
        assert_eq!(verify(&fixture.0).unwrap_err().0, Finding::Empty);
        fixture.change("finite.actual", row, Some(&format!("{line} 5497558138880")));
        let (kind, error) = verify(&fixture.0).unwrap_err();
        assert_eq!(kind, Finding::Counterexample);
        assert!(
            error.contains("unique address 42") && error.ends_with("address 40"),
            "{error}"
        );

        let fixture = Fixture::new("contradiction");
        let row = FINITE_BASE_ROWS + POINTS as usize + 13;
        let line = fs::read_to_string(fixture.0.join("finite.goal")).unwrap();
        let line = line.lines().nth(row).unwrap().strip_suffix(" 0").unwrap();
        fixture.change("finite.actual", row, Some(&format!("{line} 1")));
        let (kind, error) = verify(&fixture.0).unwrap_err();
        assert_eq!(kind, Finding::Counterexample);
        assert!(
            error.contains("contradictory") && error.ends_with("address 0"),
            "{error}"
        );
    }
}

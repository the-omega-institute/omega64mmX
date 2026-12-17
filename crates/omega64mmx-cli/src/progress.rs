use std::{
    fs::File,
    io::{BufRead, BufReader, Read},
    path::{Path, PathBuf},
};

use omega64mmx_core::claims::{decreases, hit_descends};

// The caller supplies independent rules and runs the existing frozen proof
// checks. This module checks the source, resolved rows and ordered control
// against those rules. Progress uses the sum of the six exponents and the
// number of remaining rules, independent of the high state tag.
const MAX_ROWS: usize = 4096;
const STEPS_PER_PART: usize = 128;
const LOW_LANES: u64 = (1 << 60) - 1;

struct Rule {
    add: u64,
    need: u64,
}

struct Witness {
    path: PathBuf,
    reader: BufReader<File>,
    line: usize,
    line_start: usize,
    next_start: usize,
}

impl Witness {
    // verus-boundary d8070ab6e6a0bd263cd4d0ae24bb5098ae3e3918612330af663c2a07fee6ee6e Opens the caller-selected witness file and retains its path for diagnostics.
    fn open(path: PathBuf) -> Result<Self, String> {
        let file = File::open(&path).map_err(|error| format!("{}:1: {error}", path.display()))?;
        Ok(Self {
            path,
            reader: BufReader::new(file),
            line: 0,
            line_start: 0,
            next_start: 0,
        })
    }

    // verus-boundary 8d0ac851081099b83e2bb4a34a1c46a867d0b523f83defdb833a91f9a1c324f8 Reads a bounded newline-terminated witness row and reports malformed bytes at its file position.
    fn next(&mut self) -> Result<Option<String>, String> {
        self.line += 1;
        self.line_start = self.next_start;
        let mut bytes = Vec::new();
        // Canonical witness rows contain at most 11 bounded fields.
        self.reader
            .by_ref()
            .take(256)
            .read_until(b'\n', &mut bytes)
            .map_err(|error| self.error(error))?;
        self.next_start += bytes.len();
        if bytes.is_empty() {
            return Ok(None);
        }
        if bytes.pop() != Some(b'\n') {
            return Err(self.error("missing newline or oversized witness row"));
        }
        String::from_utf8(bytes)
            .map(Some)
            .map_err(|_| self.error("invalid UTF-8"))
    }

    // verus-boundary 55bfc8d40d4092d917bc1bb305748ba5a2d182bff121d464dd8b74eb0fe5b25d Compares one serialized witness row from the reader against the independently derived row.
    fn expect(&mut self, expected: &str) -> Result<(), String> {
        match self.next()? {
            Some(actual) if actual == expected => Ok(()),
            Some(actual) => Err(self.mismatch(expected, &actual)),
            None => Err(self.error(format!("missing row {expected:?}"))),
        }
    }

    // verus-boundary fd852a7f9768f686e5578bb118712d5b32bf4a44d2f137c945e576e6a409e55d Requires EOF on the witness stream before accepting its rows.
    fn finish(&mut self) -> Result<(), String> {
        if self.next()?.is_some() {
            return Err(self.error("unexpected trailing row"));
        }
        Ok(())
    }

    // verus-boundary 79d4688d9b3ec5f493cad46a7d6ff749b75ac2a8f6105507084fba0a5297ce1c Formats the original file and one-based witness row in failure diagnostics.
    fn error(&self, detail: impl std::fmt::Display) -> String {
        format!(
            "unexpected {} at byte {} ({}:{}): {detail}",
            self.path.display(),
            self.line_start,
            self.path.display(),
            self.line
        )
    }

    // verus-boundary d243d91b082bf919ea80666b11fbfd7f33c8666f5d5851f1e9629018e22d07d5 Counts equal bytes for the file diagnostic and records the witness row.
    fn mismatch(&self, expected: &str, actual: &str) -> String {
        let common = expected
            .bytes()
            .zip(actual.bytes())
            .take_while(|(left, right)| left == right)
            .count();
        format!(
            "unexpected {} at byte {} ({}:{}): expected {expected:?}, got {actual:?}",
            self.path.display(),
            self.line_start + common,
            self.path.display(),
            self.line
        )
    }
}

struct Rows {
    source: Witness,
    output: Witness,
    nodes: Witness,
    row: usize,
    previous_step: Option<usize>,
}

impl Rows {
    // verus-boundary 418a1b080022cc2e9e0afe893dc57f7d07b1f6ee5f4e8db3ae359295e4ac65e4 Selects the three existing files of an independently numbered segment.
    fn open(dir: &Path, part: usize) -> Result<Self, String> {
        Ok(Self {
            source: Witness::open(dir.join(format!("part{part}.o64")))?,
            output: Witness::open(dir.join(format!("part{part}.actual")))?,
            nodes: Witness::open(dir.join(format!("part{part}.nodes")))?,
            row: 0,
            previous_step: None,
        })
    }

    // verus-boundary 2c12607edf9da5e0ac5e59321ae1ce7769d11f60dcc482cc4d289ab8f00b9571 Encodes a replayed hit or step into the existing source, output and node formats and checks each file.
    fn check(&mut self, step: bool, state: u64, rule: &Rule, value: u64) -> Result<(), String> {
        let (op, view) = if step {
            ("step", "prime64")
        } else {
            ("hit", "bool1")
        };
        let (refs, raw, operand) = match self.previous_step {
            Some(row) => (1, row as u64, format!("${row}")),
            None => (0, state, state.to_string()),
        };
        let Rule { add, need } = rule;
        let row = self.row;
        self.source
            .expect(&format!("{op} {operand} {add} {need}"))?;
        self.output
            .expect(&format!("{op} {state} {add} {need} {value}"))?;
        self.nodes.expect(&format!(
            "{row} {} {op} {view} {refs} {raw} {add} {need} {state} {add} {need} {value}",
            row + 1
        ))?;
        if step {
            self.previous_step = Some(row);
        }
        self.row += 1;
        Ok(())
    }

    // verus-boundary 754a272ffa335045ebf4ac8c88b17b09892ebced84dea0e4d7a0355278f4d1ca Requires EOF on all three segment witness streams.
    fn finish(&mut self) -> Result<(), String> {
        self.source.finish()?;
        self.output.finish()?;
        self.nodes.finish()
    }
}

// verus-boundary 8c8ddb41076e7fa6a175b869cec84eedb328cabfcd86109d1a4a8e08a05c0449 Decodes the decimal word syntax using the standard integer parser and propagates overflow as rejection.
fn decimal(text: &str) -> Option<u64> {
    if text.is_empty() || !text.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    text.parse().ok()
}

// verus-boundary cdf0c07ec801aa5f1fe02767bf96c2d26e58ed084375d298c9e61d0ee6b82220 Decodes the receiver's bounded rule text and checks the packed-lane input domain.
fn parse_rules(text: &str) -> Result<(u64, Vec<Rule>), String> {
    if text.len() > 512 * 1024 {
        return Err("ordered.rules: input exceeds 512 KiB".into());
    }
    let mut lines = text.lines();
    let start = lines
        .next()
        .and_then(decimal)
        .filter(|&word| lanes(word).iter().all(|&lane| lane <= 511))
        .ok_or("ordered.rules:1: invalid initial state")?;
    let mut rules = Vec::new();
    for (row, line) in lines.enumerate() {
        let mut fields = line.split_ascii_whitespace();
        let location = || format!("ordered.rules:{}: invalid rule", row + 2);
        if row == MAX_ROWS {
            return Err(location());
        }
        let mut word = || {
            fields
                .next()
                .and_then(decimal)
                .filter(|&word| word <= LOW_LANES && lanes(word).iter().all(|&lane| lane <= 511))
                .ok_or_else(location)
        };
        let add = word()?;
        let need = word()?;
        if fields.next().is_some() {
            return Err(location());
        }
        rules.push(Rule { add, need });
    }
    if rules.is_empty() {
        return Err("ordered.rules:2: missing rules".into());
    }
    Ok((start, rules))
}

// verus-boundary f2f4151659edc63a53e5a27884f4263dcfe5e358ce3f79a8824b2b2c9b5b7de6 Decodes six packed exponent fields into the receiver's arithmetic representation.
fn lanes(word: u64) -> [u64; 6] {
    std::array::from_fn(|lane| (word >> (10 * lane)) & 1023)
}

// verus-boundary 72b659018dfb25a0aa99545d1e251c2be38b2d9f4f083cce4fbb915032c61970 Converts the six packed exponents to the scalar sum consumed by the rank contracts.
fn rank(word: u64) -> u64 {
    lanes(word).into_iter().sum()
}

// The supplied state and rule have already passed the six-lane domain check.
// A global miss cancels every lane update, including an apparent overflow.
// verus-boundary bb2a3fe66628d0b614c2c7dbec8631adfffc64f49e79475506518b761a19a154 Replays the finite packed-lane transition from parsed words. Frozen K5 certificates independently check the submitted observations.
fn transition(state: u64, rule: &Rule) -> Result<Option<u64>, &'static str> {
    let before = lanes(state);
    let need = lanes(rule.need);
    if (0..6).any(|lane| before[lane] < need[lane]) {
        return Ok(None);
    }
    let add = lanes(rule.add);
    let mut next = state & !LOW_LANES;
    for lane in 0..6 {
        let updated = before[lane] - need[lane] + add[lane];
        if updated > 511 {
            return Err("hit overflows a lane");
        }
        next |= updated << (10 * lane);
    }
    Ok(Some(next))
}

// verus-boundary 2b4bbca21270744992eb4ab7f681f97409f6ae188c69718283293065152f81b8 Checks decoded index fields against the independent start state and global counters.
fn check_index_start(
    index: &Witness,
    header: &str,
    part: usize,
    first: usize,
    steps: usize,
    state: u64,
) -> Result<(), String> {
    let fields: Vec<_> = header.split(' ').collect();
    if fields.len() != 8 {
        return Err(index.error("expected eight segment index fields"));
    }
    for (column, expected, label) in [
        (0, part as u64, "segment"),
        (1, first as u64, "first row"),
        (3, steps as u64, "first step"),
        (5, state, "start"),
    ] {
        if decimal(fields[column]) != Some(expected) {
            return Err(index.error(format!(
                "{label}: expected {expected}, got {}",
                fields[column]
            )));
        }
    }
    Ok(())
}

// verus-boundary c9ea9ec56d39d664742be5802c9eed10ae54b8687033a37e58dbc6d87c350fa8 Replays bounded segment files with independent arithmetic, applies the scalar progress contracts and reports source positions. File parsing and replay control are outside those contracts.
pub(crate) fn verify(dir: &Path, rules: &str) -> Result<(), String> {
    let (mut state, rules) = parse_rules(rules)?;
    let mut index = Witness::open(dir.join("trajectory"))?;
    let mut total = 0;
    let mut steps = 0;
    let mut part = 0;
    // A hit changes the exponent sum by sum(add) - sum(need). A miss
    // preserves every exponent and consumes one of the remaining rules.
    let ranked = rules.iter().all(|rule| rank(rule.add) < rank(rule.need));
    loop {
        if total == MAX_ROWS {
            return Err(format!(
                "row limit {MAX_ROWS} before halt after {steps} checked steps"
            ));
        }
        let header = index
            .next()?
            .ok_or_else(|| index.error("missing segment index"))?;
        check_index_start(&index, &header, part, total, steps, state)?;
        let mut rows = Rows::open(dir, part)?;
        let (first, step_base, start) = (total, steps, state);
        let mut cursor = 0;
        let halted = loop {
            if total == MAX_ROWS {
                return Err(format!(
                    "row limit {MAX_ROWS} before halt after {steps} checked steps"
                ));
            }
            let rule = &rules[cursor];
            let next = transition(state, rule).map_err(|error| {
                format!(
                    "part{part}.o64:{}: rule {}: {error}",
                    rows.row + 1,
                    cursor + 1
                )
            })?;
            rows.check(false, state, rule, u64::from(next.is_some()))?;
            total += 1;
            let left = rules.len() - cursor;
            if let Some(next) = next {
                if total == MAX_ROWS {
                    return Err(format!(
                        "row limit {MAX_ROWS} before halt after {steps} checked steps"
                    ));
                }
                rows.check(true, state, rule, next)?;
                if ranked && !hit_descends(rank(state), rank(next), rank(rule.add), rank(rule.need))
                {
                    return Err(format!(
                        "part{part}.o64:{}: step did not reduce rank",
                        rows.row
                    ));
                }
                state = next;
                total += 1;
                steps += 1;
                if steps - step_base == STEPS_PER_PART {
                    break false;
                }
                cursor = 0;
            } else {
                if !decreases(rank(state), left, rank(state), left - 1) {
                    return Err(format!(
                        "part{part}.o64:{}: scan did not reduce rank",
                        rows.row
                    ));
                }
                cursor += 1;
                if cursor == rules.len() {
                    break true;
                }
            }
        };
        rows.finish()?;
        let stop = if halted { "halt" } else { "continue" };
        let expected = format!(
            "{part} {first} {} {step_base} {} {start} {state} {stop}",
            total - first,
            steps - step_base
        );
        if header != expected {
            return Err(index.mismatch(&expected, &header));
        }
        if halted {
            index.finish()?;
            return if ranked {
                Ok(())
            } else {
                Err(format!(
                    "checked finite prefix of {total} rows and {steps} steps, rule set has no strict exponent-sum descent"
                ))
            };
        }
        part += 1;
    }
}

#[cfg(test)]
fn euclidean_clock(mut a: u64, mut b: u64) -> (usize, u64) {
    let mut ticks = 0;
    while b != 0 {
        let r = a % b;
        assert!(r < b);
        for divisor in 1..=64 {
            assert_eq!(
                a % divisor == 0 && b % divisor == 0,
                b % divisor == 0 && r % divisor == 0
            );
        }
        (a, b) = (b, r);
        ticks += 1;
    }
    (ticks, a)
}

#[cfg(test)]
mod tests {
    use super::{euclidean_clock, transition, verify, Rule};
    use std::{fs, path::PathBuf};

    const RULES: &str = "1\n0 1024\n0 1\n0 2\n";
    const INDEX: &str = "0 0 6 0 1 1 0 halt\n";
    const SOURCE: &str =
        "hit 1 0 1024\nhit 1 0 1\nstep 1 0 1\nhit $2 0 1024\nhit $2 0 1\nhit $2 0 2\n";
    const ACTUAL: &str =
        "hit 1 0 1024 0\nhit 1 0 1 1\nstep 1 0 1 0\nhit 0 0 1024 0\nhit 0 0 1 0\nhit 0 0 2 0\n";
    const NODES: &str = concat!(
        "0 1 hit bool1 0 1 0 1024 1 0 1024 0\n",
        "1 2 hit bool1 0 1 0 1 1 0 1 1\n",
        "2 3 step prime64 0 1 0 1 1 0 1 0\n",
        "3 4 hit bool1 1 2 0 1024 0 0 1024 0\n",
        "4 5 hit bool1 1 2 0 1 0 0 1 0\n",
        "5 6 hit bool1 1 2 0 2 0 0 2 0\n",
    );

    struct Fixture(PathBuf);

    impl Fixture {
        fn new(name: &str) -> Self {
            let path = std::env::temp_dir()
                .join(format!("omega64-progress-{}-{name}", std::process::id()));
            fs::create_dir(&path).unwrap();
            let fixture = Self(path);
            fixture.put("trajectory", INDEX);
            fixture.put("part0.o64", SOURCE);
            fixture.put("part0.actual", ACTUAL);
            fixture.put("part0.nodes", NODES);
            fixture
        }

        fn put(&self, file: &str, data: &str) {
            fs::write(self.0.join(file), data).unwrap();
        }

        fn error(&self, rules: &str, expected: &str) {
            let message = verify(&self.0, rules).expect_err(expected);
            assert!(message.contains(expected), "{message}");
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    #[test]
    fn valid_ordered_execution() {
        let fixture = Fixture::new("valid");
        verify(&fixture.0, RULES).unwrap();
    }

    #[test]
    fn deleted_failed_attempt_is_the_first_source_difference() {
        let fixture = Fixture::new("deleted");
        fixture.put(
            "part0.o64",
            SOURCE.replacen("hit 1 0 1024\n", "", 1).as_str(),
        );
        fixture.error(RULES, "part0.o64:1");
        fixture.error(
            RULES,
            &format!(
                "unexpected {} at byte 9",
                fixture.0.join("part0.o64").display()
            ),
        );
    }

    #[test]
    fn swapped_adjacent_rules_do_not_preserve_the_witness() {
        let fixture = Fixture::new("rules");
        fixture.error("1\n0 1\n0 1024\n0 2\n", "part0.o64:1");
    }

    #[test]
    fn broken_segment_start_is_rejected() {
        let fixture = Fixture::new("start");
        fixture.put("trajectory", "0 0 6 0 1 2 0 halt\n");
        fixture.error(RULES, "trajectory:1): start");
    }

    #[test]
    fn forged_halt_cannot_replace_the_complete_failed_scan() {
        let fixture = Fixture::new("halt");
        fixture.put("trajectory", "0 0 3 0 1 1 0 halt\n");
        fixture.put("part0.o64", &SOURCE[..SOURCE.find("hit $2").unwrap()]);
        fixture.error(RULES, "part0.o64:4");
    }

    #[test]
    fn stationary_hit_exhausts_budget_without_natural_halt() {
        let fixture = Fixture::new("stationary");
        let mut index = String::new();
        for part in 0..16 {
            use std::fmt::Write as _;
            writeln!(
                index,
                "{part} {} 256 {} 128 1 1 continue",
                part * 256,
                part * 128
            )
            .unwrap();
            let mut source = String::new();
            let mut actual = String::new();
            let mut nodes = String::new();
            for row in 0..256 {
                let (op, view) = if row % 2 == 0 {
                    ("hit", "bool1")
                } else {
                    ("step", "prime64")
                };
                let raw = if row <= 1 { 1 } else { (row - 2) | 1 };
                let (refs, operand) = if row <= 1 {
                    (0, "1".to_owned())
                } else {
                    (1, format!("${raw}"))
                };
                writeln!(source, "{op} {operand} 1 1").unwrap();
                writeln!(actual, "{op} 1 1 1 1").unwrap();
                writeln!(
                    nodes,
                    "{row} {} {op} {view} {refs} {raw} 1 1 1 1 1 1",
                    row + 1
                )
                .unwrap();
            }
            fixture.put(&format!("part{part}.o64"), &source);
            fixture.put(&format!("part{part}.actual"), &actual);
            fixture.put(&format!("part{part}.nodes"), &nodes);
        }
        fixture.put("trajectory", &index);
        fixture.error("1\n1 1\n", "row limit 4096 before halt");
    }

    #[test]
    fn non_decreasing_rules_yield_only_a_checked_prefix() {
        let fixture = Fixture::new("prefix");
        fixture.put("trajectory", "0 0 1 0 0 0 0 halt\n");
        fixture.put("part0.o64", "hit 0 1 1\n");
        fixture.put("part0.actual", "hit 0 1 1 0\n");
        fixture.put("part0.nodes", "0 1 hit bool1 0 0 1 1 0 1 1 0\n");
        fixture.error("0\n1 1\n", "checked finite prefix of 1 rows and 0 steps");
    }

    #[test]
    fn a_missing_lane_cancels_other_lane_overflow() {
        let rule = Rule { add: 1, need: 1024 };
        assert_eq!(transition(511, &rule), Ok(None));
        assert_eq!(transition(1024 + 511, &rule), Err("hit overflows a lane"));
        assert_eq!(transition((7 << 60) + 1024, &rule), Ok(Some((7 << 60) + 1)));
    }

    #[test]
    fn output_and_wire_claims_are_checked_even_at_equal_state() {
        let fixture = Fixture::new("wire");
        fixture.put(
            "part0.nodes",
            &NODES.replace("5 6 hit bool1 1 2", "5 6 hit bool1 1 1"),
        );
        fixture.error(RULES, "part0.nodes:6");
        fixture.put("part0.nodes", NODES);
        fixture.put(
            "part0.actual",
            &ACTUAL.replace("hit 0 0 2 0", "hit 0 0 2 1"),
        );
        fixture.error(RULES, "part0.actual:6");
    }

    #[test]
    fn euclidean_clock_covers_all_pairs_with_a_unique_eight_tick_result() {
        let mut count = 0;
        let mut champions = Vec::new();
        for a in 2..=64 {
            for b in 1..a {
                let (ticks, gcd) = euclidean_clock(a, b);
                let greatest = (1..=b)
                    .rev()
                    .find(|divisor| a % divisor == 0 && b % divisor == 0)
                    .unwrap();
                assert_eq!(gcd, greatest);
                if ticks >= 8 {
                    champions.push((a, b, ticks));
                }
                count += 1;
            }
        }
        assert_eq!(count, 2016);
        assert_eq!(champions, [(55, 34, 8)]);
    }
}

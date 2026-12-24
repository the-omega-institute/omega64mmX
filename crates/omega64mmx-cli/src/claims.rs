use super::{Finding, Verdict};
use omega64mmx_core::claims::{check_equivalence, first_mismatch, DomainError};

// verus-boundary 1fb1055bd3cc08740dcad7eb776ef4c99f912dc4cacd47b2a1531e29ccf254bc Validates the receiver's explicit iterator for range, repetition, and coverage before handing its word to the core.
pub(super) fn cover_points(width: u8, points: impl IntoIterator<Item = u64>) -> Verdict<u64> {
    if !(1..=6).contains(&width) {
        return Err((
            Finding::OutOfRange,
            format!("unsupported domain width {width}"),
        ));
    }
    let size = 1u64 << width;
    let universe = u64::MAX >> (64 - size);
    let mut covered = 0;
    for point in points {
        if point >= size {
            return Err((
                Finding::OutOfRange,
                format!("domain point {point} outside {width}-bit domain"),
            ));
        }
        let bit = 1u64 << point;
        if covered & bit != 0 {
            return Err((Finding::Invalid, format!("duplicate domain point {point}")));
        }
        covered |= bit;
    }
    if let Some(point) = first_mismatch(covered, universe) {
        return Err((Finding::Unknown, format!("missing domain point {point}")));
    }
    Ok(covered)
}

// Exact graph premises of file::section_38_25 at k=49 and k=60.
// The receiver fixes these independently of both the source and its goals.
const FORWARD: [&str; 26] = [
    "plane 1 0 0",
    "plane 2 2 0",
    "plane 4 0 0",
    "plane 8 8 0",
    "plane 16 0 0",
    "plane 32 32 0",
    "meet $49 $51 0",
    "meet $55 $53 0",
    "meet $50 $52 0",
    "meet $57 $54 0",
    "meet $56 $58 0",
    "plane 9 1 0",
    "plane 9 8 0",
    "or $60 $61 0",
    "plane 18 2 0",
    "plane 18 16 0",
    "or $63 $64 0",
    "plane 36 4 0",
    "plane 36 32 0",
    "or $66 $67 0",
    "meet $62 $65 0",
    "meet $69 $68 0",
    "no11 0 0 0",
    "meet $70 $71 0",
    "plane 32 32 0",
    "meet $72 $73 0",
];
const REVERSE: [&str; 2] = ["plane 32 0 0", "meet $72 $79 0"];

// Check the address predicates directly. The frozen verifier separately
// checks all resolved operands and the validity of the actual proof.
// verus-boundary 25875ec9d05287c73f9387a404e6b19a23cda87fda678c5860f7eda1c4ef4a5d Matches canonical selector text and calls the verified graph check. Independent enumeration and goal decoding remain at the receiver boundary.
pub(super) fn verify(source: &str, target: &str) -> Result<(), String> {
    let graph: Vec<_> = source.lines().collect();
    let goals: Vec<_> = target.lines().collect();
    for (base, expected) in [(49, FORWARD.as_slice()), (79, REVERSE.as_slice())] {
        for (offset, pattern) in expected.iter().enumerate() {
            let node = base + offset;
            if graph.get(node) != Some(pattern) {
                return Err(format!("section 38.25 graph mismatch at node {node}"));
            }
        }
    }
    if !omega64mmx_core::claims::book_source(source.as_bytes(), true) {
        return Err("section 38.25 selector graph mismatch".into());
    }
    // Three independent six-bit indices, split by the first one below eight.
    let histories = 8 * 64 * 64 + 56 * 8 * 64 + 56 * 56 * 8;
    let history_goal = format!("minus 512 343 0 {}", histories / 512);
    if goals.get(39) != Some(&history_goal.as_str()) {
        return Err("node 39 unequal history count or operands".into());
    }
    let mut expected = [0u64; 7];
    for w in 0u64..64 {
        let digits = [w % 4, w / 4 % 4, w / 16];
        let (q, d) = (w / 8, w % 8);
        let no11 = (0..5).all(|j| (w >> j) % 4 != 3);
        let both = q + d == 7 && no11;
        let predicates = [
            digits.iter().all(|z| z % 2 == 0),
            digits.iter().all(|z| *z >= 2),
            digits == [2; 3],
            q + d == 7,
            no11,
            both,
            both && q > d,
        ];
        for (mask, member) in expected.iter_mut().zip(predicates) {
            *mask |= u64::from(member) << w;
        }
    }
    let reverse = expected[5] & !expected[6];
    for (node, word) in [56, 58, 59, 70, 71, 72, 74]
        .into_iter()
        .zip(expected)
        .chain([(80, reverse)])
    {
        let row = goals
            .get(node)
            .ok_or_else(|| format!("missing node {node}"))?;
        let actual = row
            .split_ascii_whitespace()
            .nth(4)
            .and_then(|x| x.parse::<u64>().ok())
            .ok_or_else(|| format!("invalid node {node}"))?;
        match check_equivalence(u64::MAX, actual, word, 0) {
            Ok(()) => (),
            Err(DomainError::Counterexample(w)) => {
                return Err(format!("node {node} first disagreement at address {w}"))
            }
            Err(e) => return Err(format!("node {node} invalid domain {e:?}")),
        }
    }
    if expected[2] != 1 << 42
        || expected[4].count_ones() != 21
        || expected[4].leading_zeros() != 21
        || expected[5] != (1 << 21) | (1 << 42)
        || expected[6] != 1 << 42
        || reverse != 1 << 21
    {
        return Err("section 38.25 predicate disagreement".into());
    }
    Ok(())
}

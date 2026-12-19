// Generate each cell independently of the receiver's columns().
use omega64mm0_core::GENESIS;
use omega64mmx_core::arithmetic_question::{match_target, PairError, Question, TargetError};
use omega64mmx_core::arithmetic_source::{check_rows, Error, GraphError, Problem};
use std::{collections::BTreeSet, fmt::Write as _};

fn pair(name: &str, sub: bool, x: u64, y: u64, witness: u64, answer: u64) -> String {
    let premise = " ok".repeat(64);
    let mut text = String::new();
    for (kind, op, value) in [
        ("witness", "sum", witness),
        ("sound", if sub { "sub" } else { "add" }, answer),
    ] {
        write!(text, "theorem {name}_{kind}: $ board{premise} $ > $ board").unwrap();
        let mut flag = 0;
        for i in 0..64 {
            let a = x >> i & 1;
            let b = y >> i & 1;
            let out = if sub { a < b + flag } else { a + b + flag >= 2 };
            write!(text, " ( {op}{a}{b}{flag}").unwrap();
            let bit = value >> i & 1;
            let (width, selected) = if kind == "witness" { (2, bit) } else { (4, 2 * bit + out as u64) };
            for slot in 0..width {
                text.push_str(if slot == selected { " ok" } else { " bad" });
            }
            text.push_str(" )");
            flag = out as u64;
        }
        text.push_str(" $;\n");
    }
    text
}

// One seed produces 258 distinct targets. The caller checks the disjoint
// third rows across seeds and, in full replay, the actual proof and Rust.
pub fn run_seed(
    s: u64,
    mut observe: impl FnMut(Option<(usize,usize,usize)>, &str, &str),
) -> (String, [usize; 6]) {
    assert!(s < 64);
    let mut totals = [0; 6];
    let genesis = std::str::from_utf8(GENESIS).unwrap();
    let first_name = format!("row0op22ref0x{s}y0z0");
    let first = pair(&first_name, false, s, 0, s, s);
    let second = pair("row1op22ref0x64y0z0", false, 64, 0, 64, 64);
    let third = pair(&format!("row2op22ref0x0y{s}z0"), false, 0, s, s, s);
    let head = format!("{genesis}{first}{second}{third}");
    let name = "row3op22ref3x0y1z0";
    let sum = s + 64;
    let last = pair(name, false, s, 64, sum, sum);
    let good = format!("{head}{last}");
    let source = format!("plus {s} 0 0\nplus 64 0 0\nplus 0 {s} 0\nplus $0 $1 0\n");
    let check = |src: &str, target: &str| check_rows(GENESIS, src.as_bytes(), target.as_bytes());
    let rows = check(&source, &good).unwrap();
    assert_eq!(rows.len(), 4);
    assert_eq!(rows[3].result, sum);
    observe(None, &source, &good);
    let mut seen = BTreeSet::new();
    let mut reject = |family: usize, src: &str, target: String| {
        let suffix = target.strip_prefix(genesis).unwrap();
        assert_eq!(suffix.lines().count(), 8);
        assert_eq!(suffix.lines().skip(4).take(2).collect::<Vec<_>>(), third.lines().collect::<Vec<_>>());
        let first_diff = good.bytes().zip(target.bytes()).position(|(a, b)| a != b).unwrap();
        let row = if family == 0 { 0 } else { 3 };
        let offset = if row == 0 { genesis.len() } else { head.len() };
        let err = check(src, &target).unwrap_err();
        if family == 1 {
            assert!(matches!(err, GraphError::Source(Error { line: 4, problem: Problem::Reference(1) })));
            assert_eq!(first_diff, offset + "theorem row3op22ref3x".len());
        } else {
            let GraphError::Target(actual, _) = err else { panic!("wrong layer for seed {s}") };
            assert_eq!(actual, TargetError::Pair {
                row, start: offset,
                error: PairError::Difference { witness: true, at: first_diff - offset },
            }, "seed {s}, family {family}");
        }
        assert!(seen.insert(suffix.to_owned()), "duplicate seed {s}, family {family}");
        observe(Some((family, totals[family], first_diff)), src, &target);
        totals[family] += 1;
    };
    for b in 0..64 {
        let flip = 1u64 << b;
        let changed = format!("row0op22ref0x{}y0z0", s ^ flip);
        reject(0, &source, good.replace(&first_name, &changed));
        let forward = 3 + b;
        let bad_source = source.replace("$0", &format!("${forward}"));
        let bad_name = format!("row3op22ref3x{forward}y1z0");
        reject(1, &bad_source, good.replace(name, &bad_name));

        // A matching forged answer and witness must fail the arithmetic
        // itself, even when the request also names that wrong answer.
        let false_sum = sum ^ flip;
        let forged = format!("{head}{}", pair(name, false, s, 64, false_sum, false_sum));
        let mut qs: Vec<_> = rows.iter().map(|r| Question {
            name: &r.name, op: r.op, left: r.left, right: r.right, result: r.result,
        }).collect();
        qs[3].result = false_sum;
        assert_eq!(match_target(GENESIS, &qs, forged.as_bytes()), Err(TargetError::Pair {
            row: 3, start: head.len(), error: PairError::Arithmetic,
        }));
        reject(2, &source, forged);
        let wrong = sum ^ flip ^ flip.rotate_left(1);
        let altered = pair(name, false, s, 64, wrong, sum);
        assert_eq!(altered.lines().nth(1), last.lines().nth(1));
        let first_changed = last.split("( sum").zip(altered.split("( sum")).position(|(a,b)| a != b);
        assert_eq!(first_changed, Some(if b == 63 { 1 } else { b as usize + 1 }));
        reject(3, &source, format!("{head}{altered}"));
    }
    let rewire = good.replace(name, "row3op22ref3x2y1z0");
    assert_eq!(check(&source.replace("$0", "$2"), &rewire).unwrap()[3].result, sum);
    reject(4, &source, rewire);
    let diff = s.wrapping_sub(64);
    let minus = pair("row3op24ref3x0y1z0", true, s, 64, diff, diff);
    let other = format!("{head}{minus}");
    assert_eq!(check(&source.replace("plus $0", "minus $0"), &other).unwrap()[3].result, diff);
    reject(5, &source, other);
    assert_eq!(seen.len(), 258);

    assert_eq!(totals, [64, 64, 64, 64, 1, 1]);
    (third, totals)
}

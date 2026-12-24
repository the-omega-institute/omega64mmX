use omega64mmx_core::mismatch;

#[test]
fn exact_order_and_eof() {
    assert_eq!(mismatch(b"ab", b"ab"), None);
    assert_eq!(mismatch(b"ab", b"ba"), Some(0));
    assert_eq!(mismatch(b"ab", b"a"), Some(1));
    assert_eq!(mismatch(b"ab", b"abc"), Some(2));
}

#[test]
fn planes_and_language() {
    let goals = include_str!("../../../tests/ch38.goal");
    for line in goals.lines() {
        let mut f = line.split_whitespace();
        let name = f.next().unwrap();
        let words: Vec<u64> = f.map(|t| t.parse().unwrap()).collect();
        let x = words[0];
        let y = words[1];
        let v = words[3];
        match name {
            "plane" | "no11" => {
                let mut expected = 0;
                for i in 0..64u64 {
                    let digits = format!("{i:06b}");
                    let valid = if name == "plane" {
                        (0..6).all(|k| {
                            x / 2u64.pow(k) % 2 == 0 || i / 2u64.pow(k) % 2 == y / 2u64.pow(k) % 2
                        })
                    } else {
                        !digits.contains("11")
                    };
                    if valid {
                        expected += 1u64 << i;
                    }
                }
                assert_eq!(v, expected, "{line}");
            }
            "count" => assert_eq!(v, format!("{x:b}").matches('1').count() as u64),
            "meet" => assert_eq!(v, x & y),
            "crt" => assert_eq!([v % 3, v % 4, v % 5], words[..3]),
            _ => {}
        }
    }
}

#[test]
fn record_shells_and_euclidean_clock() {
    let mut sizes = [0; 4];
    for x in 0..4 {
        for y in 0..4 {
            for z in 0..4 {
                sizes[[x, y, z].iter().filter(|a| **a >= 2).count()] += 1;
            }
        }
    }
    assert_eq!(sizes, [8, 24, 24, 8]);
    let mut champions = vec![];
    for n in 2..=64 {
        for d in 1..n {
            let (mut a, mut b, mut qs) = (n, d, vec![]);
            while b != 0 {
                qs.push(a / b);
                (a, b) = (b, a % b);
            }
            if qs.len() >= 8 {
                champions.push((n, d, qs));
            }
        }
    }
    assert_eq!(champions, [(55, 34, vec![1, 1, 1, 1, 1, 1, 1, 2])]);
}

// Numerical oracle for the fixed, well-formed inputs. Does not call the checker.
fn pow(x: u64, i: u32) -> u64 {
    x.pow(i)
}
fn digit(x: u64, base: u64, i: u32) -> u64 {
    (x / pow(base, i)) % base
}
fn word(set: impl Fn(u64) -> bool) -> u64 {
    (0..64).filter(|&i| set(i)).map(|i| 1u64 << i).sum()
}
fn steps(mut a: u64, mut b: u64) -> u64 {
    let mut t = 0;
    while b > 0 {
        let q = a / b;
        (a, b) = (b, a - q * b);
        t += 1;
    }
    t
}
fn product(x: u64, y: u64, conj: bool) -> [i128; 4] {
    let split = |u| [3, 2, 1, 0].map(|i| digit(u, 65536, i) as i16 as i128);
    let a = split(x);
    let b = split(y);
    let mut r = [0; 4];
    for i in 0..4 {
        for j in 0..4 {
            let sign = if i == 0 || j == 0 || matches!((i, j), (1, 2) | (2, 3) | (3, 1)) {
                1
            } else {
                -1
            };
            r[i ^ j] += a[i] * b[j] * sign * if conj && i != 0 { -1 } else { 1 };
        }
    }
    r
}

fn division(x: u64, y: u64, positive: bool) -> Option<(u64, u64)> {
    if y == 0 || (positive && x == 0) {
        return None;
    }
    let (q, r) = (x / y, x % y);
    Some(if positive && r == 0 {
        (q - 1, y)
    } else {
        (q, r)
    })
}
fn prime(x: u64, y: u64, z: u64) -> Option<(bool, u64)> {
    let lane = |u, i| digit(u, 1024, i);
    if y >> 60 != 0 || z >> 60 != 0 || [x, y, z].iter().any(|v| (0..6).any(|i| lane(*v, i) > 511)) {
        return None;
    }
    if (0..6).any(|i| lane(x, i) < lane(z, i)) {
        return Some((false, x));
    }
    let mut out = (x >> 60) << 60;
    for i in 0..6 {
        let n = lane(x, i) - lane(z, i) + lane(y, i);
        if n > 511 {
            return None;
        }
        out += n * pow(1024, i);
    }
    Some((true, out))
}
fn calc(op: &str, [x, y, z]: [u64; 3]) -> u64 {
    match op {
        "pinch" | "coherence" => {
            word(|i| digit(x, 2, i as u32) == 1 && (i / 8 == i % 8) == (op == "pinch"))
        }
        "count" => format!("{x:b}").matches('1').count() as u64,
        "transpose" => word(|i| digit(x, 2, (8 * (i % 8) + i / 8) as u32) == 1),
        "eyes" => (0..30).filter(|&i| digit(x, 4, i) == 0).count() as u64,
        "zoom" => {
            let head = (x >> 60) ^ 8;
            (head << 60)
                + y
                + (0..9)
                    .map(|i| digit(x, 64, i) * pow(64, i + 1))
                    .sum::<u64>()
        }
        "step" => prime(x, y, z).unwrap().1,
        "hit" => prime(x, y, z).unwrap().0 as u64,
        "dot" | "spin" | "mulq" => product(x, y, op != "mulq")[z as usize] as u64,
        "plus" => x + y,
        "minus" => x - y,
        "times" => x * y,
        "div" | "quot" => division(x, y, op == "quot").unwrap().0,
        "mod" | "rem" => division(x, y, op == "rem").unwrap().1,
        "crt" => (0..60)
            .find(|v| v % 3 == x && v % 4 == y && v % 5 == z)
            .unwrap(),
        "tick" => steps(x, y),
        "plane" => word(|w| (0..6).all(|i| digit(x, 2, i) * digit(w, 2, i) == digit(y, 2, i))),
        "or" => word(|i| digit(x, 2, i as u32) + digit(y, 2, i as u32) > 0),
        "meet" => word(|i| digit(x, 2, i as u32) * digit(y, 2, i as u32) == 1),
        "no11" => word(|i| !format!("{i:06b}").contains("11")),
        "cell" => 8 * (x ^ y) + x,
        "conj" => {
            let r = x % 8;
            let c = (x / 8) ^ r;
            8 * (c ^ r) + c
        }
        "shell" => format!("{:03b}", x / 8).matches('1').count() as u64,
        "shadow" => (0..10)
            .map(|i| (digit(x, 64, i) / 8) * 8 * pow(64, i))
            .sum(),
        "shr" => x / pow(2, y as u32),
        _ => panic!("unexpected operation {op}"),
    }
}

fn trace(s: &str) -> (Vec<u64>, String, Vec<(usize, usize, usize)>) {
    use std::collections::BTreeSet;
    let mut edges = Vec::new();
    let mut outputs = Vec::new();
    let mut ops = BTreeSet::new();
    let mut result = String::new();

    for l in s.lines() {
        let f: Vec<_> = l.split('#').next().unwrap().split_whitespace().collect();
        if f.is_empty() {
            continue;
        }
        let [op, a, b, c] = f[..] else { panic!() };
        let [x, y, z] = [(0, a), (1, b), (2, c)].map(|(slot, t)| {
            if let Some(k) = t.strip_prefix('$') {
                edges.push((outputs.len(), slot, k.parse().unwrap()));
                outputs[k.parse::<usize>().unwrap()]
            } else if let Some(h) = t.strip_prefix("0x") {
                u64::from_str_radix(h, 16).unwrap()
            } else {
                t.parse().unwrap()
            }
        });
        if outputs.len() == 49 {
            assert_eq!(ops.len(), 28);
        }
        let v = calc(op, [x, y, z]);
        result.push_str(&format!("{op} {x} {y} {z} {v}\n"));
        outputs.push(v);
        ops.insert(op);
    }

    (outputs, result, edges)
}
const SOURCE: &str = include_str!("../../../tests/ch38.o64");

#[test]
fn replay_all_observations_independently() {
    let (v, text, edges) = trace(SOURCE);
    assert_eq!(v.len(), 75);
    assert_eq!(edges.iter().filter(|e| e.0 < 49).count(), 23);
    assert_eq!(edges.len(), 47);
    assert_eq!(text, include_str!("../../../tests/ch38.goal"));
    for (i, _, j) in &edges {
        if *i >= 49 {
            assert!(*j >= if *i >= 60 { 60 } else { 49 });
        }
    }
    let rewritten = SOURCE.replace("meet $72 $73 0", "meet $72 $54 0");
    let (_, other, wires) = trace(&rewritten);
    assert_eq!(text, other);
    assert_ne!(edges, wires);
    assert!(wires.contains(&(74, 1, 54)));
}

#[test]
fn radix_four_and_binary_are_distinct_derivations() {
    let (v, _, _) = trace(SOURCE);
    let mut seen = 0u64;
    for w in 0u64..64 {
        let z = [w % 4, w / 4 % 4, w / 16];
        assert_eq!(w, z[0] + 4 * z[1] + 16 * z[2]);
        let a = z == [2, 2, 2];
        let (q, d) = (w >> 3, w & 7);
        let valid = !format!("{w:06b}").contains("11");
        let both = q + d == 7 && valid;
        let b = both && q > d;
        for (row, predicate) in [
            (56, z.iter().all(|u| u % 2 == 0)),
            (58, z.iter().all(|u| *u >= 2)),
            (59, a),
            (70, q + d == 7),
            (71, valid),
            (72, both),
            (74, b),
        ] {
            assert_eq!(v[row] >> w & 1, predicate as u64, "row {row}, w={w}");
        }
        assert_eq!(a, w == 42);
        assert_eq!(b, w == 42);
        seen |= 1 << w;
    }
    assert_eq!(seen, u64::MAX);
    let without_witness = seen ^ (1 << 42);
    assert_eq!(v[59] & without_witness, 0);
    assert_eq!(v[74] & without_witness, 0);
    assert_eq!(v[72], (1 << 21) | (1 << 42));
    assert_eq!(v[72] & !v[73], 1 << 21);
    let weak = calc("plane", [61, 40, 0]) & v[71];
    assert_eq!(weak, (1 << 40) | (1 << 42));
    assert_eq!(weak >> 42, 1);
    assert_ne!(weak, v[74]);
    let (other, _, _) = trace(&SOURCE.replace("plane 42 42 0", "plane 40 40 0"));
    assert_eq!(other[41], 18374966855136706560);
    for i in [42, 45] {
        assert_eq!(v[i], 1 << 42);
        assert_eq!(other[i], weak);
    }
    assert_eq!(other[46], 1);
    assert_eq!(v[46], 1);
    assert_eq!(other.len(), v.len());
    for i in 0..v.len() {
        assert_eq!(v[i] != other[i], matches!(i, 41 | 42 | 45));
    }
    assert_eq!(v[71], 0x73700370737);
    assert_ne!(v[71], 0x73700003737);
}

#[test]
fn morton_syndrome_is_a_predicate_on_the_chosen_layout() {
    let pack = |g, p| {
        (0..3)
            .map(|k| (2 * digit(g, 2, k) + digit(p, 2, k)) * 4u64.pow(k))
            .sum::<u64>()
    };
    let syndrome = |w: u64| (w ^ (w >> 1)) & 21;
    let (v, _, _) = trace(SOURCE);
    let mut seen = 0u64;
    let mut masks = [0u64; 8];
    for index in 0..64 {
        let (g, p) = (index / 8, index % 8);
        let w = pack(g, p);
        assert_eq!(seen >> w & 1, 0);
        assert_eq!(v[74] >> index & 1 == 1, w == 38);
        seen |= 1 << w;
        assert_eq!(syndrome(w), pack(0, g ^ p));
        assert_eq!(syndrome(w) == 0, v[0] >> index & 1 == 1);
        assert_eq!(syndrome(w) != 0, v[1] >> index & 1 == 1);
        assert_eq!(v[59] >> w & 1 == 1, (g, p) == (7, 0));
        let cell = calc("cell", [g, p, 0]);
        let swapped = calc("conj", [cell, 0, 0]);
        assert_eq!(cell == swapped, g == p);
        assert_eq!(calc("shell", [cell, 0, 0]), (g ^ p).count_ones() as u64);
        let label = |c, k| 2 * digit(c / 8, 2, k) + digit(c % 8, 2, k);
        let square = |t: u64| [0, 1, 3, 2][t as usize];
        for k in 0..3 {
            let t = [0, 2, 3, 1][digit(w, 4, k) as usize];
            assert_eq!(t, label(cell, k));
            assert_eq!(square(t), label(swapped, k));
        }
        for axes in 0..8 {
            let keep = (g ^ p) & axes == 0;
            assert_eq!(syndrome(w) & pack(0, axes) == 0, keep);
            let mut trace_zero = true;
            let mut commutes = true;
            for k in 0..3 {
                if digit(axes, 2, k) == 1 {
                    let t = label(cell, k);
                    trace_zero &= (square(t) ^ t) == 0;
                    commutes &= t / 2 == 0;
                }
            }
            assert_eq!(keep, trace_zero);
            assert_eq!(keep, commutes);
            if keep {
                masks[axes as usize] |= 1 << w;
            }
        }
    }
    assert_eq!(seen, u64::MAX);
    assert_eq!(masks.map(u64::count_ones), [64, 32, 32, 16, 32, 16, 16, 8]);
    for i in 0..8 {
        for j in 0..8 {
            assert_eq!(masks[i] & masks[j], masks[i | j]);
        }
    }
    let raw = word(|w| (0..3).all(|i| digit(w, 4, i) < 2));
    assert_eq!(raw.count_ones(), 8);
    assert_eq!(raw & masks[7], 1);
    assert_eq!(raw >> 3 & 1, 0);
    assert_eq!(masks[7] >> 3 & 1, 1);
    assert_eq!(pack(7, 0), 42);
    assert_eq!(pack(0, 7), 21);
    assert_eq!(pack(5, 2), 38);
    assert_eq!(syndrome(42), 21);
    assert_eq!(syndrome(21), 21);
    assert_eq!(masks[7] & v[72], 0);
    assert_eq!(word(|w| syndrome(w) == 21).count_ones(), 8);
}

#[test]
fn pauli_expansion_and_dephasing_on_matrix_units() {
    // Row major, with real iY so all coefficients are exact integers.
    let id = [1, 0, 0, 1];
    let z = [1, 0, 0, -1];
    let x = [0, 1, 1, 0];
    let iy = [0, 1, -1, 0];
    for (unit, (a, b, sign)) in [(id, z, 1), (x, iy, 1), (x, iy, -1), (id, z, -1)]
        .into_iter()
        .enumerate()
    {
        for k in 0..4 {
            let twice = a[k] + sign * b[k];
            assert_eq!(twice, 2 * i32::from(k == unit));
            let conjugated = z[3 * (k / 2)] * twice * z[3 * (k % 2)];
            assert_eq!(twice + conjugated, 4 * i32::from(k == unit && k % 3 == 0));
        }
    }
}

#[test]
fn finite_boundaries() {
    for i in 0..64 {
        let input = 1u64 << i;
        let t = calc("transpose", [input, 0, 0]);
        assert_eq!(t, 1u64 << (8 * (i % 8) + i / 8));
        assert_eq!(calc("transpose", [t, 0, 0]), input);
        let b = calc("cell", [i / 8, i % 8, 0]);
        assert_eq!(calc("conj", [b, 0, 0]), calc("cell", [i % 8, i / 8, 0]));
        assert_eq!(calc("conj", [calc("conj", [b, 0, 0]), 0, 0]), b);
    }
    for i in 0..60 {
        assert_eq!(calc("crt", [i % 3, i % 4, i % 5]), i);
    }
    assert!((0..24).all(|i| (i % 2, i % 4, i % 6) != (0, 1, 2)));
    for j in 0..10 {
        assert_eq!(calc("shadow", [56 << (6 * j), 0, 0]), 56 << (6 * j));
    }
    let mut n = 0;
    for t in 0..64u64.pow(3) {
        if (0..3).any(|i| digit(t, 64, i) < 8) {
            n += 1;
        }
    }
    assert_eq!(n, 86528);
    let parsed = omega64mmx_core::arithmetic_source::parse(SOURCE.as_bytes()).unwrap();
    assert_eq!(n, parsed[39].result * 512);
    assert_eq!(calc("shadow", [u64::MAX, 0, 0]), 0x0e38_e38e_38e3_8e38);
    let (rows, _, _) = trace(SOURCE);
    let value = |word| {
        [2u64, 3, 5, 7, 11, 13]
            .into_iter()
            .enumerate()
            .map(|(i, p)| p.pow(digit(word, 1024, i as u32) as u32))
            .product::<u64>()
    };
    assert_eq!(value(0x5000_0000_0000_0402), 12);
    assert_eq!(value(rows[9]), 130);
    assert_eq!(rows[10], 0);
    assert_eq!(rows[11], rows[9]);
    let mut live = u64::MAX;
    for (m, v, expected) in [(1, 0, 32), (1, 0, 32), (2, 0, 16), (1, 1, 0)] {
        live &= calc("plane", [m, v, 0]);
        assert_eq!(live.count_ones(), expected);
    }
    let extreme = 0x8000_8000_8000_8000;
    assert_eq!(product(extreme, extreme, true), [1i128 << 32, 0, 0, 0]);
    let z = |x| calc("zoom", [x, 21, 0]);
    assert_eq!(z(0), z(1 << 54));
    assert_eq!(z(z(0x3018555555555555)), 0x3555555555555555);
    for i in 0..6 {
        let unit = 1024u64.pow(i);
        let others = (0..6)
            .filter(|j| *j != i)
            .map(|j| 511 * 1024u64.pow(j))
            .sum();
        assert_eq!(prime(others, 0, unit), Some((false, others)));
        assert_eq!(prime(511 * unit, unit, 0), None);
        assert_eq!(prime(511 * unit, unit, unit), Some((true, 511 * unit)));
    }
    assert_eq!(division(64, 8, true), Some((7, 8)));
    assert_eq!(division(64, 8, false), Some((8, 0)));
    for pos in [true, false] {
        assert_eq!(division(12, 0, pos), None);
    }
    assert_eq!(division(0, 1, true), None);
}

#[test]
fn support_and_purity_do_not_fix_a_gate_readout() {
    let w = [1, 1, -1, -1, -1, -1, -1, -1];
    for (s, prob, neg) in [
        ([1i64; 8], 296, false),
        ([1, 1, 1, 1, 1, 1, -1, -1], 200, true),
    ] {
        let m = |i: usize, j: usize| i64::from(i == j) + s[i] * s[j];
        let (mut support, mut purity, mut quad, mut p) = (0u64, 0, 0, 0);
        for i in 0..8 {
            assert_eq!(m(i, i), 2);
            for j in 0..8 {
                if m(i, j) != 0 {
                    support |= 1 << (8 * i + j);
                }
                purity += m(i, j) * m(j, i);
                quad += w[i] * m((j & 4) | (i & 3), (i & 4) | (j & 3)) * w[j];
            }
            if i & 2 == 0 {
                for a in [0, 2] {
                    for b in [0, 2] {
                        let u = |x| if x == 0 { 3 } else { 4 };
                        p += u(a) * m(i | a, i | b) * u(b);
                    }
                }
            }
        }
        assert_eq!(support, u64::MAX);
        assert_eq!(purity, 88);
        assert_eq!(p, prob);
        assert_eq!(quad, if neg { -24 } else { 24 });
    }
}

#[test]
fn earliest_disagreement_and_nonempty_domain() {
    use omega64mmx_core::claims::{check_domain, first_mismatch, DomainError::*};
    let u = 1u64 << 42;
    assert_eq!(first_mismatch(u | (1 << 40), u), Some(40));
    assert_eq!(first_mismatch(u, u), None);
    for i in 0..64 {
        assert_eq!(first_mismatch(0, u64::MAX << i), Some(i));
        assert_eq!(check_domain(1 << i, !(1 << i), i as u8), Ok(()));
    }
    assert_eq!(check_domain(0, 0, 0), Err(Empty));
    assert_eq!(check_domain(1, 0, 64), Err(InvalidWitness));
    assert_eq!(check_domain(1, 0, 1), Err(InvalidWitness));
    assert_eq!(check_domain(3, 2, 0), Err(Counterexample(1)));
    assert_eq!(check_domain(u64::MAX, u | 2, 0), Err(Counterexample(1)));
}

#[test]
fn equality_is_restricted_to_an_independent_nonempty_domain() {
    use omega64mmx_core::claims::{check_equivalence, DomainError::*};
    let non_affine = word(|i| i & 3 != 3);
    assert_eq!(non_affine.count_ones(), 48);
    assert_eq!(check_equivalence(non_affine, 0, !non_affine, 0), Ok(()));
    assert_eq!(
        check_equivalence(non_affine, 0, !non_affine, 3),
        Err(InvalidWitness)
    );
    assert_eq!(
        check_equivalence(non_affine, 0, 8 | 16, 0),
        Err(Counterexample(4))
    );
    assert_eq!(check_equivalence(3, 2, 0, 0), Err(Counterexample(1)));
    assert_eq!(check_equivalence(0, 0, 0, 0), Err(Empty));

    for rank in 0..=6 {
        let mut planes: Vec<_> = (0..rank)
            .map(|k| calc("plane", [1 << k, 42 & (1 << k), 0]))
            .collect();
        planes.push(planes.first().copied().unwrap_or(u64::MAX));
        let live = planes.iter().fold(u64::MAX, |u, m| u & m);
        assert_eq!(live.count_ones(), 1 << (6 - rank));
        assert_eq!(planes.iter().rev().fold(u64::MAX, |u, m| u & m), live);
        assert_eq!(check_equivalence(live, 0, !live, 42), Ok(()));
    }
}

#[test]
fn progress_counts_each_exponent_and_preserves_the_header() {
    use omega64mmx_core::claims::{packed_rank, ranked_transition};
    for tag in [0, 5, 15] {
        let header = tag << 60;
        for i in 0..6 {
            let unit = 1u64 << (10 * i);
            let before = header | (511 * unit);
            assert_eq!(packed_rank(before), 511);
            assert!(ranked_transition(before, header | (510 * unit), 0, unit));
            assert!(!ranked_transition(before, before, 0, unit));
            assert!(!ranked_transition(
                before,
                (header ^ (1 << 60)) | (510 * unit),
                0,
                unit
            ));
        }
    }
    assert_eq!(packed_rank(u64::MAX), 6 * 1023);
    assert!(!ranked_transition(1, 1, 1, 1));
    assert!(!ranked_transition(1024, 1, 0, 1));
    assert!(!ranked_transition(1025, 1, 0, 1));
}

#[test]
fn carry_and_borrow_columns_cover_every_bit() {
    use omega64mmx_core::arithmetic_question::{columns, Operation};
    let operands = [0, 1, 2, 8, 56, 64, 1 << 63, 0x5555_aaaa_5555_aaaa, u64::MAX];
    for left in operands {
        for right in operands {
            for op in [Operation::Add, Operation::Sub, Operation::And, Operation::Or, Operation::Xor] {
                let (word, final_flag) = match op {
                    Operation::Add => left.overflowing_add(right),
                    Operation::Sub => left.overflowing_sub(right),
                    Operation::And => (left & right, false),
                    Operation::Or => (left | right, false),
                    Operation::Xor => (left ^ right, false),
                };
                let trace = columns(op, left, right, word).unwrap();
                assert_eq!(trace.len(), 64);
                assert!(!trace[0].incoming);
                assert_eq!(trace[63].outgoing, final_flag);
                for (i, column) in trace.iter().enumerate() {
                    let a = ((left >> i) & 1) as i8;
                    let b = ((right >> i) & 1) as i8;
                    let c = i8::from(column.incoming);
                    let total = match op {
                        Operation::Add => a + b + c,
                        Operation::Sub => a - b - c,
                        Operation::And => a & b,
                        Operation::Or => a | b,
                        Operation::Xor => a ^ b,
                    };
                    let result = total.rem_euclid(2) != 0;
                    let outgoing = !(0..2).contains(&total);
                    assert_eq!(column.result, result);
                    assert_eq!(column.outgoing, outgoing);
                    assert_eq!(column.selected_slot(true), usize::from(result));
                    assert_eq!(column.selected_slot(false), 2 * usize::from(result) + usize::from(outgoing));
                    if let Some(next) = trace.get(i + 1) {
                        assert_eq!(next.incoming, outgoing);
                    }
                }
                assert!(columns(op, left, right, word ^ (1 << 63)).is_none());
            }
        }
    }
}

#[test]
fn arithmetic_pair_reports_the_first_changed_or_missing_byte() {
    use omega64mmx_core::arithmetic_question::{match_pair, Operation, PairError};
    // 0 - 1 keeps the borrow set from the second bit through the last column.
    let board = " ok".repeat(64);
    let sum = " ( sum010 bad ok )".to_owned() + &" ( sum001 bad ok )".repeat(63);
    let sub = " ( sub010 bad bad bad ok )".to_owned() + &" ( sub001 bad bad bad ok )".repeat(63);
    let a = format!("theorem probe_witness: $ board{board} $ > $ board{sum} $;\n");
    let b = format!("theorem probe_sound: $ board{board} $ > $ board{sub} $;\n");
    let pair = format!("{a}{b}");
    let check = |input: &[u8]| match_pair(input, b"probe", Operation::Sub, 0, 1, u64::MAX);
    assert_eq!(check(format!("{pair}next").as_bytes()), Ok(pair.len()));
    for i in [0, a.len()-1, a.len(), pair.len()-1] {
        let mut changed = pair.as_bytes().to_vec();
        changed[i] ^= 1;
        let error = PairError::Difference { witness: i < a.len(), at: i };
        assert_eq!(check(&changed), Err(error));
        assert_eq!(check(&changed[..i]), Err(error));
    }
    assert_eq!(match_pair(pair.as_bytes(), b"probe", Operation::Sub, 0, 1, 0), Err(PairError::Arithmetic));
}

#[test]
fn declared_pair_name_cannot_add_a_statement() {
    use omega64mmx_core::arithmetic_question::{match_pair, Operation, PairError};
    for name in ["", "_", "0x", "ok:", "a\ntheorem b", "q$"] {
        assert_eq!(match_pair(b"", name.as_bytes(), Operation::Add, 0, 0, 0), Err(PairError::Name));
    }
}

#[test]
fn identity_preserves_slots_and_reference_mask() {
    use omega64mmx_core::arithmetic_question::{graph_name, GraphOp::*, Operand::*};
    assert_eq!(graph_name(0, Plus, Literal(0), Literal(u64::MAX), Literal(0)),
        b"row0op22ref0x0y18446744073709551615z0");
    assert_eq!(graph_name(1, Minus, Literal(0), Prior(0), Literal(0)), b"row1op24ref2x0y0z0");
    assert_eq!(graph_name(4095, Neg, Prior(0), Literal(0), Literal(0)), b"row4095op32ref1x0y0z0");
    assert_eq!(graph_name(2, Plus, Prior(0), Prior(1), Literal(0)), b"row2op22ref3x0y1z0");
    assert_ne!(graph_name(2, Plus, Prior(0), Prior(1), Literal(0)), graph_name(2, Plus, Prior(1), Prior(0), Literal(0)));
}

#[test]
fn raw_graph_bytes_bind_the_arithmetic_target() {
    use omega64mmx_core::arithmetic_source::{check_graph, parse};
    let genesis = b"fixed\n";
    let source = b"# first\r\n\x0cplus\t0x00 000 0#skip\n\nneg $00 0 0";
    let row = |s: &str, op: &str| {
        let p = " ok".repeat(64);
        let a = " ( sum000 ok bad )".repeat(64);
        let b = format!(" ( {op}000 ok bad bad bad )").repeat(64);
        format!("theorem {s}_witness: $ board{p} $ > $ board{a} $;\ntheorem {s}_sound: $ board{p} $ > $ board{b} $;\n")
    };
    let first = row("row0op22ref0x0y0z0", "add");
    let second = row("row1op32ref1x0y0z0", "sub");
    let target = format!("fixed\n{first}{second}");
    assert_eq!(check_graph(genesis, source, target.as_bytes()).unwrap(), 2);
    assert!(check_graph(genesis, b"plus 0 0 0\nneg 0 0 0", target.as_bytes()).is_err());
    assert!(check_graph(genesis, source, format!("fixed\n{second}{first}").as_bytes()).is_err());
    assert!(check_graph(genesis, source, format!("{target}\n").as_bytes()).is_err());
    assert!(parse(b"minus 18446744073709551615 0xFFFFFFFFFFFFFFFF 0").is_ok());
    for text in ["plus 18446744073709551616 0 0", "plus 0x 1 0", "plus $ 0 0",
                 "plus $0x0 0 0", "plus 1\x0b0 0", "plus 0 0#missing", "plus 0 0 0\nneg 0 0 $0"] {
        assert!(parse(text.as_bytes()).is_err(), "{text}");
    }
}

#[test]
fn theorem_count_requires_exactly_two_per_bounded_row() {
    use omega64mmx_core::arithmetic_source::pair_results;
    let paired = |n, t| matches!(pair_results(Ok(n), Ok(t)), Ok(rows) if rows == n);
    assert!(pair_results(Ok(1), Err("invalid proof")).is_err());
    assert!(paired(1, 2));
    assert!(paired(4096, 8192));
    for (rows, count) in [(0, 0), (2, 3), (2, 5), (4097, 8194), (usize::MAX, 0)] {
        assert!(!paired(rows, count));
    }
}

#[test]
fn bitwise_rows_bind_both_theorems_and_exact_references() {
    use omega64mmx_core::arithmetic_source::check_graph;
    let source = "meet 3 6 0\nand $0 6 0\nor $1 5 0\nxor $2 $0 0";
    let mut target = String::from("fixed\n");
    for (name, family, x, y, result) in [
        ("row0op21ref0x3y6z0", "meet", 3u64, 6u64, 2u64),
        ("row1op25ref1x0y6z0", "meet", 2, 6, 2),
        ("row2op26ref1x1y5z0", "union", 2, 5, 7),
        ("row3op27ref3x2y0z0", "xor", 7, 2, 5),
    ] {
        let mut cells = String::new();
        for i in 0..64 {
            let slots = if result >> i & 1 == 0 { "ok bad" } else { "bad ok" };
            cells.push_str(&format!(" ( {family}{}{} {slots} )", x >> i & 1, y >> i & 1));
        }
        let premise = " ok".repeat(64);
        for suffix in ["witness", "sound"] {
            target.push_str(&format!("theorem {name}_{suffix}: $ board{premise} $ > $ board{cells} $;\n"));
        }
    }
    let check = |s: &str, t: &str| check_graph(b"fixed\n", s.as_bytes(), t.as_bytes());
    assert_eq!(check(source, &target).unwrap(), 4);
    for changed in [source.replace("meet", "and"), source.replace("$2 $0", "$2 $1"),
                    source.replace("or $1", "or 2"), source.replace("3 6 0", "3 6 1")] {
        assert!(check(&changed, &target).is_err());
    }
    for cells in ["meet10 ok bad", "union10 bad ok", "xor00 ok bad"] {
        assert!(target.contains(cells));
        for (index, _) in target.match_indices(cells) {
            let mut bad = target.clone();
            bad.replace_range(index..index + cells.len(), &cells.replace("bad", "ok"));
            assert!(check(source, &bad).is_err());
        }
    }
}

#[test]
fn shifts_preserve_masked_input_bits_and_distance_edges() {
    use omega64mmx_core::arithmetic_source::{check_graph, parse};
    let x = 0xaaaa_0001_0000_5555u64;
    let premise = " ok".repeat(64);
    for (label, id) in [("shl", 28), ("shr", 29)] {
        for d in 0..64 {
            let source = format!("{label} {x} {d} 0");
            let mut target = String::from("fixed\n");
            let mut cells = String::new();
            for i in 0..64 {
                let (j, keep) = if label == "shl" { ((i+64-d)%64, i>=d) }
                    else { ((i+d)%64, i+d<64) };
                let bit = x >> j & 1;
                let slots = if keep && bit==1 { "bad ok" } else { "ok bad" };
                cells.push_str(&format!(" ( meet{bit}{} {slots} )", keep as u8));
            }
            for suffix in ["witness","sound"] {
                let name = format!("row0op{id}ref0x{x}y{d}z0_{suffix}");
                target.push_str(&format!("theorem {name}: $ board{premise} $ > $ board{cells} $;\n"));
            }
            let check = |t:&str| check_graph(b"fixed\n",source.as_bytes(),t.as_bytes());
            assert_eq!(check(&target).unwrap(),1);
            if d==63 {
                assert!(target.contains("meet10 ok bad"));
                assert!(check(&target.replacen("meet10 ok bad","meet00 ok bad",1)).is_err());
            }
        }
        let referenced = format!("plus 60 3 0\n{label} {x} $0 0");
        let rows = parse(referenced.as_bytes()).unwrap();
        assert_eq!(rows[1].name, format!("row1op{id}ref2x{x}y0z0").as_bytes());
        assert_eq!(rows[1].result, if label=="shl" {x << 63} else {x >> 63});
        for y in ["64","18446744073709551615","$0"] {
            assert!(parse(format!("plus 63 1 0\n{label} {x} {y} 0").as_bytes()).is_err());
        }
    }
}

#[test]
fn planes_and_no11_cover_every_address() {
    use omega64mmx_core::arithmetic_source::parse;
    let mut valid = 0;
    for x in 0..64u64 {
        for y in 0..64u64 {
            let src = format!("plane {x} {y} 0");
            let rows = parse(src.as_bytes());
            if y & !x != 0 {
                assert!(rows.is_err(), "{src}");
                continue;
            }
            valid += 1;
            let out = rows.unwrap()[0].result;
            for i in 0..64u64 {
                assert_eq!(out >> i & 1, u64::from(i & x == y), "{src}, {i}");
            }
        }
    }
    assert_eq!(valid, 729);
    let rows = parse(b"plane 61 40 0\nno11 0 0 0\nmeet $0 $1 0\nshr $2 42 0").unwrap();
    for i in 0..64u64 {
        let free = (0..5).all(|j| i >> j & 3 != 3);
        assert_eq!(rows[1].result >> i & 1, u64::from(free));
    }
    assert_eq!(rows[1].result >> 12 & 1, 0);
    assert_eq!(rows[2].result, (1 << 40) | (1 << 42));
    assert_eq!(rows[3].result, 1);
    for bad in ["plane 64 0 0", "plane 63 64 0", "plane 0 0 1", "no11 1 0 0",
                "no11 0 1 0", "no11 0 0 1", "plus 0 0 0\nno11 $0 0 0",
                "plus 0 0 0\nno11 0 $0 0", "plus 0 0 0\nno11 0 0 $0"] {
        assert!(parse(bad.as_bytes()).is_err(), "{bad}");
    }
}

#[test]
fn both_address_constructions_keep_the_direction_condition() {
    use omega64mmx_core::arithmetic_source::parse;
    let a = b"plane 1 0 0\nplane 2 2 0\nplane 4 0 0\nplane 8 8 0\n\
              plane 16 0 0\nplane 32 32 0\nmeet $0 $2 0\nmeet $6 $4 0\n\
              meet $1 $3 0\nmeet $8 $5 0\nmeet $7 $9 0";
    let b = b"plane 9 1 0\nplane 9 8 0\nor $0 $1 0\n\
              plane 18 2 0\nplane 18 16 0\nor $3 $4 0\n\
              plane 36 4 0\nplane 36 32 0\nor $6 $7 0\n\
              meet $2 $5 0\nmeet $9 $8 0\nno11 0 0 0\nmeet $10 $11 0\n\
              plane 32 32 0\nmeet $12 $13 0\nplane 32 0 0\nmeet $12 $15 0";
    let first = parse(a).unwrap();
    let second = parse(b).unwrap();
    assert_eq!(first[10].result, 1 << 42);
    assert_eq!(second[12].result, (1 << 21) | (1 << 42));
    assert_eq!(second[14].result, 1 << 42);
    assert_eq!(second[16].result, 1 << 21);
    for i in 0..64 {
        assert_eq!((second[10].result >> i) & 1, u64::from(i / 8 + i % 8 == 7));
    }
}

#[test]
fn matrix_positions_and_literal_padding() {
    use omega64mmx_core::arithmetic_source::parse;
    for row in 0..8 {
        for column in 0..8 {
            let x = 1u64 << (8 * row + column);
            let y = 1u64 << (8 * column + row);
            let source = format!("pinch {x} 0 0\ncoherence {x} 0 0\ntranspose {x} 0 0\ntranspose $2 0 0");
            let rows = parse(source.as_bytes()).unwrap();
            assert_eq!(rows[0].result, if row == column { x } else { 0 });
            assert_eq!(rows[1].result, if row == column { 0 } else { x });
            assert_eq!(rows[2].result, y);
            assert_eq!(rows[3].result, x);
            assert_eq!(rows[3].name, b"row3op3ref1x2y0z0");
        }
    }
    for op in ["pinch", "coherence", "transpose"] {
        for tail in ["1 0", "0 1", "$0 0", "0 $0"] {
            let src = format!("pinch 0 0 0\n{op} 1 {tail}");
            assert!(parse(src.as_bytes()).is_err(), "{src}");
        }
    }
}

#[test]
fn fields_cover_cells_frames_and_discarded_slots() {
    use omega64mmx_core::arithmetic_source::parse;
    for w in 0..64u64 {
        let (high, low) = (w / 8, w % 8);
        let src = format!("cell {low} {} 0\nconj $0 0 0\nconj $1 0 0", high ^ low);
        let rows = parse(src.as_bytes()).unwrap();
        assert_eq!(rows[0].result, w);
        assert_eq!(rows[1].result, high * 8 + (low ^ high));
        assert_eq!(rows[2].result, w);
        for x in (0..64).map(|i| 1u64 << i).chain([0, u64::MAX]) {
            let src = format!("zoom {x} {w} 0\nshadow {x} 0 0");
            let rows = parse(src.as_bytes()).unwrap();
            let head = (x / 64u64.pow(10)) ^ 8;
            let mut projected = 0u64;
            let mut slots = x;
            for j in 0..10 {
                projected += (slots % 64 / 8) * 8 * 64u64.pow(j);
                slots /= 64;
            }
            assert_eq!(rows[0].result, head * 64u64.pow(10) + (x % 64u64.pow(9)) * 64 + w);
            assert_eq!(rows[1].result, projected);
        }
    }
    for bad in ["cell 8 0 0", "cell 0 8 0", "cell 0 0 1", "conj 64 0 0",
        "conj 0 1 0", "zoom 0 64 0", "zoom 0 0 1", "shadow 0 1 0",
        "cell 0 0 0\nconj $0 $0 0", "cell 0 0 0\nshadow 0 $0 0"] {
        assert!(parse(bad.as_bytes()).is_err(), "{bad}");
    }
}

#[test]
fn counts_bind_low_bits_and_exclude_the_frame_header() {
    use omega64mmx_core::arithmetic_source::parse;
    for x in (0..64).map(|i| 1u64 << i).chain([0, u64::MAX, 0xf000000000000000, 0xaaaaaaaaaaaaaaaa]) {
        let rows = parse(format!("count {x} 0 0\neyes {x} 0 0").as_bytes()).unwrap();
        let zeros = (0..30).filter(|i| x / 4u64.pow(*i) % 4 == 0).count();
        assert_eq!(rows[0].result, u64::from(x.count_ones()));
        assert_eq!(rows[1].result, zeros as u64);
    }
    for x in 0..64u64 {
        let rows = parse(format!("shell {x} 0 0").as_bytes()).unwrap();
        assert_eq!(rows[0].result, u64::from((x / 8).count_ones()));
    }
    for op in ["count", "eyes", "shell"] {
        for slots in ["1 0", "0 1", "$0 0", "0 $0"] {
            assert!(parse(format!("plus 0 0 0\n{op} 0 {slots}").as_bytes()).is_err());
        }
    }
    assert!(parse(b"shell 64 0 0").is_err());
}

#[test]
fn both_remainder_conventions_cover_exact_division_and_word_limits() {
    use omega64mmx_core::arithmetic_source::parse;
    for x in [0, 1, 2, 7, 8, 9, 1u64 << 63, u64::MAX-1, u64::MAX] {
        for y in [1, 2, 3, 4, 8, 1u64 << 63, u64::MAX] {
            for (q, r, offset) in [("quot", "rem", 1u64), ("div", "mod", 0)] {
                let src = format!("{q} {x} {y} 0\n{r} {x} {y} 0");
                if x < offset {
                    assert!(parse(src.as_bytes()).is_err());
                    continue;
                }
                let rows = parse(src.as_bytes()).unwrap();
                let (a, b) = (rows[0].result, rows[1].result);
                assert_eq!(x as u128, a as u128 * y as u128 + b as u128);
                assert!(b >= offset && b - offset < y);
            }
        }
    }
    for op in ["quot", "rem", "div", "mod"] {
        for slots in ["1 0 0", "1 $0 0", "1 1 1", "1 1 $0"] {
            assert!(parse(format!("plus 0 0 0\n{op} {slots}").as_bytes()).is_err());
        }
    }
    for op in ["quot", "rem"] {
        assert!(parse(format!("plus 0 0 0\n{op} $0 1 0").as_bytes()).is_err());
    }
}

#[test]
fn partial_products_wrap_and_ticks_include_the_last_step() {
    use omega64mmx_core::arithmetic_source::parse;
    let words = [0, 1, 3, 0xffffffff, 1 << 32, 1u64 << 63, u64::MAX];
    for x in words {
        for y in words {
            let src = format!("times {x} {y} 0");
            assert_eq!(parse(src.as_bytes()).unwrap()[0].result, (x as u128 * y as u128) as u64);
        }
    }
    for (x, y, expected) in [(0, 5, 1), (64, 8, 1), (13, 8, 5), (8, 13, 6),
        (7540113804746346429u64, 12200160415121876738u64, 92)] {
        let src = format!("tick {x} {y} 0");
        assert_eq!(parse(src.as_bytes()).unwrap()[0].result, expected);
    }
    for src in ["tick 7 0 0", "plus 0 0 0\ntick 1 $0 0", "tick 2 1 1",
        "times 1 0 1", "plus 0 0 0\ntimes 1 1 $0", "plus 0 0 0\ntick 1 1 $0"] {
        assert!(parse(src.as_bytes()).is_err(), "{src}");
    }
}

#[test]
fn crt_recovers_three_residues_and_retains_every_reference() {
    use omega64mmx_core::arithmetic_source::parse;
    assert_eq!(parse(b"crt 0 0 1").unwrap()[0].result, 36);
    for n in 0..60u64 {
        let (x, y, z) = (n % 3, n % 4, n % 5);
        for mask in 0..8 {
            let arg = |i: u32, v: u64| if mask & (1 << i) != 0 {
                (format!("${}", i), u64::from(i))
            } else {
                (v.to_string(), v)
            };
            let (a, u) = arg(0, x);
            let (b, v) = arg(1, y);
            let (c, w) = arg(2, z);
            let src = format!("plus {x} 0 0\nplus {y} 0 0\nplus {z} 0 0\ncrt {a} {b} {c}");
            let rows = parse(src.as_bytes()).unwrap();
            assert_eq!(rows[3].result, n);
            assert_eq!(rows[3].name, format!("row3op13ref{mask}x{u}y{v}z{w}").as_bytes());
        }
    }
    for bad in ["crt 3 0 0", "crt 0 4 0", "crt 0 0 5", "crt 0 0 $0", "crt 0 0",
                "plus 5 0 0\ncrt 0 0 $0", "plus 0 0 0\nplus 1 2 $0"] {
        assert!(parse(bad.as_bytes()).is_err(), "{bad}");
    }
}

#[test]
fn hamilton_order_conjugation_and_signed_extremes() {
    use omega64mmx_core::arithmetic_source::parse;
    let words = [0, 1, 1 << 16, 1 << 32, 1 << 48, u64::MAX,
        0x8000800080008000, 0x7fff7fff7fff7fff, 0x80007fff0001ffff];
    for x in words {
        for y in words {
            for op in ["dot", "spin", "mulq"] {
                let expected = product(x, y, op != "mulq");
                for (z, value) in expected.iter().enumerate() {
                    let src = format!("{op} {x} {y} {z}");
                    let rows = parse(src.as_bytes());
                    if op == "dot" && z != 0 {
                        assert!(rows.is_err(), "{src}");
                    } else {
                        assert_eq!(rows.unwrap()[0].result as i64 as i128, *value, "{src}");
                    }
                }
            }
        }
    }
    let src = b"plus 3 0 0\nmulq 0x100000000 0x10000 $0\nmulq 0x10000 0x100000000 $0\nspin 0x100000000 0x10000 $0";
    let rows = parse(src).unwrap();
    assert_eq!([rows[1].result, rows[2].result, rows[3].result], [1, u64::MAX, u64::MAX]);
    for bad in ["plus 0 0 0\ndot 0 0 $0", "spin 0 0 4", "mulq 0 0 4",
                "plus 4 0 0\nmulq 0 0 $0", "spin 0 0 $0"] {
        assert!(parse(bad.as_bytes()).is_err(), "{bad}");
    }
}

#[test]
fn transitions_reject_invalid_lanes_and_prioritize_misses() {
    use omega64mmx_core::arithmetic_source::parse;
    let check = |x, y, z| {
        let src = format!("step {x} {y} {z}\nhit {x} {y} {z}");
        if let Some((hit, next)) = prime(x, y, z) {
            let rows = parse(src.as_bytes()).unwrap();
            assert_eq!((rows[0].result, rows[1].result), (next, hit as u64), "{src}");
        } else {
            for line in src.lines() {
                assert!(parse(line.as_bytes()).is_err(), "{line}");
            }
        }
    };
    for i in 0..6 {
        let slot = 1u64 << (i * 10);
        let other = 1u64 << ((i + 1) % 6 * 10);
        for header in [0, 0xf000000000000000] {
            for v in [0, 1, 255, 510, 511, 512, 1023] {
                check(header + v * slot, slot, 0);
                check(header + 511 * slot, v * slot, slot);
                check(header + slot, slot, v * slot);
            }
            check(header + 511 * slot, slot, other);
            check(header + 511 * slot, 512 * slot, other);
        }
    }
    check(0, 1 << 60, 1);
    check(0, 0, 1 << 60);
    let rows = parse(b"step 1 2 1\nhit $0 1 2\nstep $0 $0 $0").unwrap();
    assert_eq!((rows[0].result, rows[1].result, rows[2].result), (2, 1, 2));
}

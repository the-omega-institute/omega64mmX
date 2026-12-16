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

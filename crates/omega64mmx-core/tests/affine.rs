// Books §38.58. The scalar lookup table supplies independent expectations
// for both evaluation orders and both coefficients of every packed lane.
use std::fmt::Write;
const TABLE: [[usize; 4]; 4] = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]];
fn axes(a: usize, x: usize) -> usize {
    [0, 2, 4]
        .into_iter()
        .map(|s| TABLE[(a >> s) & 3][(x >> s) & 3] << s)
        .sum()
}
fn star(h: usize, g: usize) -> usize {
    (axes(h >> 6, g >> 6) << 6) | (axes(h >> 6, g & 63) ^ (h & 63))
}
#[test]
fn every_ordered_product_agrees_at_all_64_inputs() {
    let map: Vec<[u8; 64]> = (0..4096)
        .map(|h| std::array::from_fn(|x| (axes(h >> 6, x) ^ (h & 63)) as u8))
        .collect();
    let mut ranks = [0; 4];
    let mut cases = 0u64;
    for (h, outer) in map.iter().enumerate() {
        assert_eq!(
            h,
            ((outer[21] ^ outer[0]) as usize) * 64 + outer[0] as usize
        );
        assert_eq!(star(1344, h), h);
        assert_eq!(star(h, 1344), h);
        let size = outer
            .iter()
            .fold(0u64, |s, &x| s | (1u64 << x))
            .count_ones();
        ranks[match size {
            64 => 0,
            16 => 1,
            4 => 2,
            1 => 3,
            _ => panic!("image {size}"),
        }] += 1;
        for (g, inner) in map.iter().enumerate() {
            let k = star(h, g);
            assert!(k < 4096);
            if g < 64 {
                assert_eq!(k, outer[g] as usize);
                assert_eq!(star(g, h), g);
            }
            for x in 0..64 {
                assert_eq!(
                    outer[inner[x] as usize], map[k][x],
                    "outer={h} inner={g} x={x} product={k}"
                );
                cases += 1;
            }
        }
    }
    assert_eq!(ranks, [1728, 1728, 576, 64]);
    assert_eq!(cases, 1 << 30);
    assert_eq!(
        [
            star(2730, 2730),
            star(2730, 4053),
            star(2730, 42),
            star(42, 2730)
        ],
        [4053, 1344, 21, 42]
    );
    println!(
        "maps={} products={} pointwise={} ranks={ranks:?} identity=1344",
        map.len(),
        cases / 64,
        cases
    );
}
// Each vector has 64 lanes. One word for the constant coefficient, one for the coefficient of w.
#[derive(Clone, Copy)]
struct Word {
    bits: u64,
    row: Option<usize>,
}
type F = [Word; 2];
impl Word {
    fn text(self) -> String {
        self.row
            .map_or_else(|| self.bits.to_string(), |i| format!("${i}"))
    }
}
#[derive(Default)]
struct Program {
    source: String,
    goal: String,
    rows: usize,
}
impl Program {
    fn emit(&mut self, op: &str, a: Word, b: Word) -> Word {
        let bits = match op {
            "xor" => a.bits ^ b.bits,
            "and" => a.bits & b.bits,
            _ => unreachable!(),
        };
        writeln!(self.source, "{op} {} {} 0", a.text(), b.text()).unwrap();
        writeln!(self.goal, "{op} {} {} 0 {bits}", a.bits, b.bits).unwrap();
        self.rows += 1;
        Word {
            bits,
            row: Some(self.rows - 1),
        }
    }
    fn product(&mut self, [a, b]: F, [c, d]: F) -> F {
        let p = self.emit("and", a, c);
        let q = self.emit("and", b, d);
        let u = self.emit("xor", a, b);
        let v = self.emit("xor", c, d);
        let r = self.emit("and", u, v);
        [self.emit("xor", p, q), self.emit("xor", p, r)]
    }
    fn add(&mut self, a: F, b: F) -> F {
        [self.emit("xor", a[0], b[0]), self.emit("xor", a[1], b[1])]
    }
    fn affine(&mut self, a: F, b: F, x: F) -> F {
        let y = self.product(a, x);
        self.add(y, b)
    }
}
fn packed(start: usize, shift: usize) -> F {
    std::array::from_fn(|bit| Word {
        bits: (0..64).fold(0u64, |v, j| {
            v | ((((start + j) >> (shift + bit)) & 1) as u64) << j
        }),
        row: None,
    })
}
fn read(bits: F, j: usize) -> usize {
    ((bits[0].bits >> j) & 1) as usize + 2 * ((bits[1].bits >> j) & 1) as usize
}
#[test]
fn all_lanes_match_the_receiver_source_and_goals() {
    let mut p = Program::default();
    let mut seen = [false; 1024];
    for base in (0..1024).step_by(64) {
        let [a2, b2, a1, b1, x] = [8, 6, 4, 2, 0].map(|shift| packed(base, shift));
        let first = p.affine(a1, b1, x);
        let next = p.affine(a2, b2, first);
        let a = p.product(a2, a1);
        let b = p.affine(a2, b2, b1);
        let direct = p.affine(a, b, x);
        let diff = p.add(next, direct);
        for lane in 0..64 {
            let i = base + lane;
            let [m, n, u, v, t] = [8, 6, 4, 2, 0].map(|shift| (i >> shift) & 3);
            assert_eq!([a2, b2, a1, b1, x].map(|f| read(f, lane)), [m, n, u, v, t]);
            let ma = TABLE[m][u];
            let mb = TABLE[m][v] ^ n;
            let y = TABLE[u][t] ^ v;
            assert_eq!(
                [first, next, a, b, direct, diff].map(|f| read(f, lane)),
                [y, TABLE[m][y] ^ n, ma, mb, TABLE[ma][t] ^ mb, 0]
            );
            assert!(!std::mem::replace(&mut seen[i], true));
        }
    }
    assert!(seen.into_iter().all(|b| b));
    println!("axis_cases=1024 batches=16 rows={} comparisons=32", p.rows);
    assert_eq!(p.source, include_str!("../../../tests/axis.o64"));
    assert_eq!(p.goal, include_str!("../../../tests/axis.goal"));
}

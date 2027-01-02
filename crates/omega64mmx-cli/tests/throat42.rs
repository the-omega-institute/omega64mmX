// Receiver-owned straight-line questions. The graph never loads an intermediate
// oracle state. Only public clocks select a bath word. Every graph is also
// checked by the pinned language's typed graph and closed observation checks.
use omega64lang_core::{
    business_graph::{check_observations, graph_views, Observation, RawNode},
    business_input::{read_inputs, NAMES},
};
use omega64mmx_core::{arithmetic_source::rust_names, throat42::*};
use std::fmt::Write;
use Wire::*;
// Instruction numbers in the frozen business_input::NAMES catalogue.
const PLUS: u64 = 22;
const MINUS: u64 = 24;
const AND: u64 = 25;
const OR: u64 = 26;
const XOR: u64 = 27;
const SHL: u64 = 28;
const SHR: u64 = 29;
const DIV: u64 = 30;
const MOD: u64 = 31;

const MASK: u64 = (1 << 42) - 1;
const ZERO: Memory = Memory {
    cells: 0,
    bath: [0; 64],
    writes: 0,
};

#[derive(Clone, Copy)]
enum Wire {
    Lit(u64),
    Row(usize),
}

#[derive(Default)]
struct Graph {
    nodes: Vec<RawNode>,
    goals: Vec<Observation>,
    notes: Vec<(usize, String)>,
}

#[derive(Clone, Copy)]
struct State {
    c: Wire,
    bath: [Wire; 64],
    w: Wire,
}

impl Graph {
    fn note(&mut self, text: String) {
        self.notes.push((self.nodes.len(), text));
    }

    fn value(&self, wire: Wire) -> u64 {
        match wire {
            Lit(n) => n,
            Row(i) => self.goals[i].out,
        }
    }

    fn emit(&mut self, op: u64, a: Wire, b: Wire) -> Wire {
        let (x, y) = (self.value(a), self.value(b));
        let out = execute(op, x, y, 0).expect("operation outside domain");
        let raw = |w| match w {
            Lit(n) => (0, n),
            Row(i) => (1, i as u64),
        };
        let (rx, ax) = raw(a);
        let (ry, ay) = raw(b);
        let row = self.nodes.len();
        self.nodes.push(RawNode {
            op,
            refs: rx + 2 * ry,
            x: ax,
            y: ay,
            z: 0,
        });
        self.goals.push(Observation {
            op,
            x,
            y,
            z: 0,
            out,
        });
        Row(row)
    }

    fn bit(&mut self, word: Wire, index: Wire) -> Wire {
        let shifted = self.emit(SHR, word, index);
        self.emit(AND, shifted, Lit(1))
    }

    fn index(&mut self, ray: Wire, phase: Wire) -> Wire {
        let first = self.emit(SHL, ray, Lit(1));
        self.emit(OR, first, phase)
    }

    fn load(&mut self, m: Memory) -> State {
        assert!(valid(&m, 0, 0, 0, 0, 0));
        State {
            c: self.emit(PLUS, Lit(m.cells), Lit(0)),
            bath: m.bath.map(|v| self.emit(PLUS, Lit(v), Lit(0))),
            w: self.emit(PLUS, Lit(m.writes), Lit(0)),
        }
    }

    fn read(&self, s: State) -> Memory {
        Memory {
            cells: self.value(s.c),
            bath: s.bath.map(|v| self.value(v)),
            writes: self.value(s.w),
        }
    }

    // The only mutable storage here is the map of logical names to prior rows.
    // public_w is the clock *before* a forward transfer, including on reversal.
    fn swap(&mut self, s: &mut State, b: u64, public_w: u64, i: Wire, r: Wire, undo: bool) {
        assert!(valid(
            &self.read(*s),
            b,
            self.value(i) / 2,
            self.value(i) % 2,
            self.value(r),
            0
        ));
        if b == 0 {
            s.w = self.emit(PLUS, s.w, Lit(0));
            return;
        }
        if undo {
            let prev = self.emit(MINUS, s.w, Lit(1));
            s.w = self.emit(AND, prev, Lit(8191));
        }
        assert_eq!(self.value(s.w), public_w);
        let p = self.emit(MOD, s.w, Lit(b));
        let j = self.emit(SHR, p, Lit(6));
        let k = self.emit(AND, p, Lit(63));
        let block = public_w % b / 64;
        assert_eq!(self.value(j), block);
        let u = &mut s.bath[block as usize];
        let c = self.bit(s.c, i);
        let incoming = self.bit(*u, k);
        let diff = self.emit(XOR, c, incoming);
        let d = self.emit(XOR, diff, r);
        let dc = self.emit(SHL, d, i);
        s.c = self.emit(XOR, s.c, dc);
        let du = self.emit(SHL, d, k);
        *u = self.emit(XOR, *u, du);
        if !undo {
            let next = self.emit(PLUS, s.w, Lit(1));
            s.w = self.emit(AND, next, Lit(8191));
        }
    }

    fn check(&self) {
        graph_views(&self.nodes).unwrap();
        check_observations(&self.nodes, &self.goals).unwrap();
    }

    fn texts(&self) -> (String, String) {
        self.check();
        let (mut src, mut goal) = (String::new(), String::new());
        let mut notes = self.notes.iter().peekable();
        for (i, (n, g)) in self.nodes.iter().zip(&self.goals).enumerate() {
            while notes.peek().is_some_and(|v| v.0 == i) {
                writeln!(src, "# {}", notes.next().unwrap().1).unwrap();
            }
            let name = NAMES[n.op as usize - 1];
            let prefix = |mask| if n.refs & mask != 0 { "$" } else { "" };
            writeln!(src, "{name} {}{} {}{} 0", prefix(1), n.x, prefix(2), n.y).unwrap();
            writeln!(goal, "{name} {} {} 0 {}", g.x, g.y, g.out).unwrap();
        }
        (src, goal)
    }
}

fn step_example() -> Graph {
    let mut g = Graph::default();
    // As in the hand calculation, omit only the 63 unmodified zero words.
    let mut s = State {
        c: g.emit(PLUS, Lit(0), Lit(0)),
        bath: [Lit(0); 64],
        w: Lit(0),
    };
    s.bath[0] = g.emit(PLUS, Lit(0), Lit(0));
    s.w = g.emit(PLUS, Lit(0), Lit(0));
    let i = g.index(Lit(20), Lit(1));
    g.swap(&mut s, 1, 0, i, Lit(1), false);
    assert_eq!(g.nodes.len(), 20);
    assert_eq!(g.read(s), transfer(ZERO, 1, 41, 1, false));
    assert_eq!(g.value(Row(15)), 1 << 41);
    g
}

fn memory_cases() -> Graph {
    let mut g = Graph::default();
    for (b, w, u) in [
        (0, 8191, 5),
        (42, 8191, u64::MAX),
        (65, 64, 0),
        (4096, 4095, u64::MAX),
    ] {
        let m = Memory {
            cells: 1,
            bath: [u; 64],
            writes: w,
        };
        for undo in [false, true] {
            g.note(format!("B={b} w={w} inverse-first={undo}, i=41 r=1"));
            let mut s = g.load(m);
            let mut oracle = m;
            for inverse in [undo, !undo] {
                let i = g.index(Lit(20), Lit(1));
                let old = (oracle.writes + 8192 - u64::from(inverse)) % 8192;
                g.swap(&mut s, b, old, i, Lit(1), inverse);
                oracle = transfer(oracle, b, 41, 1, inverse);
                assert_eq!(g.read(s), oracle);
            }
            assert_eq!(g.read(s), m);
        }
    }
    g.note("Separate count and Euclidean algorithm controls".into());
    for (op, x, y, expected) in [
        (4, 0, 0, 0),
        (4, u64::MAX, 0, 64),
        (14, 55, 34, 8),
        (14, 64, 8, 1),
    ] {
        let result = g.emit(op, Lit(x), Lit(y));
        assert_eq!(g.value(result), expected);
    }
    g
}

fn drive(
    g: &mut Graph,
    s: &mut State,
    world: &mut Wire,
    phase: u64,
    residual: u64,
    force: Option<bool>,
    connected: bool,
    undo: bool,
) -> (u64, u64) {
    let (before, e) = (g.read(*s), g.value(*world));
    assert!(valid(&before, 2, 0, phase, residual, e));
    let choice = |g: &mut Graph, c| match force {
        Some(bit) => Lit(u64::from(bit)),
        None => {
            let q = g.index(Lit(0), Lit(phase));
            g.bit(c, q)
        }
    };
    let mut a = Lit(0);
    if !undo {
        a = choice(g, s.c);
        *world = g.emit(XOR, *world, a);
    }
    let v = g.emit(XOR, Lit(phase), if connected { *world } else { Lit(0) });
    let i = g.index(Lit(0), v);
    let old = (before.writes + 8192 - u64::from(undo)) % 8192;
    g.swap(s, 2, old, i, Lit(residual), undo);
    if undo {
        a = choice(g, s.c);
        *world = g.emit(XOR, *world, a);
    }
    let actual = (g.read(*s), g.value(*world) != 0);
    assert_eq!(
        actual,
        agency(before, e == 1, 2, phase, residual, force, connected, undo)
    );
    (g.value(a), g.value(v))
}

fn agency_cases() -> Graph {
    let mut g = Graph::default();
    let start = Memory { cells: 1, ..ZERO };
    for connected in [true, false] {
        for force in [None, Some(false), Some(true)] {
            g.note(format!(
                "E=0 B=2 g=s=0 r=1 force={force:?} connected={connected}"
            ));
            let mut s = g.load(start);
            let mut e = g.emit(PLUS, Lit(0), Lit(0));
            let (a, v) = drive(&mut g, &mut s, &mut e, 0, 1, force, connected, false);
            let after = g.read(s);
            let expected = u64::from(connected && force != Some(false));
            assert_eq!((a, v), (u64::from(force != Some(false)), expected));
            assert_eq!(
                (after.cells, after.bath[0], after.writes),
                (1 + 2 * expected, expected, 1)
            );
            let q = g.index(Lit(0), Lit(1));
            let next = g.bit(s.c, q);
            assert_eq!(g.value(next), expected);
            g.note("Second natural action, inherited E, then undo both actions".into());
            let (next_a, _) = drive(&mut g, &mut s, &mut e, 1, 1, None, connected, false);
            assert_eq!(next_a, g.value(next));
            drive(&mut g, &mut s, &mut e, 1, 1, None, connected, true);
            assert_eq!(
                drive(&mut g, &mut s, &mut e, 0, 1, force, connected, true),
                (a, v)
            );
            assert_eq!((g.read(s), g.value(e)), (start, 0));
            g.note("Inverse first from the restored state".into());
            drive(&mut g, &mut s, &mut e, 0, 1, force, connected, true);
            drive(&mut g, &mut s, &mut e, 0, 1, force, connected, false);
            assert_eq!((g.read(s), g.value(e)), (start, 0));
        }
    }
    g
}

// Compute the goal independently of the compiler, its Rust and its stdout.
fn execute(op: u64, x: u64, y: u64, z: u64) -> Option<u64> {
    if z != 0 {
        return None;
    }
    Some(match op {
        4 if y == 0 => x.count_ones() as u64,
        14 if y > 0 => {
            let (mut a, mut b, mut n) = (x, y, 0);
            while b != 0 {
                (a, b, n) = (b, a % b, n + 1);
            }
            n
        }
        22 => x.wrapping_add(y),
        24 => x.wrapping_sub(y),
        25 => x & y,
        26 => x | y,
        27 => x ^ y,
        28 if y < 64 => x << y,
        29 if y < 64 => x >> y,
        30 if y != 0 => x / y,
        31 if y != 0 => x % y,
        _ => return None,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Policy {
    Lookup,
    Fifo,
    WrongXor,
    Fold,
}
use Policy::*;
const POLICIES: [Policy; 4] = [Lookup, Fifo, WrongXor, Fold];

fn world(seed: u64) -> u64 {
    (0..21).fold(0, |law, j| law | (((j ^ seed) & 3) << (2 * j)))
}

// The world's two sensors and polarity, independent of the graph's shortcut.
fn truth(law: u64, x: u64) -> u64 {
    let pair = law >> (x % 42 / 2 * 2);
    let u = x / 42 % 2;
    let v = u ^ (x % 2);
    (pair & 1) ^ if (pair ^ (pair >> 1)) & 1 == 1 { v } else { u }
}

fn bias(policy: Policy, x: u64) -> u64 {
    match policy {
        Fold => x / 42 % 2,
        WrongXor => x / 84 % 2,
        _ => 0,
    }
}

fn predict(m: Memory, policy: Policy, x: u64) -> u64 {
    let present = match policy {
        Lookup => x < m.writes && x < 42,
        Fifo => x < m.writes && x + 42 >= m.writes,
        _ => true,
    };
    if present {
        (m.cells >> (x % 42) & 1) ^ bias(policy, x)
    } else {
        0
    }
}

impl Graph {
    // All operands are below 2^13 here, so the high bit tests underflow.
    fn lt(&mut self, x: Wire, y: Wire) -> Wire {
        let diff = self.emit(MINUS, x, y);
        self.emit(SHR, diff, Lit(63))
    }

    // The predictor receives neither the law nor the bath. No references to a
    // future label can be constructed here. The clock is used only for tags.
    fn query(&mut self, c: Wire, w: Wire, policy: Policy, x: u64) -> (Wire, Wire, Wire) {
        assert!(x < 4096 && self.value(w) <= 4096);
        let key = self.emit(PLUS, Lit(x), Lit(0));
        let slot = self.emit(MOD, key, Lit(42));
        let ray = self.emit(SHR, slot, Lit(1));
        let second = self.emit(AND, slot, Lit(1));
        let i = self.index(ray, second);
        let h = match policy {
            Fold | WrongXor => {
                let group = self.emit(DIV, key, Lit(if policy == Fold { 42 } else { 84 }));
                self.emit(AND, group, Lit(1))
            }
            _ => Lit(0),
        };
        let present = match policy {
            Lookup | Fifo => {
                let seen = self.lt(key, w);
                let tagged = if policy == Lookup {
                    self.lt(key, Lit(42))
                } else {
                    let limit = self.emit(PLUS, key, Lit(42));
                    let stale = self.lt(limit, w);
                    self.emit(XOR, stale, Lit(1))
                };
                self.emit(AND, seen, tagged)
            }
            _ => Lit(1),
        };
        let bit = self.bit(c, i);
        let adjusted = self.emit(XOR, bit, h);
        let answer = self.emit(AND, present, adjusted);
        (answer, i, h)
    }

    fn lesson(&mut self, s: &mut State, law: Wire, policy: Policy, b: u64, x: u64) {
        let m = self.read(*s);
        assert!(b <= 4096 && m.writes < 4096 && self.value(law) <= MASK);
        let (a, i, h) = self.query(s.c, s.w, policy, x);
        assert_eq!(self.value(a), predict(m, policy, x));
        assert_eq!((self.value(i), self.value(h)), (x % 42, bias(policy, x)));
        // Feedback is revealed only after committing the action.
        let polarity = self.bit(law, i);
        let block = self.emit(DIV, Lit(x), Lit(42));
        let u = self.emit(AND, block, Lit(1));
        let y = self.emit(XOR, polarity, u);
        let r = self.emit(XOR, y, h);
        let label = truth(self.value(law), x);
        assert_eq!(self.value(y), label);
        if policy == Lookup && x >= 42 {
            return;
        }
        self.swap(s, b, m.writes, i, r, false);
        let expected = transfer(m, b, x % 42, label ^ bias(policy, x), false);
        assert_eq!(self.read(*s), expected);
    }
}

fn fold_case(hot: bool) -> Graph {
    let mut g = Graph::default();
    let mut m = ZERO;
    if hot {
        m.bath.fill(u64::MAX);
    }
    let mut s = g.load(m);
    let law = g.emit(PLUS, Lit(world(0)), Lit(0));
    for x in 0..if hot { 42 } else { 84 } {
        g.note(format!("Fold x={x} B=42"));
        g.lesson(&mut s, law, Fold, 42, x);
        if x == 41 {
            assert_eq!(g.value(s.c), world(0) ^ if hot { MASK } else { 0 });
            assert_eq!(g.value(s.bath[0]) & MASK, world(0));
        }
    }
    if !hot {
        assert_eq!((g.value(s.c), g.value(s.bath[0])), (0, 0));
    }
    let z = if hot { 42 } else { 84 };
    g.note(format!("Frozen query z={z}"));
    let (answer, _, _) = g.query(s.c, s.w, Fold, z);
    assert_eq!(g.value(answer), predict(g.read(s), Fold, z));
    g
}

fn fixtures() -> [(&'static str, Graph); 5] {
    [
        ("step", step_example()),
        ("memory", memory_cases()),
        ("agency", agency_cases()),
        ("fold", fold_case(false)),
        ("hot", fold_case(true)),
    ]
}

fn bound(g: &Graph, src: &str, goal: &str) -> bool {
    let Ok((nodes, goals)) = read_inputs(src.as_bytes(), goal.as_bytes(), &rust_names()) else {
        return false;
    };
    // Closed observations alone would allow two equally-valued prior rows.
    graph_views(&nodes).is_ok()
        && check_observations(&nodes, &goals).is_ok()
        && g.texts() == (src.to_string(), goal.to_string())
}

#[test]
fn reconstruct_questions_and_reject_changed_wiring() {
    for (id, g) in fixtures() {
        let path = format!(
            "{}/../../tests/observer/throat42-{id}",
            env!("CARGO_MANIFEST_DIR")
        );
        let src = std::fs::read_to_string(format!("{path}.o64")).unwrap();
        let goal = std::fs::read_to_string(format!("{path}.goal")).unwrap();
        assert!(bound(&g, &src, &goal), "{id}");
        let faults: &[(&str, &str)] = match id {
            "step" => &[
                ("mod $2", "mod $1"),
                ("shl 20 1", "shl 20 64"),
                ("mod $2 1", "mod $2 0"),
            ],
            "agency" => &[
                ("shr $0 $68", "shr $85 $68"),
                ("xor $71 $97", "xor $66 $97"),
            ],
            "memory" => &[("shr $346 $414", "shr $345 $414"), ("mod $230", "mod $226")],
            "fold" => &[
                ("xor $76 $74", "xor $83 $74"),
                ("shr $0 $72", "shr $66 $72"),
            ],
            "hot" => &[("plus 18446744073709551615", "plus 9223372036854775807")],
            _ => unreachable!(),
        };
        for &(old, new) in faults {
            let bad = src.replacen(old, new, 1);
            assert_ne!(bad, src);
            assert!(!bound(&g, &bad, &goal));
        }
        assert!(!bound(&g, &src, &goal[..goal.len() - 2]));
    }
}

#[test]
fn reject_invalid_controls_before_encoding() {
    assert!(valid(
        &Memory {
            cells: MASK,
            writes: 8191,
            ..ZERO
        },
        4096,
        20,
        1,
        1,
        1
    ));
    for (c, w, b, g, s, r, e) in [
        (1 << 42, 0, 0, 0, 0, 0, 0),
        (0, 8192, 0, 0, 0, 0, 0),
        (0, 0, 4097, 0, 0, 0, 0),
        (0, 0, 0, 21, 0, 0, 0),
        (0, 0, 0, 0, 2, 0, 0),
        (0, 0, 0, 0, 0, 2, 0),
        (0, 0, 0, 0, 0, 0, 2),
    ] {
        assert!(!valid(
            &Memory {
                cells: c,
                writes: w,
                ..ZERO
            },
            b,
            g,
            s,
            r,
            e
        ));
    }
}

#[test]
fn both_directions_all_slots_and_clock_boundaries() {
    let mut cases = 0;
    for b in [0u64, 1, 2, 41, 42, 63, 64, 65, 4095, 4096] {
        let clocks =
            std::collections::BTreeSet::from([0, b.saturating_sub(1), b, 4095, 4096, 8191]);
        for w in clocks {
            for undo in [false, true] {
                let old = (w + 8192 - u64::from(undo)) % 8192;
                let p = old.checked_rem(b).unwrap_or(0);
                let (j, k) = ((p / 64) as usize, p % 64);
                for pattern in [0, u64::MAX, 0xa55a_8613_8ed1_23b7u64] {
                    let bath = std::array::from_fn(|block| pattern.rotate_left(block as u32));
                    for i in 0..42 {
                        for cu_r in 0u64..8 {
                            let (c, u, r) = (cu_r >> 2, cu_r >> 1 & 1, cu_r & 1);
                            let mut m = Memory {
                                cells: (pattern & MASK & !(1 << i)) | (c << i),
                                bath,
                                writes: w,
                            };
                            m.bath[j] = (m.bath[j] & !(1 << k)) | (u << k);
                            let mut expected = m;
                            if b > 0 {
                                expected.cells = (m.cells & !(1 << i)) | ((u ^ r) << i);
                                expected.bath[j] = (m.bath[j] & !(1 << k)) | ((c ^ r) << k);
                                expected.writes = if undo { old } else { (w + 1) % 8192 };
                            }
                            let mut g = Graph::default();
                            let mut s = g.load(m);
                            for (inverse, want) in [(undo, expected), (!undo, m)] {
                                let slot = g.index(Lit(i / 2), Lit(i % 2));
                                let before = g.read(s);
                                g.swap(&mut s, b, old, slot, Lit(r), inverse);
                                assert_eq!(transfer(before, b, i, r, inverse), want);
                                assert_eq!(g.read(s), want);
                            }
                            g.check();
                            cases += 1;
                        }
                    }
                }
            }
        }
    }
    println!("round trips {cases}");
    assert_eq!(cases, 54 * 2 * 3 * 42 * 8);
}

// The column number is the public stream x; no hidden key tags.
// Segment boundaries pass only the preceding 66 words, not the reference.
#[derive(Default, Debug)]
struct Accounting {
    incoming: u64,
    outgoing: u64,
    flips: u64,
    positions: std::collections::BTreeSet<u64>,
}

fn weight(m: Memory) -> u64 {
    m.bath.iter().map(|n| n.count_ones() as u64).sum()
}

fn train(law: u64, policy: Policy, n: u64, b: u64, hot: u64) -> (Memory, Accounting) {
    assert!(hot <= b && b <= 4096 && n <= 4096);
    let mut m = ZERO;
    for p in 0..hot {
        m.bath[(p / 64) as usize] |= 1 << (p % 64);
    }
    let mut stats = Accounting::default();
    for start in (0..n).step_by(64) {
        let mut g = Graph::default();
        let mut s = g.load(m);
        assert_eq!(g.read(s), m);
        let world = g.emit(PLUS, Lit(law), Lit(0));
        for x in start..n.min(start + 64) {
            g.lesson(&mut s, world, policy, b, x);
            let next = g.read(s);
            if b == 0 || (policy == Lookup && x >= 42) {
                assert_eq!(next, m);
            } else {
                assert_eq!(next.writes, m.writes + 1);
                let p = m.writes % b;
                stats.positions.insert(p);
                let bit = |t: Memory| (t.bath[(p / 64) as usize] >> (p % 64)) & 1;
                let (u, out) = (bit(m), bit(next));
                let error = |t: Memory| (t.cells >> (x % 42) & 1) ^ truth(law, x) ^ bias(policy, x);
                assert_eq!((out, error(next)), (error(m), u));
                stats.incoming += u;
                stats.outgoing += out;
                stats.flips += u ^ out;
            }
            m = next;
        }
        g.check();
    }
    assert_eq!(weight(m) + stats.incoming, hot + stats.outgoing);
    assert_eq!(stats.positions.len() as u64, m.writes.min(b));
    (m, stats)
}

fn scores(law: u64, policy: Policy, m: Memory, lo: u64, hi: u64) -> (u64, u64) {
    let mut hits = (0, 0);
    for start in (lo..hi).step_by(128) {
        let mut g = Graph::default();
        let s = g.load(m);
        for x in start..hi.min(start + 128) {
            let (a, _, _) = g.query(s.c, s.w, policy, x);
            let decision = g.value(a);
            assert_eq!(decision, predict(m, policy, x));
            let y = truth(law, x);
            let alternate = y ^ bias(Fold, x) ^ bias(WrongXor, x);
            hits.0 += u64::from(decision == y);
            hits.1 += u64::from(decision == alternate);
        }
        g.check();
    }
    hits
}

fn panel(policy: Policy, n: u64, b: u64, hot: u64, lo: u64, hi: u64) -> u64 {
    (0..4)
        .map(|seed| {
            let law = world(seed);
            let (m, _) = train(law, policy, n, b, hot);
            scores(law, policy, m, lo, hi).0
        })
        .sum()
}

#[test]
fn frozen_capacity_and_matching_outgoing_streams() {
    for (n, expected) in [
        (16, [64; 4]),
        (42, [168; 4]),
        (43, [170, 170, 168, 172]),
        (64, [212, 212, 168, 256]),
        (128, [340, 340, 336, 512]),
        (256, [596, 596, 520, 1024]),
        (512, [1108, 1108, 1040, 2048]),
        (4096, [8276, 8276, 8232, 16384]),
    ] {
        let hits = POLICIES.map(|p| panel(p, n, 4096, 0, 0, n));
        println!("N={n} hits={hits:?}");
        assert_eq!(hits, expected);
    }
    for (p, expected) in
        POLICIES
            .into_iter()
            .zip([(8108, 8108), (8108, 8108), (8064, 16216), (16216, 8064)])
    {
        let (mut ones, mut hits, mut alt) = (0, 0, 0);
        for seed in 0..4 {
            let law = world(seed);
            let (m, stats) = train(law, p, 42, 42, 0);
            assert_eq!((m.writes, stats.positions.len(), m.bath[0]), (42, 42, law));
            ones += stats.outgoing;
            let (h, a) = scores(law, p, m, 42, 4096);
            hits += h;
            alt += a;
        }
        assert_eq!(ones, 84);
        assert_eq!((hits, alt), expected);
    }
}

#[test]
fn reflux_pollution_and_transfer() {
    for b in 0..=86u64 {
        assert_eq!(panel(Fold, 42, b, 0, 84, 168), 168 + 4 * b.min(42));
        let net = match b {
            0..=21 => b,
            22..=42 => 42 - b,
            _ => (b - 42).min(42),
        };
        assert_eq!(panel(Fold, 84, b, 0, 84, 168), 168 + 4 * net);
    }
    for hot in 0..=42 {
        assert_eq!(panel(Fold, 42, 42, hot, 84, 168), 336 - 8 * hot);
    }
    for (hot, expected) in [(0, [84, 84, 0, 168]), (21, [84; 4]), (42, [84, 84, 168, 0])] {
        assert_eq!(POLICIES.map(|p| panel(p, 42, 42, hot, 42, 84)), expected);
    }
    for hot in 0..=1 {
        let (m, _) = train(1, Fold, 1, 1, hot);
        assert_eq!(scores(1, Fold, m, 42, 43).0, 1 - hot);
    }
    for (n, hot) in [(42, 0), (84, 0), (42, 42)] {
        let (m, stats) = train(world(0), Fold, n, 42, hot);
        println!(
            "t={n} hot={hot} in={} out={} flips={} wt={} C={} R0={}",
            stats.incoming,
            stats.outgoing,
            stats.flips,
            weight(m),
            m.cells,
            m.bath[0]
        );
    }
}

// Same action cost, one exchange per arm. Score the next action against
// the *initial* second cell. The moving observation never supplies the goal.
#[test]
fn matched_action_effect_is_not_a_reward_claim() {
    let mut hits = [0i32; 2];
    let mut changed = 0;
    for input in 0..32 {
        let mut m = Memory {
            cells: input & 3,
            ..ZERO
        };
        let e = input >> 2 & 1;
        let r = input >> 3 & 1;
        m.bath[0] = input >> 4;
        let choices = [None, Some(false)].map(|force| {
            let mut g = Graph::default();
            let mut s = g.load(m);
            let mut env = g.emit(PLUS, Lit(e), Lit(0));
            drive(&mut g, &mut s, &mut env, 0, r, force, true, false);
            let a = g.bit(s.c, Lit(1));
            assert_eq!(g.value(s.w), 1);
            g.check();
            g.value(a)
        });
        changed += i32::from(choices[0] != choices[1]);
        for arm in 0..2 {
            hits[arm] += i32::from(choices[arm] == m.cells >> 1);
        }
    }
    println!(
        "retention hits={hits:?} changed={changed} gain={}/32",
        2 * (hits[0] - hits[1])
    );
    assert_eq!((hits, changed), ([24, 24], 8));
}

#[test]
fn chart_and_two_memory_phases() {
    // polar_word(0..64) from the locked intelligence implementation.
    let chart = [
        43, 47, 35, 39, 59, 63, 51, 55, 11, 15, 3, 7, 27, 31, 19, 23, 46, 62, 14, 30, 58, 40, 32,
        36, 44, 8, 0, 4, 12, 24, 16, 20, 28, 56, 48, 52, 60, 34, 2, 18, 50, 10, 41, 37, 45, 33, 25,
        21, 29, 17, 57, 53, 61, 49, 9, 5, 13, 1, 38, 22, 54, 6, 26, 42,
    ];
    let mut slots = 0u64;
    for (a, &word) in chart.iter().enumerate() {
        // Undo centering, then divide the remaining coordinates by the first
        // nonzero digit via the cyclic group of order three.
        let [x, y, z] = [0, 2, 4].map(|k| ((word >> k) & 3usize) ^ 2);
        let normalize = |q: usize, d: usize| if q == 0 { 0 } else { 1 + (q + 3 - d) % 3 };
        let address = if x != 0 {
            21 * (x - 1) + normalize(y, x) + 4 * normalize(z, x)
        } else if y != 0 {
            21 * (y - 1) + 16 + normalize(z, y)
        } else if z != 0 {
            21 * (z - 1) + 20
        } else {
            63
        };
        assert_eq!(address, a);
        assert_eq!(word == 42, a == 63);
    }
    for i in 0..42 {
        let word = chart[21 * (i % 2) + i / 2];
        slots |= 1 << word;
    }
    assert_eq!(slots.count_ones(), 42);
    assert_eq!(slots & (1 << 42), 0);
}

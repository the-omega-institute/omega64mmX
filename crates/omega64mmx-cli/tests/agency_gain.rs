//! Receiver-owned questions. Compute every operand and goal before replay.
//! A and B share the exact same prediction wire. Only the scoring rows differ.
use omega64lang_core::{
    business_graph::{check_observations, graph_views},
    business_input::read_inputs,
};
use omega64mmx_core::{
    agency_gain::{comparison, episode, step, utility},
    arithmetic_source::rust_names,
    throat42::Memory,
};
use std::fmt::Write;

const COLD: Memory = Memory {
    cells: 1,
    bath: [0; 64],
    writes: 0,
};
const ARMS: [Option<bool>; 3] = [None, Some(false), Some(true)];

#[derive(Clone, Copy)]
struct Word {
    value: u64,
    row: Option<usize>,
}

impl From<u64> for Word {
    fn from(value: u64) -> Self {
        Self { value, row: None }
    }
}

impl Word {
    fn operand(self) -> String {
        match self.row {
            Some(i) => format!("${i}"),
            None => self.value.to_string(),
        }
    }
}

#[derive(Default)]
struct Graph {
    source: String,
    goal: String,
    rows: usize,
}

// Only word 0 of the bath is addressed by B=2. All other words stay cold.
#[derive(Clone, Copy)]
struct State {
    cells: Word,
    bath: Word,
    clock: Word,
    world: Word,
}

impl State {
    fn read(self) -> (Memory, bool) {
        let mut m = COLD;
        m.cells = self.cells.value;
        m.bath[0] = self.bath.value;
        m.writes = self.clock.value;
        (m, self.world.value == 1)
    }
}

impl Graph {
    fn op(&mut self, name: &str, a: impl Into<Word>, b: impl Into<Word>) -> Word {
        let (a, b) = (a.into(), b.into());
        let (x, y) = (a.value, b.value);
        let value = match name {
            "plus" => x + y,
            "minus" => x.wrapping_sub(y),
            "and" => x & y,
            "xor" => x ^ y,
            "shr" => x >> y,
            "shl" => x << y,
            "mod" => x % y,
            _ => unreachable!(),
        };
        writeln!(self.source, "{name} {} {} 0", a.operand(), b.operand()).unwrap();
        writeln!(self.goal, "{name} {x} {y} 0 {value}").unwrap();
        self.rows += 1;
        Word {
            value,
            row: Some(self.rows - 1),
        }
    }

    fn bit(&mut self, x: Word, i: impl Into<Word>) -> Word {
        let shifted = self.op("shr", x, i);
        self.op("and", shifted, 1)
    }

    fn drive(
        &mut self,
        s: &mut State,
        q: u64,
        law: Word,
        force: Option<bool>,
        connected: bool,
        undo: bool,
    ) {
        let (old, e) = s.read();
        let choose = |g: &mut Self, cells| match force {
            Some(a) => Word::from(a as u64),
            None => g.bit(cells, q),
        };
        if undo {
            s.clock = self.op("minus", s.clock, 1);
        } else {
            let a = choose(self, s.cells);
            s.world = self.op("xor", s.world, a);
        }
        let v = self.op("and", s.world, connected as u64);
        let i = self.op("xor", q, v);
        let r = if q == 0 {
            self.op("and", v, law)
        } else {
            Word::from(0)
        };
        let p = self.op("mod", s.clock, 2);
        let c = self.bit(s.cells, i);
        let u = self.bit(s.bath, p);
        let difference = self.op("xor", c, u);
        let d = self.op("xor", difference, r);
        let dc = self.op("shl", d, i);
        let du = self.op("shl", d, p);
        s.cells = self.op("xor", s.cells, dc);
        s.bath = self.op("xor", s.bath, du);
        if undo {
            let a = choose(self, s.cells);
            s.world = self.op("xor", s.world, a);
        } else {
            s.clock = self.op("plus", s.clock, 1);
        }
        assert_eq!(
            s.read(),
            step(old, e, 2, q, law.value == 1, force, connected, undo)
        );
    }

    fn trial(
        &mut self,
        start: State,
        law: Word,
        force: Option<bool>,
        connected: bool,
    ) -> [Word; 2] {
        let mut s = start;
        self.drive(&mut s, 0, law, force, connected, false);
        self.drive(&mut s, 1, law, force, connected, false);
        let query = self.op("mod", 84, 42);
        let answer = self.bit(s.cells, query);
        assert_eq!(
            answer.value,
            episode(law.value == 1, force, connected) as u64
        );
        let hits = [false, true].map(|perturbed| {
            let target = self.op("xor", law, perturbed as u64);
            let miss = self.op("xor", answer, target);
            let hit = self.op("xor", miss, 1);
            assert_eq!(
                2 * hit.value as i32 - 1,
                utility(law.value == 1, force, connected, perturbed)
            );
            hit
        });
        self.drive(&mut s, 1, law, force, connected, true);
        self.drive(&mut s, 0, law, force, connected, true);
        assert_eq!(s.read(), start.read());
        hits
    }

    fn accepts(&self, source: &str, goal: &str) -> bool {
        let Ok((nodes, goals)) = read_inputs(source.as_bytes(), goal.as_bytes(), &rust_names())
        else {
            return false;
        };
        graph_views(&nodes).is_ok()
            && check_observations(&nodes, &goals).is_ok()
            && source == self.source
            && goal == self.goal
    }
}

fn question(connected: bool) -> Graph {
    let mut g = Graph::default();
    let start = State {
        cells: g.op("plus", 1, 0),
        bath: g.op("plus", 0, 0),
        clock: g.op("plus", 0, 0),
        world: g.op("plus", 0, 0),
    };
    let laws = [g.op("plus", 0, 0), g.op("plus", 1, 0)];
    let hits = ARMS.map(|force| laws.map(|law| g.trial(start, law, force, connected)));
    for regime in 0..2 {
        let scores = hits.map(|pair| {
            let h = g.op("plus", pair[0][regime], pair[1][regime]);
            let twice = g.op("shl", h, 1);
            // Signed score in two's complement. Its mathematical range is [-2,2].
            g.op("minus", twice, 2)
        });
        let [a, b, c] = scores.map(|s| s.value as i64);
        let (x, y, z) = comparison(connected, regime == 1);
        assert_eq!([a, b, c], [x as i64, y as i64, z as i64]);
        for fixed in &scores[1..] {
            let gain = g.op("minus", scores[0], *fixed);
            assert_eq!(
                gain.value as i64,
                if !connected {
                    0
                } else if regime == 0 {
                    2
                } else {
                    -2
                }
            );
        }
    }
    assert!(g.accepts(&g.source, &g.goal));
    g
}

#[test]
fn receiver_reconstructs_both_graphs_and_rejects_substitutions() {
    let mut lines = 0;
    for (connected, source, goal) in [
        (
            true,
            include_str!("../../../tests/observer/agency-gain-live.o64"),
            include_str!("../../../tests/observer/agency-gain-live.goal"),
        ),
        (
            false,
            include_str!("../../../tests/observer/agency-gain-cut.o64"),
            include_str!("../../../tests/observer/agency-gain-cut.goal"),
        ),
    ] {
        let graph = question(connected);
        assert!(graph.accepts(source, goal));
        lines += source.lines().count() + goal.lines().count();
        // Same resolved words: replace E with the clock, or give the action
        // direct access to law_1 instead of reading the initial memory.
        for (from, to) in [("xor $3 $7 0", "xor $2 $7 0"), ("shr $0 0 0", "shr $5 0 0")] {
            let changed = source.replacen(from, to, 1);
            let (nodes, goals) =
                read_inputs(changed.as_bytes(), goal.as_bytes(), &rust_names()).unwrap();
            check_observations(&nodes, &goals).unwrap();
            assert!(!graph.accepts(&changed, goal));
        }
        assert!(!graph.accepts(source, &goal.replacen("plus 1 0 0 1", "plus 1 0 0 0", 1)));
        println!(
            "connected={connected} rows={} keyed references={}",
            graph.rows,
            source.matches('$').count()
        );
    }
    assert!(lines <= 2500);
}

#[test]
fn paired_held_out_scores() {
    let mut report =
        String::from("key 84 | regime link arm | law_0 law_1 | hits score | actions writes\n");
    for (perturbed, connected, expected) in [
        (false, true, (2, 0, 0)),
        (false, false, (0, 0, 0)),
        (true, true, (-2, 0, 0)),
        (true, false, (0, 0, 0)),
    ] {
        let regime = if perturbed { "B" } else { "A" };
        let link = if connected { "live" } else { "cut" };
        assert_eq!(comparison(connected, perturbed), expected);
        let mut scores = [0; 3];
        for (index, force) in ARMS.into_iter().enumerate() {
            let answers = [false, true].map(|law| episode(law, force, connected));
            let hits = u32::from(answers[0] == perturbed) + u32::from(answers[1] != perturbed);
            scores[index] = 2 * hits as i32 - 2;
            let name = ["natural", "do(0)", "do(1)"][index];
            writeln!(
                report,
                "{regime} {link:4} {name:7} | {} {} | {hits}/2 {:+} | 2 2",
                answers[0] as u8, answers[1] as u8, scores[index]
            )
            .unwrap();
        }
        assert_eq!((scores[0], scores[1], scores[2]), expected);
        writeln!(
            report,
            "natural minus do(0), do(1) = {:+}, {:+}",
            scores[0] - scores[1],
            scores[0] - scores[2]
        )
        .unwrap();
    }
    print!("{report}");
}

#[test]
fn only_the_probe_distinguishes_laws_and_the_second_action_uses_it() {
    for connected in [true, false] {
        let probe = |law, force| step(COLD, false, 2, 0, law, force, connected, false);
        assert_eq!(probe(false, Some(false)), probe(true, Some(false)));
        for law in [false, true] {
            let (first, e) = probe(law, None);
            assert!(e);
            let response = u64::from(connected && law);
            assert_eq!(
                (first.cells >> 1, first.bath[0], first.writes),
                (response, if connected { response } else { 1 }, 1)
            );
            let (last, f) = step(first, e, 2, 1, law, None, connected, false);
            assert_eq!((u64::from(e ^ f), last.writes), (response, 2));
            assert_eq!(last.cells & 1, response);
        }
        // Even the two nonconstant, precommitted action sequences fail to
        // distinguish the laws at the specified final readout.
        for a in [false, true] {
            for b in [false, true] {
                let answers = [false, true].map(|law| {
                    let (s, e) = probe(law, Some(a));
                    let (t, _) = step(s, e, 2, 1, law, Some(b), connected, false);
                    assert_eq!(t.writes, 2);
                    t.cells & 1
                });
                assert_eq!(answers[0], answers[1]);
            }
        }
    }
}

// Independent bit replacement, without the kernel's shared XOR mask.
fn reference(
    mut s: Memory,
    mut e: bool,
    b: u64,
    q: u64,
    law: bool,
    force: Option<bool>,
    connected: bool,
    undo: bool,
) -> (Memory, bool) {
    let choose = |c: u64| force.unwrap_or(c & (1 << q) != 0);
    if !undo {
        e ^= choose(s.cells);
    }
    if b > 0 {
        let v = connected && e;
        let i = if v { q ^ 1 } else { q };
        let r = u64::from(q == 0 && v && law);
        let w = if undo {
            (s.writes + 8191) % 8192
        } else {
            s.writes
        };
        let p = w % b;
        let k = p % 64;
        let u = &mut s.bath[(p / 64) as usize];
        let incoming = (*u >> k) & 1;
        let outgoing = (s.cells >> i) & 1;
        s.cells = (s.cells & !(1 << i)) | ((incoming ^ r) << i);
        *u = (*u & !(1 << k)) | ((outgoing ^ r) << k);
        s.writes = if undo { w } else { (w + 1) % 8192 };
    }
    if undo {
        e ^= choose(s.cells);
    }
    (s, e)
}

#[test]
fn exhaust_local_bits_in_both_orders() {
    let mut counts = [0; 2];
    let bath = std::array::from_fn(|j| 0x9607_5abc_de13_f842u64.rotate_left(j as u32));
    for undo in [false, true] {
        for b in [0u64, 1, 2, 63, 64, 65, 4096] {
            for writes in [0, 1, 2, 63, 64, 4095, 4096, 8191] {
                let p = (writes + if undo { 8191 } else { 0 }) % 8192 % b.max(1);
                let j = (p / 64) as usize;
                let shift = p % 64 & !1;
                for q in 0..42 {
                    // All configurations of the addressed cell pair, adjacent
                    // bath bits, world, law, forcing and connection.
                    for bits in 0..64u64 {
                        let cells = (0x2aa_5555_aaaa & !(3 << (q & !1))) | ((bits & 3) << (q & !1));
                        let mut s = Memory {
                            cells,
                            bath,
                            writes,
                        };
                        s.bath[j] = (bath[j] & !(3 << shift)) | (((bits >> 2) & 3) << shift);
                        let e = bits & 16 != 0;
                        let law = bits & 32 != 0;
                        for force in ARMS {
                            for connected in [false, true] {
                                let (t, f) = step(s, e, b, q, law, force, connected, undo);
                                assert_eq!(
                                    (t, f),
                                    reference(s, e, b, q, law, force, connected, undo)
                                );
                                assert_eq!(step(t, f, b, q, law, force, connected, !undo), (s, e));
                                counts[undo as usize] += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(counts, [903168; 2]);
    println!(
        "full-state round trips forward→inverse={} inverse→forward={}",
        counts[0], counts[1]
    );
}

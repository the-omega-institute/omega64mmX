//! Independent straight-line requests, including action fees and all four
//! precommitted strings. A saved observation never controls a fixed action.
use omega64lang_core::{
    business_graph::{check_observations, graph_views},
    business_input::read_inputs,
};
use omega64mmx_core::{
    agency_boundary::{play, score, Trial},
    agency_gain::step,
    arithmetic_source::rust_names,
    throat42::Memory,
};
use std::{collections::BTreeMap, fmt::Write};

type Policy = Option<(bool, bool)>;
const OPEN: [Policy; 4] = [
    Some((false, false)),
    Some((false, true)),
    Some((true, false)),
    Some((true, true)),
];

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
    shared: BTreeMap<String, Word>,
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
        let mut m = Memory {
            cells: 0,
            bath: [0; 64],
            writes: 0,
        };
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
            "plus" => x.wrapping_add(y),
            "times" => x.wrapping_mul(y),
            "mod" => x % y,
            "minus" => x.wrapping_sub(y),
            "and" => x & y,
            "xor" => x ^ y,
            "shr" => x >> y,
            "shl" => x << y,
            _ => unreachable!(),
        };
        // Intern complete instructions with the same predecessor identities.
        // Fresh input wires stay distinct even for identical constants.
        let line = format!("{name} {} {} 0", a.operand(), b.operand());
        let result = Word {
            value,
            row: Some(self.rows),
        };
        if a.row.is_some() || b.row.is_some() {
            if let Some(previous) = self.shared.get(&line) {
                return *previous;
            }
            self.shared.insert(line.clone(), result);
        }
        writeln!(self.source, "{line}").unwrap();
        writeln!(self.goal, "{name} {x} {y} 0 {value}").unwrap();
        self.rows += 1;
        result
    }

    fn bit(&mut self, x: Word, i: impl Into<Word>) -> Word {
        let shifted = self.op("shr", x, i);
        self.op("and", shifted, 1)
    }

    // On the two addressed beats the old clock is already the bath index.
    // Specialize q XOR E to E for q=0, and drop the zero sensor XOR at q=1.
    fn drive(
        &mut self,
        s: &mut State,
        q: u64,
        law: Word,
        forced: Option<bool>,
        enabled: bool,
        undo: bool,
    ) -> Word {
        let (old, e) = s.read();
        let choose = |g: &mut Self, cells| match forced {
            Some(a) => Word::from(a as u64),
            None => g.bit(cells, q),
        };
        let mut action = Word::from(0);
        if !undo {
            action = choose(self, s.cells);
            s.world = self.op("xor", s.world, action);
        }
        if enabled {
            if undo {
                s.clock = self.op("minus", s.clock, 1);
            }
            let i = if q == 0 {
                s.world
            } else {
                self.op("xor", 1, s.world)
            };
            let c = self.bit(s.cells, i);
            let r = self.bit(s.bath, s.clock);
            let mut d = self.op("xor", c, r);
            if q == 0 {
                let sensor = self.op("and", s.world, law);
                d = self.op("xor", d, sensor);
            }
            let dc = self.op("shl", d, i);
            let dr = self.op("shl", d, s.clock);
            s.cells = self.op("xor", s.cells, dc);
            s.bath = self.op("xor", s.bath, dr);
            if !undo {
                s.clock = self.op("plus", s.clock, 1);
            }
        }
        if undo {
            action = choose(self, s.cells);
            s.world = self.op("xor", s.world, action);
        }
        assert_eq!(
            s.read(),
            step(
                old,
                e,
                if enabled { 2 } else { 0 },
                q,
                law.value == 1,
                forced,
                true,
                undo
            )
        );
        action
    }

    fn inputs(&mut self, bath: u64) -> (State, [Word; 2]) {
        let start = State {
            cells: self.op("plus", 1, 0),
            bath: self.op("plus", bath, 0),
            clock: self.op("plus", 0, 0),
            world: self.op("plus", 0, 0),
        };
        let laws = [self.op("plus", 0, 0), self.op("plus", 1, 0)];
        (start, laws)
    }

    fn pair(
        &mut self,
        fixed: Policy,
        enabled: bool,
        (start, laws): (State, [Word; 2]),
    ) -> [Run; 2] {
        let bath = start.bath.value;
        let key = self.op("mod", 84, 42);
        laws.map(|law| {
            let mut s = start;
            let a = fixed.map(|p| p.0);
            let b = fixed.map(|p| p.1);
            let first = self.drive(&mut s, 0, law, a, enabled, false);
            let saved = self.bit(s.cells, 1);
            let second = self.drive(&mut s, 1, law, b, enabled, false);
            let frozen = self.bit(s.cells, key);
            let bit = |w: Word| w.value == 1;
            assert_eq!(
                Trial {
                    first: bit(first),
                    second: bit(second),
                    saved: bit(saved),
                    frozen: bit(frozen)
                },
                play(bit(law), fixed, enabled, bath)
            );
            self.drive(&mut s, 1, law, b, enabled, true);
            self.drive(&mut s, 0, law, a, enabled, true);
            assert_eq!(s.read(), start.read());
            Run {
                law,
                frozen,
                saved,
                charges: self.op("plus", first, second),
            }
        })
    }

    fn ledger(&mut self, runs: [Run; 2], bypass: bool, x: u64, y: u64) -> Ledger {
        let hits = runs.map(|r| {
            let answer = if bypass { r.saved } else { r.frozen };
            let miss = self.op("xor", answer, r.law);
            self.op("xor", miss, 1)
        });
        let mut weighted = |a, b| {
            let l = self.op("times", x, a);
            let h = self.op("times", y, b);
            self.op("plus", l, h)
        };
        let total = weighted(hits[0], hits[1]);
        let charges = weighted(runs[0].charges, runs[1].charges);
        let twice = self.op("shl", total, 1);
        let points = self.op("minus", twice, x + y);
        Ledger { points, charges }
    }

    fn paid(&mut self, l: Ledger, unit: u64, fee: u64) -> Word {
        let gross = self.op("times", l.points, unit);
        let cost = self.op("times", l.charges, fee);
        self.op("minus", gross, cost)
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

#[derive(Clone, Copy)]
struct Run {
    law: Word,
    frozen: Word,
    saved: Word,
    charges: Word,
}

#[derive(Clone, Copy)]
struct Ledger {
    points: Word,
    charges: Word,
}

fn cold() -> Graph {
    let mut g = Graph::default();
    let inputs = g.inputs(0);
    let closed = g.pair(None, true, inputs);
    let fixed = OPEN.map(|p| g.pair(p, true, inputs));
    let natural = g.ledger(closed, false, 1, 1);
    let arms = fixed.map(|pair| g.ledger(pair, false, 1, 1));
    let bypass = g.ledger(fixed[2], true, 1, 1);
    for (arm, expected) in arms.into_iter().zip([2; 4]).chain([(bypass, 0)]) {
        let gain = g.op("minus", natural.points, arm.points);
        assert_eq!(gain.value, expected);
        println!("cold free gap row {} = {}", gain.row.unwrap(), gain.value);
    }
    for (unit, fee, expected) in [(1, 1, -1), (3, 1, 3), (3, 2, 0), (3, 3, -3)] {
        let net = g.paid(natural, unit, fee);
        let free = g.op("times", arms[0].points, unit);
        let gap = g.op("minus", net, free);
        assert_eq!(gap.value as i64, expected);
        let saved = g.paid(bypass, unit, fee);
        let delta = g.op("minus", net, saved);
        assert_eq!(delta.value as i64, -(fee as i64));
        println!(
            "unit={unit} c={fee} gap row {} = {expected}, vs saved row {} = -{fee}",
            gap.row.unwrap(),
            delta.row.unwrap()
        );
    }
    for (x, expected) in [(3, 1), (4, 0), (5, -1)] {
        let l = g.ledger(closed, false, x, 1);
        let base = g.ledger(fixed[0], false, x, 1);
        let net = g.paid(l, 3, 1);
        let majority = g.op("times", base.points, 3);
        let gain = g.op("minus", net, majority);
        assert_eq!(gain.value as i64, expected);
        println!(
            "prior={x}:1 unit=3 c=1 gap row {} = {expected}",
            gain.row.unwrap()
        );
    }
    g
}

fn bath() -> Graph {
    let mut g = Graph::default();
    for (enabled, bits, frozen, saved) in [(true, 1, -2, -2), (true, 3, 0, -2), (false, 0, 0, 0)] {
        let inputs = g.inputs(bits);
        let runs = g.pair(None, enabled, inputs);
        if bits == 3 {
            let fixed = g.pair(OPEN[2], enabled, inputs);
            let l = g.ledger(fixed, true, 1, 1);
            assert_eq!(l.points.value as i64, -2);
            assert_eq!(l.charges.value, 2);
            println!(
                "full bath fixed 10 saved score row {} = -2",
                l.points.row.unwrap()
            );
        }
        for (bypass, expected) in [(false, frozen), (true, saved)] {
            let l = g.ledger(runs, bypass, 1, 1);
            assert_eq!(l.points.value as i64, expected);
            assert_eq!(l.charges.value, if enabled { 3 } else { 2 });
            println!(
                "enabled={enabled} bath={bits} saved={bypass} score row {} = {expected}",
                l.points.row.unwrap()
            );
        }
    }
    g
}

#[test]
fn reconstruct_and_reject_equal_value_rewiring() {
    let mut lines = 0;
    for (graph, source, goal) in [
        (
            cold(),
            include_str!("../../../tests/observer/agency-boundary-cold.o64"),
            include_str!("../../../tests/observer/agency-boundary-cold.goal"),
        ),
        (
            bath(),
            include_str!("../../../tests/observer/agency-boundary-bath.o64"),
            include_str!("../../../tests/observer/agency-boundary-bath.goal"),
        ),
    ] {
        assert!(graph.accepts(source, goal));
        lines += source.lines().count() + goal.lines().count();
        // Give the policy direct access to law_1, or replace the world by
        // the clock. Both errors survive a resolved-value-only comparison.
        for (from, to) in [("shr $0 0 0", "shr $5 0 0"), ("xor $3 $8 0", "xor $2 $8 0")] {
            let altered = source.replacen(from, to, 1);
            let (nodes, goals) =
                read_inputs(altered.as_bytes(), goal.as_bytes(), &rust_names()).unwrap();
            check_observations(&nodes, &goals).unwrap();
            assert!(!graph.accepts(&altered, goal));
        }
        assert!(!graph.accepts(source, &goal.replacen("plus 1 0 0 1", "plus 1 0 0 0", 1)));
        println!(
            "{} instructions, {} references",
            graph.rows,
            source.matches('$').count()
        );
    }
    assert!(lines <= 2000);
}

#[test]
fn only_enlarging_the_readout_rescues_fixed_10() {
    for law in [false, true] {
        let closed = play(law, None, true, 0);
        assert_eq!(
            closed,
            Trial {
                first: true,
                second: law,
                saved: law,
                frozen: law
            }
        );
        for (arm, answer) in OPEN.into_iter().zip([false, false, false, true]) {
            let (a, b) = arm.unwrap();
            assert_eq!(
                play(law, arm, true, 0),
                Trial {
                    first: a,
                    second: b,
                    saved: a && law,
                    frozen: answer
                }
            );
        }
    }
    let free = |p, bypass| score(p, bypass, true, 0, (1, 1), 1, 0);
    assert_eq!(free(None, false), 2);
    assert_eq!(OPEN.map(|p| free(p, false)), [0; 4]);
    assert_eq!(OPEN.map(|p| free(p, true)), [0, 0, 2, 2]);
}

#[test]
fn tariff_and_prior_boundaries() {
    let mut cases = 0;
    for x in [0, 1, 2, 3, 4, 5, 7, u16::MAX] {
        for y in [0, 1, 2, 3, 4, 5, 7, u16::MAX] {
            for unit in [1, 2, 3, 5, u16::MAX] {
                for fee in [0, 1, 2, 3, 4, u16::MAX] {
                    let total = |p, save, c| score(p, save, true, 0, (x, y), unit, c);
                    let closed = total(None, false, fee);
                    let best = OPEN.map(|p| total(p, false, 0)).into_iter().max().unwrap();
                    let (x, y, u, c) = (x as i64, y as i64, unit as i64, fee as i64);
                    let w = x + y;
                    let zero = u * (x - y);
                    let paid = OPEN.map(|p| total(p, false, fee));
                    assert_eq!(paid, [zero, zero - c * w, zero - c * w, -zero - 2 * c * w]);
                    assert_eq!(best, zero.abs());
                    assert_eq!(closed - best, 2 * u * x.min(y) - c * (x + 2 * y));
                    assert_eq!(closed - total(OPEN[2], true, fee), -c * y);
                    assert_eq!(closed > best, 2 * u * x.min(y) > c * (x + 2 * y));
                    if u == 1 && c > 0 && w > 0 {
                        assert!(closed < best);
                    }
                    cases += 1;
                }
            }
        }
    }
    println!("{cases} weighted cold cases including zero and maximum weights");
}

#[test]
fn damaged_slots_and_absent_bath_are_distinct() {
    let mut cases = 0;
    for (enabled, bath, answers, probe) in [
        (true, 0, [false, true], [false, true]),
        (true, 1, [true, false], [true, false]),
        (true, 2, [true, true], [false, true]),
        (true, 3, [true, true], [true, false]),
        (true, u64::MAX, [true, true], [true, false]),
        (false, 0, [true, true], [false, false]),
        (false, u64::MAX, [true, true], [false, false]),
    ] {
        let pair = [false, true].map(|law| play(law, None, enabled, bath));
        assert_eq!(pair.map(|r| r.saved), probe);
        assert_eq!(pair.map(|r| r.second), probe);
        assert_eq!(pair.map(|r| r.frozen), answers);
        for weights in [(1, 1), (1, 4), (5, 1), (0, 3), (u16::MAX, u16::MAX)] {
            let (x, y) = (i64::from(weights.0), i64::from(weights.1));
            for fee in [0, 1, 3, u16::MAX] {
                let actual = |p, bypass| score(p, bypass, enabled, bath, weights, 1, fee);
                let c = i64::from(fee);
                let votes = |[l, h]: [bool; 2]| (if l { -x } else { x }) + (if h { y } else { -y });
                let count = x + y + x * i64::from(probe[0]) + y * i64::from(probe[1]);
                assert_eq!(actual(None, false), votes(answers) - c * count);
                assert_eq!(actual(OPEN[2], true), votes(probe) - c * (x + y));
                let mixed = [0, 1].map(|r| score(None, false, true, r, weights, 1, fee));
                assert_eq!(mixed[0] + mixed[1], -3 * c * (x + y));
                cases += 1;
            }
        }
    }
    println!("{cases} bath/weight/fee cases");
}

#[test]
fn paired_full_state_in_both_orders() {
    let mut counts = [0; 2];
    for undo in [false, true] {
        for fixed in OPEN.into_iter().chain([None]) {
            for budget in [0, 1, 2, 63, 64, 65, 4096] {
                for writes in [0, 1, 63, 64, 4095, 8190, 8191] {
                    for bits in 0..16 {
                        let s = Memory {
                            cells: 0xacca_befa_0123_4560 | (bits & 3),
                            bath: std::array::from_fn(|i| {
                                (0x9723_3456_892a_bcdeu64 ^ bits).rotate_left(i as u32)
                            }),
                            writes,
                        };
                        let initial = (s, bits & 4 != 0);
                        let move_at = |(m, e), q, reverse| {
                            step(
                                m,
                                e,
                                budget,
                                q,
                                bits & 8 != 0,
                                fixed.map(|p| if q == 0 { p.0 } else { p.1 }),
                                true,
                                reverse,
                            )
                        };
                        let q = u64::from(undo);
                        let t = move_at(initial, q, undo);
                        let u = move_at(t, q ^ 1, undo);
                        let v = move_at(u, q ^ 1, !undo);
                        assert_eq!(v, t);
                        assert_eq!(move_at(v, q, !undo), initial);
                        counts[undo as usize] += 1;
                    }
                }
            }
        }
    }
    assert_eq!(counts, [3920; 2]);
    println!("two-beat full-state round trips {counts:?}");
}

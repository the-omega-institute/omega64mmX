//! Same world, two decisions. None reads the current table at each beat.
//! Some((a,b)) commits to both beats before the law is drawn. Only the
//! enlarged readout may retain C[1] across the second exchange.
use crate::agency_gain::step;
#[cfg(verus_keep_ghost)]
use crate::agency_gain::{permutation, transition};
use crate::throat42::{action, Memory};
#[cfg(verus_keep_ghost)]
use crate::throat42::{bit, delta};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Trial {
    pub first: bool,
    pub second: bool,
    pub saved: bool,
    pub frozen: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    // Compose the actual step contract in either order. World, clock, all
    // cells and all 64 bath words must be restored, even at clock wrap.
    pub proof fn restore_pair(s: Memory, e: bool, t: Memory, f: bool,
        u: Memory, g: bool, v: Memory, h: bool, z: Memory, k: bool,
        b: u64, law: bool, a0: Option<bool>, a1: Option<bool>, undo: bool)
        requires s.writes < 8192, t.writes < 8192, b <= 4096,
            transition(s,e,t,f,b,undo as u64,law,if undo {a1} else {a0},true,undo),
            transition(t,f,u,g,b,(!undo) as u64,law,if undo {a0} else {a1},true,undo),
            transition(u,g,v,h,b,(!undo) as u64,law,if undo {a0} else {a1},true,!undo),
            transition(v,h,z,k,b,undo as u64,law,if undo {a1} else {a0},true,!undo),
        ensures (v,h) == (t,f), (z,k) == (s,e),
    {
        permutation(t,f,u,g,v,h,b,(!undo) as u64,law,if undo {a0} else {a1},true,undo);
        permutation(s,e,t,f,z,k,b,undo as u64,law,if undo {a1} else {a0},true,undo);
    }

    pub open spec fn outcome(law: bool, fixed: Option<(bool,bool)>, enabled: bool, bath: u64) -> Trial {
        let r = bit(bath,0) == 1;
        let t = bit(bath,1) == 1;
        let a = fixed.is_none() || fixed.unwrap().0;
        let saved = enabled && a && (law ^ r);
        let b = if fixed.is_some() { fixed.unwrap().1 } else { saved };
        Trial { first: a, second: b, saved,
            frozen: !enabled || (if a ^ b { t } else { a || r }) }
    }
}

/// The first two bath slots can have arbitrary contents. With the bath
/// disabled both world updates still run, and there are no memory writes.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == outcome(law,fixed,enabled,bath),
))]
pub fn play(law: bool, fixed: Option<(bool, bool)>, enabled: bool, bath: u64) -> Trial {
    let mut start = Memory {
        cells: 1,
        bath: [0; 64],
        writes: 0,
    };
    start.bath[0] = bath;
    let budget = if enabled { 2 } else { 0 };
    let (a, b) = match fixed {
        Some((x, y)) => (Some(x), Some(y)),
        None => (None, None),
    };
    let first = action(start.cells, 0, a);
    let (mid, e) = step(start, false, budget, 0, law, a, true, false);
    let saved = action(mid.cells, 1, None);
    let second = action(mid.cells, 1, b);
    let (end, _f) = step(mid, e, budget, 1, law, b, true, false);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bit(1,0) == 1u64 && bit(1,1) == 0u64
            && 0u64 ^ 1u64 == 1u64 && 0u64 ^ 0u64 == 0u64
            && 1u64 ^ 1u64 == 0u64 && 1u64 ^ 0u64 == 1u64) by(bit_vector);
        assert(first == e && _f == (first ^ second));
        if enabled {
            let i = e as u64;
            let r = (e && law) as u64;
            let d = delta(1,bath,i,0,r);
            assert(mid.cells == 1u64 ^ (d << i) && mid.bath[0] == bath ^ (d << 0));
            assert((bit(1u64 ^ (d << i),1) == 1u64)
                    == (i == 1u64 && ((r == 1u64) ^ (bit(bath,0) == 1u64)))
                && (bit(1u64 ^ (d << i),0) == 1u64) == (i == 1u64 || bit(bath,0) == 1u64)
                && bit(bath ^ (d << 0),1) == bit(bath,1)) by(bit_vector)
                requires i <= 1u64, r <= i, d == delta(1,bath,i,0,r);
            let j = 1u64 ^ (_f as u64);
            let c = mid.cells;
            let y = mid.bath[0];
            assert(mid.writes == 1 && end.writes == 2);
            assert(end.cells == c ^ (delta(c,y,j,1,0) << j));
            assert(bit(c ^ (delta(c,y,j,1,0) << j),0) ==
                (if j == 0 { bit(y,1) } else { bit(c,0) })) by(bit_vector) requires j <= 1u64;
        }
    }
    Trial {
        first,
        second,
        saved,
        frozen: action(end.cells, 84 % 42, None),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn credit(t: Trial, law: bool, bypass: bool, w: int) -> int {
        if law == (if bypass { t.saved } else { t.frozen }) { w } else { -w }
    }

    pub open spec fn probes(t: Trial, w: int) -> int {
        (if t.first { w } else { 0 }) + (if t.second { w } else { 0 })
    }

    pub open spec fn net(fixed: Option<(bool,bool)>, bypass: bool, enabled: bool, bath: u64,
        x: int, y: int, unit: int, fee: int) -> int {
        let l = outcome(false,fixed,enabled,bath);
        let h = outcome(true,fixed,enabled,bath);
        unit * (credit(l,false,bypass,x) + credit(h,true,bypass,y))
            - fee * (probes(l,x) + probes(h,y))
    }

    // A fixed final readout predicts one only for 11. Fixed 10 can instead
    // spend one extra bit of storage and use its own probe on both laws.
    pub proof fn cold(a: bool, b: bool, x: int, y: int, unit: int, fee: int)
        ensures
            net(None,false,true,0,x,y,unit,fee) == unit*(x+y) - fee*(x+2*y),
            net(Some((a,b)),false,true,0,x,y,unit,fee) ==
                unit*(if a && b {y-x} else {x-y})
                    - fee*((if a {x+y} else {0}) + (if b {x+y} else {0})),
            net(Some((true,false)),true,true,0,x,y,unit,fee) == unit*(x+y) - fee*(x+y),
            net(None,false,true,0,1,1,1,0) == 2,
            net(Some((a,b)),false,true,0,1,1,1,0) == 0,
            net(None,false,true,0,1,1,1,0) > net(Some((a,b)),false,true,0,1,1,1,0),
            net(None,false,true,0,x,y,unit,fee) + fee*y
                == net(Some((true,false)),true,true,0,x,y,unit,fee),
    {
        assert(bit(0,0) == 0u64 && bit(0,1) == 0u64) by(bit_vector);
        assert(fee*(x+2*y) == fee*(x+y) + fee*y) by(nonlinear_arith);
    }

    // Compare with the better constant, granted free even when it is 11.
    // An integer unit lets a fee represent an exact fraction of a hit.
    pub proof fn boundary(a: bool, b: bool, x: int, y: int, unit: int, fee: int)
        requires x >= 0, y >= 0, unit > 0, fee >= 0,
        ensures ({
            let best = unit*(if x >= y {x-y} else {y-x});
            let gain = net(None,false,true,0,x,y,unit,fee) - best;
            let benefit = unit*(2*(if x >= y {y} else {x}));
            let cost = fee*(x+2*y);
            &&& best == net(Some((x<y,x<y)),false,true,0,x,y,unit,0)
            &&& best >= net(Some((a,b)),false,true,0,x,y,unit,fee)
            &&& gain == benefit - cost
            &&& (gain > 0 <==> benefit > cost)
            &&& (gain == 0 <==> benefit == cost)
            &&& (gain < 0 <==> benefit < cost)
        }),
    {
        cold(a,b,x,y,unit,fee);
        cold(x<y,x<y,x,y,unit,0);
        let n = (if a {x+y} else {0}) + (if b {x+y} else {0});
        assert(fee*n >= 0) by(nonlinear_arith) requires fee >= 0, n >= 0;
        if x >= y {
            assert(unit*(x-y) >= unit*(y-x) && unit*(x+y) - unit*(x-y) == unit*(2*y))
                by(nonlinear_arith) requires x >= y, unit > 0;
        } else {
            assert(unit*(y-x) >= unit*(x-y) && unit*(x+y) - unit*(y-x) == unit*(2*x))
                by(nonlinear_arith) requires y > x, unit > 0;
        }
    }

    // Dirty first slot inverts the probe. Dirty second slot forces the
    // frozen answer high even when the routing would have cleared it.
    pub proof fn pollution(bath: u64, x: int, y: int, unit: int, fee: int)
        ensures
            net(None,false,false,bath,x,y,unit,fee) == unit*(y-x) - fee*(x+y),
            net(None,false,true,bath,x,y,unit,fee) ==
                unit*(if bit(bath,1) == 1 {y-x} else if bit(bath,0) == 1 { -x-y } else { x+y })
                - fee*(if bit(bath,0) == 1 {2*x+y} else {x+2*y}),
            net(Some((true,false)),true,true,bath,x,y,unit,fee) ==
                unit*(if bit(bath,0) == 1 { -x-y } else { x+y }) - fee*(x+y),
            net(None,false,true,1,1,1,1,0) == -2,
            net(None,false,true,3,1,1,1,0) == 0,
            net(Some((true,false)),true,true,3,1,1,1,0) == -2,
            net(None,false,true,0,x,y,unit,fee) + net(None,false,true,1,x,y,unit,fee)
                == -(fee*(3*(x+y))),
    {
        assert(bit(0,0) == 0u64 && bit(0,1) == 0u64 && bit(1,0) == 1u64
            && bit(1,1) == 0u64 && bit(3,0) == 1u64 && bit(3,1) == 1u64) by(bit_vector);
        assert(unit*(x+y) + unit*(-x-y) == 0
            && fee*(x+2*y)+fee*(2*x+y) == fee*(3*(x+y))) by(nonlinear_arith);
    }

    // Unit 3 expresses thirds of a point. Keep the original +/-1 tariff
    // as a separate check: its first positive integer fee already loses.
    pub proof fn examples()
        ensures
            net(None,false,true,0,1,1,1,1) == -1,
            net(None,false,true,0,1,1,3,1) == 3,
            net(None,false,true,0,1,1,3,2) == 0,
            net(None,false,true,0,1,1,3,3) == -3,
            net(None,false,true,0,4,1,3,1) == net(Some((false,false)),false,true,0,4,1,3,0),
            net(None,false,true,0,5,1,3,1) < net(Some((false,false)),false,true,0,5,1,3,0),
    {
        assert(bit(0,0) == 0u64 && bit(0,1) == 0u64) by(bit_vector);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == credit(t,law,bypass,w as int), r.1 == probes(t,w as int),
        -65535 <= r.0 <= 65535, 0 <= r.1 <= 131070,
))]
fn tally(t: Trial, law: bool, bypass: bool, w: u16) -> (i64, i64) {
    let weight = w as i64;
    let answer = if bypass { t.saved } else { t.frozen };
    let a = if t.first { weight } else { 0 };
    let b = if t.second { weight } else { 0 };
    (if answer == law { weight } else { -weight }, a + b)
}

/// Weights are multiplicities, so both rewards and fees are weighted.
/// The same fee applies to each action 1, including the second action.
#[cfg_attr(verus_keep_ghost, verus_spec(s =>
    ensures s == net(fixed,bypass,enabled,bath,weights.0 as int,weights.1 as int,
        unit as int,fee as int),
))]
pub fn score(
    fixed: Option<(bool, bool)>,
    bypass: bool,
    enabled: bool,
    bath: u64,
    weights: (u16, u16),
    unit: u16,
    fee: u16,
) -> i64 {
    let l = tally(play(false, fixed, enabled, bath), false, bypass, weights.0);
    let h = tally(play(true, fixed, enabled, bath), true, bypass, weights.1);
    let credit = l.0 + h.0;
    let charges = l.1 + h.1;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(-10000000000 <= unit*credit <= 10000000000) by(nonlinear_arith)
            requires unit <= 65535, -131070 <= credit <= 131070;
        assert(0 <= fee*charges <= 20000000000) by(nonlinear_arith)
            requires fee <= 65535, 0 <= charges <= 262140;
    }
    unit as i64 * credit - fee as i64 * charges
}

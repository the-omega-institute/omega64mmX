//! Two equally likely continuations. A probe at key 0 exposes the hidden bit
//! only through the post-action world. Key 1 routes a second cold exchange.
//! The observer answers the new key 84 from the frozen table (84 mod 42 = 0).
use crate::throat42::{action, transfer, Memory};
#[cfg(verus_keep_ghost)]
use crate::throat42::{bit, delta, moved, prev};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn transition(s: Memory, e: bool, t: Memory, f: bool, b: u64, q: u64,
        law: bool, force: Option<bool>, connected: bool, undo: bool) -> bool {
        let old = if undo { t } else { s };
        let v = connected && (if undo { e } else { f });
        &&& f == e ^ force.unwrap_or(bit(old.cells,q) == 1)
        &&& moved(s,t,b,q ^ (v as u64), (q == 0 && v && law) as u64,undo)
    }

    // throat42::transfer exposes its full update relation, but its internal
    // exchange lemma is private. Only the unchanged XOR mask is needed here.
    proof fn unchanged_mask(x: u64, y: u64, i: u64, k: u64, r: u64)
        requires i < 42, k < 64, r <= 1,
        ensures ({
            let d = delta(x,y,i,k,r);
            delta(x ^ (d << i), y ^ (d << k), i,k,r) == d
        }),
    {
        assert(delta(x ^ (delta(x,y,i,k,r) << i), y ^ (delta(x,y,i,k,r) << k), i,k,r)
            == delta(x,y,i,k,r)) by(bit_vector)
            requires i < 42u64, k < 64u64, r <= 1u64;
    }

    proof fn cancel(x: u64, y: u64)
        ensures (x ^ y) ^ y == x,
    { assert((x ^ y) ^ y == x) by(bit_vector); }

    // Quantify over both orders, including a wrapped clock and a disabled bath.
    pub proof fn permutation(s: Memory, e: bool, t: Memory, f: bool, back: Memory, g: bool,
        b: u64, q: u64, law: bool, force: Option<bool>, connected: bool, undo: bool)
        requires s.writes < 8192, b <= 4096, q < 42,
            transition(s,e,t,f,b,q,law,force,connected,undo),
            transition(t,f,back,g,b,q,law,force,connected,!undo),
        ensures (back,g) == (s,e),
    {
        if undo { assert(g == e); }
        let v = connected && (if undo { e } else { f });
        let i = q ^ (v as u64);
        let r = (q == 0 && v && law) as u64;
        assert(q ^ 1u64 < 42u64 && q ^ 0u64 == q) by(bit_vector) requires q < 42u64;
        assert(moved(t,back,b,i,r,!undo));
        if b > 0 {
            let w = if undo { prev(s.writes) } else { s.writes };
            assert(w == if undo { t.writes } else { prev(t.writes) });
            let j = (w % b / 64) as int;
            let k = w % b % 64;
            assert(0 <= j < 64);
            let d = delta(s.cells,s.bath[j],i,k,r);
            unchanged_mask(s.cells,s.bath[j],i,k,r);
            assert(delta(t.cells,t.bath[j],i,k,r) == d);
            cancel(s.cells,d << i);
            cancel(s.bath[j],d << k);
            assert(back.bath@ =~= s.bath@);
            assert(back.bath =~= s.bath);
        }
        assert(back == s);
    }
}

/// The law is an input to the world sensor only. Undo uses the same post-action
/// world, restores the table, then recomputes the old action without a log.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires s.writes < 8192, b <= 4096, q < 42,
    ensures out.0.writes < 8192, transition(s,e,out.0,out.1,b,q,law,force,connected,undo),
))]
pub fn step(
    s: Memory,
    e: bool,
    b: u64,
    q: u64,
    law: bool,
    force: Option<bool>,
    connected: bool,
    undo: bool,
) -> (Memory, bool) {
    let world = if undo {
        e
    } else {
        e ^ action(s.cells, q, force)
    };
    let v = connected && world;
    let i = q ^ v as u64;
    let r = (q == 0 && v && law) as u64;
    #[cfg(verus_keep_ghost)]
    proof! { assert(q ^ 1u64 < 42u64 && q ^ 0u64 == q) by(bit_vector) requires q < 42u64; }
    let t = transfer(s, b, i, r, undo);
    (
        t,
        if undo {
            world ^ action(t.cells, q, force)
        } else {
            world
        },
    )
}

/// The first response occupies cell 1. The second action reads it and
/// determines whether cell 0 survives until the held-out query.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (connected && force.unwrap_or(law)),
))]
pub fn episode(law: bool, force: Option<bool>, connected: bool) -> bool {
    let start = Memory {
        cells: 1,
        bath: [0; 64],
        writes: 0,
    };
    let (first, e) = step(start, false, 2, 0, law, force, connected, false);
    let (last, _f) = step(first, e, 2, 1, law, force, connected, false);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(first.writes == 1 && last.writes == 2);
        let v = (connected && e) as u64;
        let r = (connected && e && law) as u64;
        let i = 0u64 ^ v;
        let d = delta(1,0,i,0,r);
        assert(start.bath[0] == 0);
        assert(first.cells == 1u64 ^ (d << i) && first.bath[0] == 0u64 ^ (d << 0));
        assert(bit(1u64 ^ (d << i),1) == r && bit(1u64 ^ (d << i),0) == v
            && bit(0u64 ^ (d << 0),1) == 0u64) by(bit_vector)
            requires v <= 1u64, r <= v, i == 0u64 ^ v, d == delta(1,0,i,0,r);
        let j = 1u64 ^ ((connected && _f) as u64);
        assert(1u64 ^ 0u64 == 1u64 && 1u64 ^ 1u64 == 0u64 && bit(1,0) == 1u64)
            by(bit_vector);
        assert(j == if connected && _f { 0u64 } else { 1u64 });
        let c = first.cells;
        let y = first.bath[0];
        assert(last.cells == c ^ (delta(c,y,j,1,0) << j));
        assert(bit(c ^ (delta(c,y,j,1,0) << j),0) == (if j == 0 {0u64} else {v}))
            by(bit_vector) requires j <= 1u64, bit(y,1) == 0u64, bit(c,0) == v;
        assert((bit(last.cells,0) == 1) == (connected && force.unwrap_or(law)));
    }
    action(last.cells, 84 % 42, None)
}

/// Both action values have the same price. Each arm pays for two actions and
/// two fresh slots, so common costs cancel. Flip the target for every arm
/// in the negative control, without changing the observations or the policy.
#[cfg_attr(verus_keep_ghost, verus_spec(u =>
    ensures u == if (connected && force.unwrap_or(law)) == (law ^ perturbed) {
        1int
    } else { -1int },
))]
pub fn utility(law: bool, force: Option<bool>, connected: bool, perturbed: bool) -> i32 {
    let answer = episode(law, force, connected);
    let target = law ^ perturbed;
    if answer == target {
        1
    } else {
        -1
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(u =>
    ensures u == if !connected || force.is_some() { 0int } else if perturbed { -2int } else { 2int },
))]
pub fn score(force: Option<bool>, connected: bool, perturbed: bool) -> i32 {
    utility(false, force, connected, perturbed) + utility(true, force, connected, perturbed)
}

/// Sum over the same two laws for natural, do(0) and do(1), in that order.
#[cfg_attr(verus_keep_ghost, verus_spec(u =>
    ensures u.1 == 0, u.2 == 0,
        connected && !perturbed ==> u.0 == 2 && u.0 > u.1 && u.0 > u.2,
        connected && perturbed ==> u.0 == -2 && u.0 < u.1 && u.0 < u.2,
        !connected ==> u.0 == 0,
))]
pub fn comparison(connected: bool, perturbed: bool) -> (i32, i32, i32) {
    (
        score(None, connected, perturbed),
        score(Some(false), connected, perturbed),
        score(Some(true), connected, perturbed),
    )
}

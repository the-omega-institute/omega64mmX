//! Packed reference for the reversible two-phase, 21-ray observer.
//! Adapted from intelligence c464a44538cda988438b2d907d9aef2d5788f055,
//! src/throat42.rs. Agency is a separate controlled world update.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Memory {
    pub cells: u64,
    pub bath: [u64; 64],
    pub writes: u64,
}

#[cfg(verus_keep_ghost)]
verus! {
    #[verifier::inline]
    pub open spec fn bit(x: u64, i: u64) -> u64 { (x >> i) & 1 }

    #[verifier::inline]
    pub open spec fn delta(c: u64, u: u64, i: u64, k: u64, r: u64) -> u64 {
        bit(c, i) ^ bit(u, k) ^ r
    }

    // Swapping error bits preserves every other bit, even in the active word.
    proof fn exchange(c: u64, u: u64, i: u64, k: u64, r: u64)
        requires i < 42, k < 64, r <= 1,
        ensures ({
            let d = delta(c, u, i, k, r);
            let x = c ^ (d << i);
            let y = u ^ (d << k);
            &&& bit(x, i) == bit(u, k) ^ r
            &&& bit(y, k) == bit(c, i) ^ r
            &&& x & !(1u64 << i) == c & !(1u64 << i)
            &&& y & !(1u64 << k) == u & !(1u64 << k)
            &&& delta(x, y, i, k, r) == d
        }),
    {
        assert(bit(c ^ (delta(c,u,i,k,r) << i), i) == bit(u,k) ^ r
            && bit(u ^ (delta(c,u,i,k,r) << k), k) == bit(c,i) ^ r
            && (c ^ (delta(c,u,i,k,r) << i)) & !(1u64 << i) == c & !(1u64 << i)
            && (u ^ (delta(c,u,i,k,r) << k)) & !(1u64 << k) == u & !(1u64 << k)
            && delta(c ^ (delta(c,u,i,k,r) << i), u ^ (delta(c,u,i,k,r) << k), i,k,r)
                == delta(c,u,i,k,r)) by(bit_vector)
            requires i < 42u64, k < 64u64, r <= 1u64;
    }

    pub open spec fn prev(w: u64) -> u64 { if w == 0 { 8191 } else { (w-1) as u64 } }
    pub open spec fn next(w: u64) -> u64 { if w == 8191 { 0 } else { (w+1) as u64 } }

    pub open spec fn moved(s: Memory, t: Memory, b: u64, i: u64, r: u64, undo: bool) -> bool {
        if b == 0 { t == s } else {
            let w = if undo { prev(s.writes) } else { s.writes };
            let j = (w % b / 64) as int;
            let k = w % b % 64;
            let d = delta(s.cells, s.bath[j], i, k, r);
            &&& t.writes == (if undo { w } else { next(w) })
            &&& t.cells == s.cells ^ (d << i)
            &&& t.bath@ == s.bath@.update(j, s.bath[j] ^ (d << k))
        }
    }

    proof fn cancel(x: u64, y: u64)
        ensures (x ^ y) ^ y == x,
    { assert((x ^ y) ^ y == x) by(bit_vector); }

    proof fn restore(s: Memory, t: Memory, back: Memory, b: u64, i: u64, r: u64, undo: bool)
        requires s.writes < 8192, b <= 4096, i < 42, r <= 1,
            moved(s,t,b,i,r,undo), moved(t,back,b,i,r,!undo),
        ensures back == s,
    {
        if b > 0 {
            let w = if undo { prev(s.writes) } else { s.writes };
            assert(w == if undo { t.writes } else { prev(t.writes) });
            let j = (w % b / 64) as int;
            let k = w % b % 64;
            assert(0 <= j < 64);
            let d = delta(s.cells, s.bath[j], i, k, r);
            exchange(s.cells, s.bath[j], i, k, r);
            assert(delta(t.cells, t.bath[j], i, k, r) == d);
            cancel(s.cells, d << i);
            cancel(s.bath[j], d << k);
            assert(back.bath@ =~= s.bath@);
            assert(back.bath =~= s.bath);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(t =>
    requires s.writes < 8192, b <= 4096, i < 42, r <= 1,
    ensures t.writes < 8192, moved(s,t,b,i,r,undo),
))]
pub fn transfer(s: Memory, b: u64, i: u64, r: u64, undo: bool) -> Memory {
    if b == 0 {
        return s;
    }
    let mut t = s;
    if undo {
        t.writes = if s.writes == 0 { 8191 } else { s.writes - 1 };
    }
    let p = t.writes % b;
    let j = (p / 64) as usize;
    let k = p % 64;
    let d = ((s.cells >> i) & 1) ^ ((s.bath[j] >> k) & 1) ^ r;
    t.cells ^= d << i;
    t.bath[j] = s.bath[j] ^ (d << k);
    if !undo {
        t.writes = if s.writes == 8191 { 0 } else { s.writes + 1 };
    }
    t
}

#[cfg_attr(verus_keep_ghost, verus_spec(a =>
    requires q < 42,
    ensures a == forced.unwrap_or(((cells >> q) & 1) == 1),
))]
pub fn action(cells: u64, q: u64, forced: Option<bool>) -> bool {
    forced.unwrap_or(((cells >> q) & 1) == 1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires s.writes < 8192, b <= 4096, q < 42, r <= 1,
    ensures out.0.writes < 8192,
        out.1 == (e ^ forced.unwrap_or((((if undo { out.0.cells } else { s.cells }) >> q) & 1) == 1)),
        moved(s, out.0, b, q ^ (if connected && (if undo { e } else { out.1 }) { 1u64 } else { 0u64 }), r, undo),
))]
pub fn agency(
    s: Memory,
    e: bool,
    b: u64,
    q: u64,
    r: u64,
    forced: Option<bool>,
    connected: bool,
    undo: bool,
) -> (Memory, bool) {
    let world = if undo {
        e
    } else {
        e ^ action(s.cells, q, forced)
    };
    let i = q ^ if connected && world { 1 } else { 0 };
    #[cfg(verus_keep_ghost)]
    proof! { assert(q ^ 1u64 < 42u64 && q ^ 0u64 == q) by(bit_vector) requires q < 42u64; }
    let t = transfer(s, b, i, r, undo);
    (
        t,
        if undo {
            world ^ action(t.cells, q, forced)
        } else {
            world
        },
    )
}

// For either first direction, the same post-action world selects the exchange.
// On reversal recompute the natural action only after recovering the old table.
#[cfg(verus_keep_ghost)]
#[verus_spec(
    requires s.writes < 8192, b <= 4096, q < 42, r <= 1,
)]
pub fn permutation(
    s: Memory,
    e: bool,
    b: u64,
    q: u64,
    r: u64,
    forced: Option<bool>,
    connected: bool,
    undo: bool,
) {
    let t = transfer(s, b, q, r, undo);
    let back = transfer(t, b, q, r, !undo);
    let (u, f) = agency(s, e, b, q, r, forced, connected, undo);
    let (v, g) = agency(u, f, b, q, r, forced, connected, !undo);
    proof! {
        restore(s,t,back,b,q,r,undo);
        assert(back == s);
        if undo { assert(g == e); }
        let i = q ^ (if connected && (if undo { e } else { f }) { 1u64 } else { 0u64 });
        assert(q ^ 1u64 < 42u64 && q ^ 0u64 == q) by(bit_vector) requires q < 42u64;
        restore(s,u,v,b,i,r,undo);
        assert((v,g) == (s,e));
    }
}

// Validate before narrowing the public input to a phase, bit or ray index.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (s.cells < (1u64 << 42) && s.writes < 8192 && b <= 4096
        && ray < 21 && second <= 1 && residual <= 1 && world <= 1),
))]
pub fn valid(s: &Memory, b: u64, ray: u64, second: u64, residual: u64, world: u64) -> bool {
    s.cells < (1 << 42)
        && s.writes < 8192
        && b <= 4096
        && ray < 21
        && second <= 1
        && residual <= 1
        && world <= 1
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DomainError {
    Empty,
    InvalidWitness,
    Counterexample(u32),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        None => actual == expected,
        Some(i) => i < 64 && ((actual >> i) & 1) != ((expected >> i) & 1)
            && forall |j:u32| j<i ==> ((actual >> j)&1) == ((expected >> j)&1),
    },
))]
pub fn first_mismatch(actual: u64, expected: u64) -> Option<u32> {
    if actual == expected {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(actual >> 0u32 != expected >> 0u32) by(bit_vector) requires actual != expected; }
    let mut i = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 64,
            forall |j:u32| j<i ==> ((actual >> j)&1) == ((expected >> j)&1),
            actual >> i != expected >> i,
        decreases 64-i,
    ))]
    while i < 64 {
        if (actual >> i) & 1 != (expected >> i) & 1 {
            return Some(i);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(actual >> (i+1) != expected >> (i+1)) by(bit_vector)
                requires i<64, actual >> i != expected >> i,
                    (actual >> i)&1 == (expected >> i)&1;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(actual >> i == expected >> i) by(bit_vector) requires i==64; }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() <==> (allowed != 0 && witness < 64 && ((allowed >> witness)&1)==1
        && (allowed & bad)==0),
        match r {
            Err(DomainError::Empty) => allowed==0,
            Err(DomainError::InvalidWitness) => allowed!=0 && (witness>=64 || (allowed >> witness)&1==0),
            Err(DomainError::Counterexample(i)) => i<64 && ((allowed >> i)&1)==1
                && ((bad >> i)&1)==1
                && forall |j:u32| j<i ==> ((allowed & bad)>>j)&1 == 0,
            Ok(()) => forall |j:u32| j<64 ==> ((allowed >> j)&1)==0 || ((bad >> j)&1)==0,
        },
))]
pub fn check_domain(allowed: u64, bad: u64, witness: u8) -> Result<(), DomainError> {
    if allowed == 0 {
        return Err(DomainError::Empty);
    }
    if witness >= 64 || (allowed >> witness) & 1 == 0 {
        return Err(DomainError::InvalidWitness);
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert((allowed >> witness) & 1 == 1) by(bit_vector)
    requires witness<64, (allowed >> witness)&1 != 0; }
    match first_mismatch(allowed & bad, 0) {
        Some(i) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((0u64>>i)&1==0) by(bit_vector);
                assert forall |j:u32| j<i implies ((allowed & bad)>>j)&1 == 0 by {
                    assert((0u64>>j)&1==0) by(bit_vector);
                }
                assert(((allowed >> i)&1)==1 && ((bad >> i)&1)==1 && (allowed & bad)!=0)
                    by(bit_vector) requires i<64, ((allowed & bad)>>i)&1 != 0;
            }
            Err(DomainError::Counterexample(i))
        }
        None => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall |j:u32| j<64 implies ((allowed>>j)&1)==0 || ((bad>>j)&1)==0 by {
                    assert(((allowed>>j)&1)==0 || ((bad>>j)&1)==0) by(bit_vector)
                        requires j<64, (allowed & bad)==0;
                }
            }
            Ok(())
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r <==> (after < before || (after == before && remaining_after < remaining_before)),
))]
pub fn decreases(before: u64, remaining_before: usize, after: u64, remaining_after: usize) -> bool {
    after < before || (after == before && remaining_after < remaining_before)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r <==> (add < need && (after as int) + need == (before as int) + add),
        r ==> after < before,
))]
pub fn hit_descends(before: u64, after: u64, add: u64, need: u64) -> bool {
    add < need && u128::from(after) + u128::from(need) == u128::from(before) + u128::from(add)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() <==> (allowed != 0 && witness < 64 && ((allowed >> witness)&1)==1
        && (allowed & (left ^ right))==0),
        r.is_ok() ==> forall |j:u32| j<64 && ((allowed>>j)&1)==1 ==>
            ((left>>j)&1)==((right>>j)&1),
        match r {
            Err(DomainError::Counterexample(i)) => i<64 && ((allowed>>i)&1)==1
                && ((left>>i)&1)!=((right>>i)&1)
                && forall |j:u32| j<i && ((allowed>>j)&1)==1 ==>
                    ((left>>j)&1)==((right>>j)&1),
            _ => true,
        },
))]
pub fn check_equivalence(
    allowed: u64,
    left: u64,
    right: u64,
    witness: u8,
) -> Result<(), DomainError> {
    let result = check_domain(allowed, left ^ right, witness);
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Err(DomainError::Counterexample(i)) = result {
            assert(((left>>i)&1)!=((right>>i)&1)) by(bit_vector)
                requires i<64, (((left^right)>>i)&1)==1;
            assert forall |j:u32| j<i && ((allowed>>j)&1)==1 implies
                ((left>>j)&1)==((right>>j)&1) by {
                assert(((allowed & (left^right))>>j)&1 == 0);
                assert(((left>>j)&1)==((right>>j)&1)) by(bit_vector)
                    requires j<64, ((allowed>>j)&1)==1, ((allowed & (left^right))>>j)&1==0;
            }
        }
        if result.is_ok() {
            assert forall |j:u32| j<64 && ((allowed>>j)&1)==1 implies
                ((left>>j)&1)==((right>>j)&1) by {
                assert(((left>>j)&1)==((right>>j)&1)) by(bit_vector)
                    requires j<64, ((allowed>>j)&1)==1, (allowed & (left^right))==0;
            }
        }
    }
    result
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn exponent(w: u64, i: u32) -> u64 {
    (w >> (10*i)) & 1023
}

pub open spec fn weight(w: u64) -> int {
    exponent(w, 0) as int + exponent(w, 1) + exponent(w, 2)
        + exponent(w, 3) + exponent(w, 4) + exponent(w, 5)
}

pub open spec fn lane_step(before: u64, after: u64, add: u64, need: u64, i: u32) -> bool {
    &&& exponent(before, i) <= 511
    &&& exponent(after, i) <= 511
    &&& exponent(add, i) <= 511
    &&& exponent(need, i) <= exponent(before, i)
    &&& exponent(after, i) as int + exponent(need, i) == exponent(before, i) as int + exponent(add, i)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(v =>
    requires i < 6,
    ensures v == exponent(w, i), v <= 1023,
))]
fn lane_value(w: u64, i: u32) -> u64 {
    let v = (w >> (10 * i)) & 1023;
    #[cfg(verus_keep_ghost)]
    proof! { assert(v <= 1023) by(bit_vector) requires v == (w >> (10 * i)) & 1023; }
    v
}

#[cfg_attr(verus_keep_ghost, verus_spec(v =>
    ensures v as int == weight(w), v <= 6138,
))]
pub fn packed_rank(w: u64) -> u64 {
    lane_value(w, 0)
        + lane_value(w, 1)
        + lane_value(w, 2)
        + lane_value(w, 3)
        + lane_value(w, 4)
        + lane_value(w, 5)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> weight(after) < weight(before),
        ok ==> before >> 60 == after >> 60 && add >> 60 == 0 && need >> 60 == 0,
        ok ==> forall |i:u32| i<6 ==> lane_step(before, after, add, need, i),
))]
pub fn ranked_transition(before: u64, after: u64, add: u64, need: u64) -> bool {
    if before >> 60 != after >> 60 || add >> 60 != 0 || need >> 60 != 0 {
        return false;
    }
    let mut i = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=6, forall |j:u32| j<i ==> lane_step(before, after, add, need, j),
        decreases 6-i,
    ))]
    while i < 6 {
        let b = lane_value(before, i);
        let a = lane_value(after, i);
        let inc = lane_value(add, i);
        let dec = lane_value(need, i);
        if b > 511 || a > 511 || inc > 511 || dec > b || a + dec != b + inc {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(lane_step(before, after, add, need, i)); }
        i += 1;
    }
    hit_descends(
        packed_rank(before),
        packed_rank(after),
        packed_rank(add),
        packed_rank(need),
    )
}

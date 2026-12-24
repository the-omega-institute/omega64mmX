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

use crate::arithmetic_question::{GraphOp, Operand};
use crate::arithmetic_source::{parse, Row};
#[cfg(verus_keep_ghost)]
use crate::{arithmetic_question::member, arithmetic_source::{parsed,parsed_unique,equal_row,parsed_row,denotes}};

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn selected(p:Seq<Row>,extended:bool)->bool {
    &&& p.len()==(if extended {98int} else {75int})
    &&& literal(p[39],GraphOp::Minus,512,343) && p[39].z==Operand::Literal(0)
    &&& shifted_graph(p,40)
    &&& literal(p[41],GraphOp::Plane,42,42)
    &&& p[44].original==GraphOp::Count && prior(p[44].x,43) && p[44].y==Operand::Literal(0)
    &&& interleaved_graph(p,49)
    &&& directed_graph(p,60,73) && forward(p,73)
    &&& extended ==> directed_graph(p,60,79) && !forward(p,79)
    &&& forall |i:int| 40<=i<=46 || 49<=i<=74 || (extended && 79<=i<=80)
        ==> (#[trigger] p[i]).z==Operand::Literal(0)
}

pub open spec fn selected_source(src:Seq<u8>,extended:bool)->bool {
    &&& exists |p:Seq<u64>,v:Seq<Row>| #[trigger] parsed(src,src.len() as int,p,v)
    &&& forall |p:Seq<u64>,v:Seq<Row>| #[trigger] parsed(src,src.len() as int,p,v)
        ==> selected(v,extended)
}

proof fn same_selection(a:Seq<Row>,b:Seq<Row>,extended:bool)
    requires selected(a,extended),a.len()==b.len(),
        forall |i:int| 0<=i<a.len() ==> #[trigger] equal_row(a[i],b[i]),
    ensures selected(b,extended),
{
    assert forall |i:int| 0<=i<a.len() implies (#[trigger] b[i]).original==a[i].original
        && b[i].x==a[i].x && b[i].y==a[i].y && b[i].z==a[i].z by {
        assert(equal_row(a[i],b[i]));
    }
}

// Derive the complete word from the six-bit predicate before counting it.
proof fn no11_word(p:Seq<Row>,i:int)
    requires boards(p),0<=i<p.len(),literal(p[i],GraphOp::No11,0,0),
    ensures p[i].result==7932808202039u64,
{
    assert forall |w:u64| w<64 implies #[trigger] at(p,i,w)==((7932808202039u64>>w)&1==1) by {
        no11(p,i,w);
        assert((w & (w>>1)==0)==((7932808202039u64>>w)&1==1)) by(bit_vector) requires w<64;
    }
    exact(p,i,7932808202039);
}

// Keep the coordinates of row-major 8G+P and interleave each pair g_k,p_k.
pub open spec fn morton(w:u64)->u64 {
    (w&1) | ((w&2)<<1) | ((w&4)<<2) | ((w&8)>>2) | ((w&16)>>1) | (w&32)
}

pub open spec fn book_words(p:Seq<Row>,extended:bool,w:u64)->bool {
    // Count equally weighted triples by their first index below eight.
    &&& p[39].left==8*8*8 && p[39].right==7*7*7
    &&& p[39].result*512==8*64*64 + 56*8*64 + 56*56*8
    &&& p[39].result*512==86528 && p[39].result*512+56*56*56==64*64*64
    &&& morton(w)<64 && morton(56)==42 && morton(42)==38
    &&& at(p,59,morton(w))==(w==56) && at(p,74,w)==(morton(w)==38)
    &&& p[43].result==p[71].result && p[44].left==p[43].result && p[44].result==21
    &&& vstd::bits::nat_count_ones(p[71].result as nat)==21
    &&& at(p,71,w)==(w & (w>>1)==0) && at(p,71,42) && (at(p,71,w) ==> w<=42)
    &&& p[45].result==1u64<<42 && p[46].result==1
    &&& p[59].result==1u64<<42 && at(p,59,w)==(w==42)
    &&& p[72].result==((1u64<<21)|(1u64<<42)) && at(p,72,w)==(w==21 || w==42)
    &&& p[74].result==1u64<<42 && at(p,74,w)==(w==42)
    &&& extended ==> p[80].result==1u64<<21 && at(p,80,w)==(w==21)
}

pub proof fn book_from_boards(src:Seq<u8>,values:Seq<u64>,p:Seq<Row>,extended:bool,w:u64)
    requires parsed(src,src.len() as int,values,p),boards(p),selected(p,extended),w<64,
    ensures book_words(p,extended,w),
{
    parsed_row(src,src.len() as int,values,p,39);
    let h=choose |s:Seq<u8>| #[trigger] denotes(s,values.take(39),p[39]);
    assert(p[39].left==512 && p[39].right==343 && p[39].result==169);
    no11_word(p,43);
    no11_word(p,71);
    no11(p,71,w);
    no11(p,71,42);
    assert(42u64 & (42u64>>1)==0) by(bit_vector);
    assert(w & (w>>1)==0 ==> w<=42) by(bit_vector) requires w<64;
    parsed_row(src,src.len() as int,values,p,43);
    parsed_row(src,src.len() as int,values,p,44);
    let s=choose |s:Seq<u8>| #[trigger] denotes(s,values.take(44),p[44]);
    assert(values.take(44)[43]==values[43]);
    assert(p[44].left==p[43].result);
    assert(vstd::bits::nat_count_ones(7932808202039nat)==21) by(compute);
    assert(p[44].result==21);
    section_38_25(p,40,73,w);
    section_38_25(p,49,73,w);
    assert(morton(w)<64 && (morton(w)==42)==(w==56) && (morton(w)==38)==(w==42))
        by(bit_vector) requires w<64;
    assert(morton(56)==42 && morton(42)==38) by(compute);
    section_38_25(p,49,73,morton(w));
    section_38_25(p,60,73,w);
    if extended {section_38_25(p,60,79,w);}
}
}

// The book fixes raw slots independently of the submitted goals.
#[cfg_attr(verus_keep_ghost,verus_spec(ok =>
    ensures ok <==> r.x==x && r.y==y && r.z==Operand::Literal(0),
))]
fn slots(r: &Row, x: Operand, y: Operand) -> bool {
    let (rx, vx) = r.x.raw();
    let (ry, vy) = r.y.raw();
    let (rz, vz) = r.z.raw();
    let (a, b) = x.raw();
    let (c, d) = y.raw();
    rx == a && vx == b && ry == c && vy == d && !rz && vz == 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok =>
    ensures ok <==> literal(*r,GraphOp::Plane,x,y) && r.z==Operand::Literal(0),
))]
fn exact_plane(r: &Row, x: u64, y: u64) -> bool {
    matches!(r.original, GraphOp::Plane) && slots(r, Operand::Literal(x), Operand::Literal(y))
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok =>
    ensures ok <==> pair(*r,if union {GraphOp::Or} else {GraphOp::Meet},a as int,b as int)
        && r.z==Operand::Literal(0),
))]
fn exact_pair(r: &Row, union: bool, a: u64, b: u64) -> bool {
    (if union { matches!(r.original, GraphOp::Or) } else { matches!(r.original, GraphOp::Meet) })
        && slots(r, Operand::Prior(a), Operand::Prior(b))
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok =>
    ensures ok ==> selected(p@,extended),
))]
fn book_graph(p: &[Row], extended: bool) -> bool {
    use Operand::{Literal, Prior};
    if p.len() != (if extended { 98 } else { 75 }) { return false; }
    if !matches!(p[39].original, GraphOp::Minus) || !slots(&p[39], Literal(512), Literal(343))
        || !exact_plane(&p[40], 21, 0) || !exact_plane(&p[41], 42, 42)
        || !exact_pair(&p[42], false, 40, 41)
        || !matches!(p[43].original, GraphOp::No11) || !slots(&p[43], Literal(0), Literal(0))
        || !matches!(p[44].original, GraphOp::Count) || !slots(&p[44], Prior(43), Literal(0))
        || !exact_pair(&p[45], false, 42, 43)
        || !matches!(p[46].original, GraphOp::Shr) || !slots(&p[46], Prior(45), Literal(42))
    { return false; }
    if !exact_plane(&p[49], 1, 0) || !exact_plane(&p[50], 2, 2)
        || !exact_plane(&p[51], 4, 0) || !exact_plane(&p[52], 8, 8)
        || !exact_plane(&p[53], 16, 0) || !exact_plane(&p[54], 32, 32)
        || !exact_pair(&p[55], false, 49, 51) || !exact_pair(&p[56], false, 55, 53)
        || !exact_pair(&p[57], false, 50, 52) || !exact_pair(&p[58], false, 57, 54)
        || !exact_pair(&p[59], false, 56, 58)
    { return false; }
    if !exact_plane(&p[60], 9, 1) || !exact_plane(&p[61], 9, 8)
        || !exact_pair(&p[62], true, 60, 61)
        || !exact_plane(&p[63], 18, 2) || !exact_plane(&p[64], 18, 16)
        || !exact_pair(&p[65], true, 63, 64)
        || !exact_plane(&p[66], 36, 4) || !exact_plane(&p[67], 36, 32)
        || !exact_pair(&p[68], true, 66, 67)
        || !exact_pair(&p[69], false, 62, 65) || !exact_pair(&p[70], false, 69, 68)
        || !matches!(p[71].original, GraphOp::No11) || !slots(&p[71], Literal(0), Literal(0))
        || !exact_pair(&p[72], false, 70, 71)
        || !exact_plane(&p[73], 32, 32) || !exact_pair(&p[74], false, 72, 73)
    { return false; }
    if extended && (!exact_plane(&p[79], 32, 0) || !exact_pair(&p[80], false, 72, 79)) {
        return false;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok =>
    ensures ok ==> selected_source(src@,extended),
))]
pub fn book_source(src: &[u8], extended: bool) -> bool {
    let rows = match parse(src) {
        Ok(rows) => rows,
        Err(_) => return false,
    };
    if !book_graph(&rows, extended) { return false; }
    #[cfg(verus_keep_ghost)]
    proof! {
        let p=choose |p:Seq<u64>| parsed(src@,src.len() as int,p,rows@);
        assert forall |q:Seq<u64>,v:Seq<Row>| #[trigger] parsed(src@,src.len() as int,q,v)
            implies selected(v,extended) by {
            parsed_unique(src@,src.len() as int,p,q,rows@,v);
            same_selection(rows@,v,extended);
        }
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
// Graph predicates inspect only the source operation and the two tagged slots.
// The parser has already checked the third slot is a literal zero.
pub open spec fn literal(r:Row,op:GraphOp,x:u64,y:u64)->bool {
    r.original==op && r.x==Operand::Literal(x) && r.y==Operand::Literal(y)
}

pub open spec fn prior(a:Operand,i:int)->bool {
    match a { Operand::Prior(j)=>j==i, _=>false }
}

pub open spec fn pair(r:Row,op:GraphOp,a:int,b:int)->bool {
    r.original==op && prior(r.x,a) && prior(r.y,b)
}

pub open spec fn interleaved_graph(p:Seq<Row>,k:int)->bool {
    &&& 0<=k && k+11<=p.len()
    &&& literal(p[k],GraphOp::Plane,1,0)
    &&& literal(p[k+1],GraphOp::Plane,2,2)
    &&& literal(p[k+2],GraphOp::Plane,4,0)
    &&& literal(p[k+3],GraphOp::Plane,8,8)
    &&& literal(p[k+4],GraphOp::Plane,16,0)
    &&& literal(p[k+5],GraphOp::Plane,32,32)
    &&& pair(p[k+6],GraphOp::Meet,k,k+2)
    &&& pair(p[k+7],GraphOp::Meet,k+6,k+4)
    &&& pair(p[k+8],GraphOp::Meet,k+1,k+3)
    &&& pair(p[k+9],GraphOp::Meet,k+8,k+5)
    &&& pair(p[k+10],GraphOp::Meet,k+7,k+9)
}

pub open spec fn complement_graph(p:Seq<Row>,k:int)->bool {
    &&& 0<=k && k+13<=p.len()
    &&& literal(p[k],GraphOp::Plane,9,1)
    &&& literal(p[k+1],GraphOp::Plane,9,8)
    &&& pair(p[k+2],GraphOp::Or,k,k+1)
    &&& literal(p[k+3],GraphOp::Plane,18,2)
    &&& literal(p[k+4],GraphOp::Plane,18,16)
    &&& pair(p[k+5],GraphOp::Or,k+3,k+4)
    &&& literal(p[k+6],GraphOp::Plane,36,4)
    &&& literal(p[k+7],GraphOp::Plane,36,32)
    &&& pair(p[k+8],GraphOp::Or,k+6,k+7)
    &&& pair(p[k+9],GraphOp::Meet,k+2,k+5)
    &&& pair(p[k+10],GraphOp::Meet,k+9,k+8)
    &&& literal(p[k+11],GraphOp::No11,0,0)
    &&& pair(p[k+12],GraphOp::Meet,k+10,k+11)
}

pub open spec fn directed_graph(p:Seq<Row>,k:int,j:int)->bool {
    &&& complement_graph(p,k)
    &&& k+13<=j && j+1<p.len()
    &&& literal(p[j],GraphOp::Plane,32,32) || literal(p[j],GraphOp::Plane,32,0)
    &&& pair(p[j+1],GraphOp::Meet,k+12,j)
}

pub open spec fn shifted_graph(p:Seq<Row>,k:int)->bool {
    &&& 0<=k && k+7<=p.len()
    &&& literal(p[k],GraphOp::Plane,21,0)
    &&& literal(p[k+1],GraphOp::Plane,42,42) || literal(p[k+1],GraphOp::Plane,40,40)
    &&& pair(p[k+2],GraphOp::Meet,k,k+1)
    &&& literal(p[k+3],GraphOp::No11,0,0)
    &&& pair(p[k+5],GraphOp::Meet,k+2,k+3)
    &&& p[k+6].original==GraphOp::Shr && prior(p[k+6].x,k+5) && p[k+6].y==Operand::Literal(42)
}

pub open spec fn at(p:Seq<Row>,i:int,w:u64)->bool {
    (p[i].result>>w)&1==1
}

pub open spec fn source_slot(p:Seq<Row>,i:int,a:Operand,value:u64)->bool {
    match a {
        Operand::Literal(x)=>value==x,
        Operand::Prior(j)=>j<i && p[j as int].result==value,
    }
}

// Only the five operations used by these statements impose obligations here.
// The joint checker supplies the resolved edges and the checked MM0 values.
pub open spec fn board_row(p:Seq<Row>,i:int)->bool {
    let r=p[i];
    match r.original {
        GraphOp::Plane | GraphOp::No11 | GraphOp::Meet | GraphOp::Or | GraphOp::Shr => {
            &&& source_slot(p,i,r.x,r.left) && source_slot(p,i,r.y,r.right)
            &&& match r.original {
                GraphOp::Meet=>r.result==r.left & r.right,
                GraphOp::Or=>r.result==r.left | r.right,
                GraphOp::Shr=>r.right<64 && r.result==r.left>>(r.right as u32),
                _=>forall |w:u64| w<64 ==> #[trigger] at(p,i,w)==member(r.original==GraphOp::Plane,r.left,r.right,w),
            }
        },
        _=>true,
    }
}

pub open spec fn boards(p:Seq<Row>)->bool {
    forall |i:int| 0<=i<p.len() ==> #[trigger] board_row(p,i)
}

proof fn plane(p:Seq<Row>,i:int,x:u64,y:u64,w:u64)
    requires boards(p),0<=i<p.len(),literal(p[i],GraphOp::Plane,x,y),w<64,
    ensures at(p,i,w)==(w & x==y),
{
    assert(board_row(p,i));
    assert(at(p,i,w)==member(true,x,y,w));
}

proof fn no11(p:Seq<Row>,i:int,w:u64)
    requires boards(p),0<=i<p.len(),literal(p[i],GraphOp::No11,0,0),w<64,
    ensures at(p,i,w)==(w & (w>>1)==0),
{
    assert(board_row(p,i));
    assert(at(p,i,w)==member(false,0,0,w));
    assert((w & (w<<1u32)==0)==(w & (w>>1)==0)) by(bit_vector);
}

proof fn combine(p:Seq<Row>,i:int,a:int,b:int,w:u64)
    requires boards(p),0<=a<i,0<=b<i,i<p.len(),w<64,
        pair(p[i],GraphOp::Meet,a,b) || pair(p[i],GraphOp::Or,a,b),
    ensures at(p,i,w)==if p[i].original==GraphOp::Meet {
        at(p,a,w) && at(p,b,w)
    } else {
        at(p,a,w) || at(p,b,w)
    },
{
    assert(board_row(p,i));
    let x=p[a].result;
    let y=p[b].result;
    assert(x==p[i].left && y==p[i].right);
    assert((((x & y)>>w)&1==1)==((x>>w)&1==1 && (y>>w)&1==1)) by(bit_vector);
    assert((((x | y)>>w)&1==1)==((x>>w)&1==1 || (y>>w)&1==1)) by(bit_vector);
}

proof fn interleaved(p:Seq<Row>,k:int,w:u64)
    requires boards(p),interleaved_graph(p,k),w<64,
    ensures at(p,k+7,w)==(w & 21==0),at(p,k+9,w)==(w & 42==42),
        at(p,k+10,w)==(w%4==2 && w/4%4==2 && w/16==2),
        at(p,k+10,w)==(w==42),
{
    plane(p,k,1,0,w);
    plane(p,k+1,2,2,w);
    plane(p,k+2,4,0,w);
    plane(p,k+3,8,8,w);
    plane(p,k+4,16,0,w);
    plane(p,k+5,32,32,w);
    combine(p,k+6,k,k+2,w);
    combine(p,k+7,k+6,k+4,w);
    combine(p,k+8,k+1,k+3,w);
    combine(p,k+9,k+8,k+5,w);
    combine(p,k+10,k+7,k+9,w);
    assert((w&1==0 && w&4==0 && w&16==0)==(w&21==0)) by(bit_vector);
    assert((w&2==2 && w&8==8 && w&32==32)==(w&42==42)) by(bit_vector);
    assert((w&21==0 && w&42==42)==(w==42)) by(bit_vector) requires w<64;
    assert((w%4==2 && w/4%4==2 && w/16==2)==(w==42)) by(bit_vector);
}

proof fn complement(p:Seq<Row>,k:int,w:u64)
    requires boards(p),complement_graph(p,k),w<64,
    ensures at(p,k+10,w)==(w/8+w%8==7),
        at(p,k+11,w)==(w & (w>>1)==0),
        at(p,k+12,w)==(w/8+w%8==7 && w & (w>>1)==0),
        at(p,k+12,w)==(w==21 || w==42),
{
    plane(p,k,9,1,w);
    plane(p,k+1,9,8,w);
    combine(p,k+2,k,k+1,w);
    plane(p,k+3,18,2,w);
    plane(p,k+4,18,16,w);
    combine(p,k+5,k+3,k+4,w);
    plane(p,k+6,36,4,w);
    plane(p,k+7,36,32,w);
    combine(p,k+8,k+6,k+7,w);
    combine(p,k+9,k+2,k+5,w);
    combine(p,k+10,k+9,k+8,w);
    no11(p,k+11,w);
    combine(p,k+12,k+10,k+11,w);
    assert(((w&9==1 || w&9==8) && (w&18==2 || w&18==16) &&
        (w&36==4 || w&36==32))==(w/8+w%8==7)) by(bit_vector) requires w<64;
    assert((w/8+w%8==7 && w & (w>>1)==0)==(w==21 || w==42)) by(bit_vector) requires w<64;
}

pub open spec fn forward(p:Seq<Row>,j:int)->bool {
    p[j].y==Operand::Literal(32)
}

proof fn directed(p:Seq<Row>,k:int,j:int,w:u64)
    requires boards(p),directed_graph(p,k,j),w<64,
    ensures at(p,j+1,w)==(w/8+w%8==7 && w & (w>>1)==0 &&
            if forward(p,j) {w/8>w%8} else {w/8<w%8}),
        at(p,j+1,w)==if forward(p,j) {w==42} else {w==21},
{
    complement(p,k,w);
    combine(p,j+1,k+12,j,w);
    if forward(p,j) { plane(p,j,32,32,w); }
    else { plane(p,j,32,0,w); }
    assert((w==21 || w==42) ==> ((w&32==32)==(w==42) && (w&32==0)==(w==21)
        && (w/8>w%8)==(w==42) && (w/8<w%8)==(w==21))) by(bit_vector);
}

// All lower positions must agree too, even when the consumer only shifts.
proof fn suffix(p:Seq<Row>,i:int,m:u64,w:u64)
    requires 0<=i<p.len(),w<64,
        forall |v:u64| v<64 ==> #[trigger] at(p,i,v)==((m>>v)&1==1),
    ensures p[i].result>>w==m>>w,
    decreases 64-w,
{
    let a=p[i].result;
    assert(at(p,i,w)==((m>>w)&1==1));
    if w<63 {
        suffix(p,i,m,(w+1) as u64);
        assert(a>>w==m>>w) by(bit_vector) requires w<63,
            a>>(w+1)==m>>(w+1), ((a>>w)&1==1)==((m>>w)&1==1);
    } else {
        assert(a>>w==m>>w) by(bit_vector) requires w==63, ((a>>w)&1==1)==((m>>w)&1==1);
    }
}

proof fn exact(p:Seq<Row>,i:int,m:u64)
    requires 0<=i<p.len(),forall |w:u64| w<64 ==> #[trigger] at(p,i,w)==((m>>w)&1==1),
    ensures p[i].result==m,
{
    suffix(p,i,m,0);
    let a=p[i].result;
    assert(a==m) by(bit_vector) requires a>>0==m>>0;
}

proof fn shifted(p:Seq<Row>,k:int)
    requires boards(p),shifted_graph(p,k),
    ensures p[k+6].result==1,
        p[k+5].result==if p[k+1].x==Operand::Literal(42) {1u64<<42} else {(1u64<<40)|(1u64<<42)},
{
    let x=if p[k+1].x==Operand::Literal(42) {42u64} else {40u64};
    let m=if x==42 {1u64<<42} else {(1u64<<40)|(1u64<<42)};
    assert forall |w:u64| w<64 implies #[trigger] at(p,k+5,w)==((m>>w)&1==1) by {
        plane(p,k,21,0,w);
        plane(p,k+1,x,x,w);
        combine(p,k+2,k,k+1,w);
        no11(p,k+3,w);
        combine(p,k+5,k+2,k+3,w);
        assert((w&21==0 && w&x==x && w&(w>>1)==0)==((m>>w)&1==1)) by(bit_vector)
            requires w<64,x==42 || x==40,m==if x==42 {1u64<<42} else {(1u64<<40)|(1u64<<42)};
    }
    exact(p,k+5,m);
    assert(board_row(p,k+6));
    assert(p[k+6].result==m>>42u32);
    assert(m>>42u32==1) by(bit_vector) requires m==1u64<<42 || m==((1u64<<40)|(1u64<<42));
}

pub open spec fn conclusions(p:Seq<Row>,k:int,j:int,w:u64)->bool {
    &&& interleaved_graph(p,k) ==> ({
        &&& at(p,k+7,w)==(w&21==0) && at(p,k+9,w)==(w&42==42)
        &&& at(p,k+10,w)==(w%4==2 && w/4%4==2 && w/16==2)
        &&& at(p,k+10,w)==(w==42)
        &&& p[k+10].result==1u64<<42
    })
    &&& complement_graph(p,k) ==> ({
        &&& at(p,k+10,w)==(w/8+w%8==7)
        &&& at(p,k+11,w)==(w & (w>>1)==0)
        &&& at(p,k+12,w)==(w/8+w%8==7 && w & (w>>1)==0)
        &&& at(p,k+12,w)==(w==21 || w==42)
        &&& p[k+12].result==((1u64<<21)|(1u64<<42))
    })
    &&& directed_graph(p,k,j) ==> ({
        &&& at(p,j+1,w)==(w/8+w%8==7 && w & (w>>1)==0 &&
            if forward(p,j) {w/8>w%8} else {w/8<w%8})
        &&& at(p,j+1,w)==if forward(p,j) {w==42} else {w==21}
        &&& p[j+1].result==if forward(p,j) {1u64<<42} else {1u64<<21}
    })
    &&& shifted_graph(p,k) ==> ({
        &&& p[k+6].result==1
        &&& p[k+5].result==if p[k+1].x==Operand::Literal(42) {1u64<<42} else {(1u64<<40)|(1u64<<42)}
    })
}

pub proof fn section_38_25(p:Seq<Row>,k:int,j:int,w:u64)
    requires boards(p),w<64,
    ensures conclusions(p,k,j,w),
{
    if interleaved_graph(p,k) {
        interleaved(p,k,w);
        assert forall |v:u64| v<64 implies #[trigger] at(p,k+10,v)==(((1u64<<42)>>v)&1==1) by {
            interleaved(p,k,v);
            assert((((1u64<<42)>>v)&1==1)==(v==42)) by(bit_vector);
        }
        exact(p,k+10,1u64<<42);
    }
    if complement_graph(p,k) {
        complement(p,k,w);
        let m=(1u64<<21)|(1u64<<42);
        assert forall |v:u64| v<64 implies #[trigger] at(p,k+12,v)==((m>>v)&1==1) by {
            complement(p,k,v);
            assert(((m>>v)&1==1)==(v==21 || v==42)) by(bit_vector)
                requires m==((1u64<<21)|(1u64<<42));
        }
        exact(p,k+12,m);
    }
    if directed_graph(p,k,j) {
        directed(p,k,j,w);
        let f=forward(p,j);
        let m=if f {1u64<<42} else {1u64<<21};
        assert forall |v:u64| v<64 implies #[trigger] at(p,j+1,v)==((m>>v)&1==1) by {
            directed(p,k,j,v);
            assert(((m>>v)&1==1)==if f {v==42} else {v==21}) by(bit_vector)
                requires m==if f {1u64<<42} else {1u64<<21};
        }
        exact(p,j+1,m);
    }
    if shifted_graph(p,k) { shifted(p,k); }
}
}

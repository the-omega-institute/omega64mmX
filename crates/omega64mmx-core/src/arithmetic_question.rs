//! Receiver-side arithmetic and bitwise columns, in increasing bit order.

use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_add_mod_noop, lemma_div_pos_is_pos, lemma_fundamental_div_mod,
    lemma_fundamental_div_mod_converse, lemma_mod_bound, lemma_small_mod, lemma_mod_adds};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::mul::{lemma_mul_is_distributive_add, lemma_mul_nonnegative, lemma_mul_inequality, lemma_mul_is_commutative};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power::{lemma_pow1, pow};
#[cfg(verus_keep_ghost)]
use vstd::bits::{lemma_nat_count_ones_bound, lemma_unsigned_int_max_is_pow2_minus_1, nat_count_ones};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    Add,
    Sub,
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy)]
pub struct Column {
    pub left: bool,
    pub right: bool,
    pub incoming: bool,
    pub result: bool,
    pub outgoing: bool,
}

impl Column {
    /// Only arithmetic sound theorems also encode the carry or borrow.
    #[cfg_attr(verus_keep_ghost, verus_spec(slot =>
        ensures slot == if two_slots { self.result as int }
            else { 2 * (self.result as int) + (self.outgoing as int) },
            slot < if two_slots { 2usize } else { 4usize },
    ))]
    pub fn selected_slot(&self, two_slots: bool) -> usize {
        if two_slots {
            self.result as usize
        } else {
            2 * (self.result as usize) + (self.outgoing as usize)
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn bit_at(word: u64, index: usize) -> bool {
    (word >> index) & 1 == 1
}

pub open spec fn logical(op: Operation) -> bool {
    op != Operation::Add && op != Operation::Sub
}

pub open spec fn value(left: bool, right: bool, incoming: bool, op: Operation) -> int {
    match op {
        Operation::And => (left && right) as int,
        Operation::Or => (left || right) as int,
        Operation::Xor => (left != right) as int,
        Operation::Add => (left as int) + (right as int) + (incoming as int),
        Operation::Sub => (left as int) - (right as int) - (incoming as int),
    }
}

pub open spec fn equation(c: Column, op: Operation) -> bool {
    value(c.left, c.right, c.incoming, op) == match op {
        Operation::Add | Operation::And | Operation::Or | Operation::Xor => (c.result as int) + 2 * (c.outgoing as int),
        Operation::Sub => (c.result as int) - 2 * (c.outgoing as int),
    }
}

pub open spec fn connected(
    columns: Seq<Column>, left: u64, right: u64, expected: u64, op: Operation, index: int,
) -> bool {
    let column = columns[index];
    &&& column.left == bit_at(left, index as usize)
    &&& column.right == bit_at(right, index as usize)
    &&& column.result == bit_at(expected, index as usize)
    &&& column.incoming == (if index == 0 { false } else { columns[index - 1].outgoing })
    &&& equation(column, op)
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(c =>
    ensures c.left == left, c.right == right, c.incoming == incoming, equation(c, op),
))]
fn column(op: Operation, left: bool, right: bool, incoming: bool) -> Column {
    let result = match op {
        Operation::And => left && right,
        Operation::Or => left || right,
        Operation::Xor => left ^ right,
        Operation::Add | Operation::Sub => left ^ right ^ incoming,
    };
    let outgoing = match op {
        Operation::And | Operation::Or | Operation::Xor => false,
        Operation::Add => (left && right) || ((left || right) && incoming),
        Operation::Sub => (!left && (right || incoming)) || (right && incoming),
    };
    Column {
        left,
        right,
        incoming,
        result,
        outgoing,
    }
}

/// Return the complete column chain if every result bit agrees with the
/// independently selected word. The final column carries the overflow flag.
#[cfg_attr(verus_keep_ghost, verus_spec(trace =>
    ensures trace.is_some() ==> ({
        let columns = trace.unwrap()@;
        &&& columns.len() == 64
        &&& forall |j: int| 0 <= j < 64 ==> #[trigger]
            connected(columns, left, right, expected, op, j)
    }),
))]
pub fn columns(op: Operation, left: u64, right: u64, expected: u64) -> Option<Vec<Column>> {
    let mut columns: Vec<Column> = Vec::new();
    let mut incoming = false;
    let mut index = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant index <= 64, columns.len() == index,
            incoming == (if index == 0 { false } else { columns@[index as int - 1].outgoing }),
            forall |j: int| 0 <= j < index ==> #[trigger]
                connected(columns@, left, right, expected, op, j),
        decreases 64 - index,
    ))]
    while index < 64 {
        let c = column(
            op,
            (left >> index) & 1 == 1,
            (right >> index) & 1 == 1,
            incoming,
        );
        if c.result != ((expected >> index) & 1 == 1) {
            return None;
        }
        incoming = c.outgoing;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof_decl! { let ghost before = columns@; }
        columns.push(c);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |j: int| 0 <= j <= index implies #[trigger]
                connected(columns@, left, right, expected, op, j) by {
                if j < index {
                    assert(connected(before, left, right, expected, op, j));
                }
            }
        }
        index += 1;
    }
    Some(columns)
}

#[derive(Clone, Copy, Debug)]
pub enum Operand {
    Literal(u64),
    Prior(u64),
}

impl Operand {
    /// Keep the ordinal in a reference slot, even when its value is zero.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out == match self {
            Operand::Literal(word) => (false, word),
            Operand::Prior(row) => (true, row),
        },
    ))]
    pub fn raw(self) -> (bool, u64) {
        match self {
            Operand::Literal(word) => (false, word),
            Operand::Prior(row) => (true, row),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum GraphOp {
    Plus,
    Minus,
    Neg,
    Meet,
    Step,
    Hit,
    Dot,
    Spin,
    Mulq,
    Crt,
    Tick,
    Times,
    Quot,
    Rem,
    Div,
    Mod,
    Count,
    Eyes,
    Shell,
    Zoom,
    Cell,
    Conj,
    Shadow,
    Pinch,
    Coherence,
    Transpose,
    Plane,
    No11,
    Shl,
    Shr,
    And,
    Or,
    Xor,
}

pub struct Evaluated {
    pub operation: Operation,
    pub left: u64,
    pub right: u64,
    pub third: u64,
    pub result: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn operand_value(operand: Operand, prior: Seq<u64>) -> Option<u64> {
    match operand {
        Operand::Literal(word) => Some(word),
        Operand::Prior(row) => if row < prior.len() { Some(prior[row as int]) } else { None },
    }
}

pub open spec fn shift(op: GraphOp) -> bool {
    matches!(op, GraphOp::Shl | GraphOp::Shr)
}

pub open spec fn routed(left: bool, x: u64, d: u32) -> u64 {
    if d == 0 { x }
    else if left { (x << d) | (x >> ((64-d) as u32)) }
    else { (x >> d) | (x << ((64-d) as u32)) }
}

pub open spec fn keep(left: bool, d: u32) -> u64 {
    if left { u64::MAX << d } else { u64::MAX >> d }
}

pub open spec fn shift_bit(left:bool,x:u64,d:u32,i:u32)->bool {
    let j = if left { ((i+64-d)%64) as u32 } else { ((i+d)%64) as u32 };
    &&& ((routed(left,x,d) >> i) & 1) == ((x >> j) & 1)
    &&& (((keep(left,d) >> i) & 1) == 1) == (if left { i>=d } else { i+d<64 })
}

pub proof fn shift_wiring(left:bool,x:u64,d:u32,i:u32)
    requires d<64,i<64,
    ensures shift_bit(left,x,d,i),
{
    if d==0 {
        assert(((i+64-d)%64) as u32==i && ((i+d)%64) as u32==i);
        assert(((u64::MAX >> i)&1)==1u64) by(bit_vector) requires i<64;
        assert(u64::MAX << d == u64::MAX && u64::MAX >> d == u64::MAX)
            by(bit_vector) requires d==0;
    } else if left {
        let j=((i+64-d)%64) as u32;
        assert(j==if i>=d {(i-d) as u32} else {(i+64-d) as u32});
        assert((((u64::MAX << d) >> i)&1==1) == (i>=d))
            by(bit_vector) requires i<64,d<64;
        assert(((((x << d) | (x >> ((64-d) as u32))) >> i)&1)==((x >> j)&1))
            by(bit_vector) requires i<64,0<d<64,j==(if i>=d {(i-d) as u32} else {(i+64-d) as u32});
    } else {
        let j=((i+d)%64) as u32;
        assert(j==if i+d<64 {(i+d) as u32} else {(i+d-64) as u32});
        assert((((u64::MAX >> d) >> i)&1==1) == (i+d<64))
            by(bit_vector) requires i<64,d<64;
        assert(((((x >> d) | (x << ((64-d) as u32))) >> i)&1)==((x >> j)&1))
            by(bit_vector) requires i<64,0<d<64,j==(if i+d<64 {(i+d) as u32} else {(i+d-64) as u32});
    }
}

pub proof fn shift_result(left: bool, x: u64, d: u32)
    requires d < 64,
    ensures (routed(left,x,d) & keep(left,d)) == (if left { x << d } else { x >> d }),
{
    if d==0 {
        assert((x & (u64::MAX << d)) == x << d && (x & (u64::MAX >> d)) == x >> d)
            by(bit_vector) requires d==0;
    } else if left {
        assert((((x << d) | (x >> ((64-d) as u32))) & (u64::MAX << d)) == x << d)
            by(bit_vector) requires 0<d<64;
    } else {
        assert((((x >> d) | (x << ((64-d) as u32))) & (u64::MAX >> d)) == x >> d)
            by(bit_vector) requires 0<d<64;
    }
}

pub open spec fn product_inputs(x:u64,y:u64)->(u64,u64) {
    (x.wrapping_mul(y & 0xffffffffu64),x.wrapping_mul(y & 0xffffffff00000000u64))
}

pub proof fn product_columns(x:u64,y:u64)
    ensures ({
        let (a,b)=product_inputs(x,y);
        (a as int+b as int)%18446744073709551616int==(x as int*y as int)%18446744073709551616int
    }),
{
    let lo=y & 0xffffffffu64;
    let hi=y & 0xffffffff00000000u64;
    assert(y as int==lo as int+hi as int) by(bit_vector)
        requires lo==y & 0xffffffffu64,hi==y & 0xffffffff00000000u64;
    lemma_mul_is_distributive_add(x as int,lo as int,hi as int);
    lemma_add_mod_noop(x as int*lo as int,x as int*hi as int,18446744073709551616int);
}

pub open spec fn clock_ticks(a:u64,b:u64) -> nat
    decreases b,
{
    if b==0 {0} else {1+clock_ticks(b,(a%b) as u64)}
}

pub proof fn clock_limit(a:u64,b:u64)
    ensures clock_ticks(a,b)<=b,
    decreases b,
{
    if b>0 {
        lemma_mod_bound(a as int,b as int);
        clock_limit(b,(a%b) as u64);
    }
}

pub open spec fn tick_inputs(x:u64,y:u64)->(u64,u64)
    recommends y>0,
{
    (1,clock_ticks(y,(x%y) as u64) as u64)
}

pub proof fn tick_columns(x:u64,y:u64)
    requires y>0,
    ensures ({
        let (a,b)=tick_inputs(x,y);
        a+b==clock_ticks(x,y) && 1<=clock_ticks(x,y)<=y
    }),
{
    clock_limit(x,y);
    assert(clock_ticks(x,y)==1+clock_ticks(y,(x%y) as u64));
}

pub open spec fn division_op(op:GraphOp)->bool {
    matches!(op,GraphOp::Quot | GraphOp::Rem | GraphOp::Div | GraphOp::Mod)
}

pub open spec fn positive(op:GraphOp)->bool {
    op==GraphOp::Quot || op==GraphOp::Rem
}

pub open spec fn quotient_op(op:GraphOp)->bool {
    op==GraphOp::Quot || op==GraphOp::Div
}

pub open spec fn divides(op:GraphOp,x:u64,y:u64)->bool {
    division_op(op) && y>0 && (!positive(op) || x>0)
}

pub open spec fn division_kind(op:GraphOp)->Operation {
    if quotient_op(op) {Operation::Add} else {Operation::Sub}
}

pub open spec fn division_value(op:GraphOp,x:u64,y:u64)->int {
    let offset=positive(op) as int;
    let t=x-offset;
    if quotient_op(op) {t/(y as int)} else {t%(y as int)+offset}
}

pub open spec fn division_inputs(op:GraphOp,x:u64,y:u64)->(u64,u64) {
    let t=x-(positive(op) as int);
    let d=y as int;
    if quotient_op(op) {
        ((2*((t/2)/d)) as u64, (2*((t/2)%d)+t%2>=d) as u64)
    } else {(x,((t/d)*d) as u64)}
}

proof fn quotient_limits(t:int,y:int)
    requires 0<=t, 0<y,
    ensures 0<=t/y<=t,0<=(t/y)*y<=t,0<=t%y<y,t==(t/y)*y+t%y,
{
    lemma_fundamental_div_mod(t,y);
    lemma_mod_bound(t,y);
    lemma_div_pos_is_pos(t,y);
    lemma_mul_nonnegative(t/y,y);
    lemma_mul_inequality(1,y,t/y);
    lemma_mul_is_commutative(t/y,y);
}

proof fn halve_quotient(t:int,y:int)
    requires 0<=t, 0<y,
    ensures ({
        let lo=2*((t/2)%y)+t%2;
        let hi=2*((t/2)/y);
        &&& 0<=hi<=t && 0<=lo<=t
        &&& t/y==hi+(if lo>=y {1int} else {0int})
    }),
{
    quotient_limits(t,2);
    let h=t/2;
    quotient_limits(h,y);
    let lo=2*(h%y)+t%2;
    let hi=2*(h/y);
    assert(t==hi*y+lo) by(nonlinear_arith)
        requires t==h*2+t%2,h==(h/y)*y+h%y,lo==2*(h%y)+t%2,hi==2*(h/y);
    if lo>=y {
        assert(t==(hi+1)*y+(lo-y)) by(nonlinear_arith) requires t==hi*y+lo;
        lemma_fundamental_div_mod_converse(t,y,hi+1,lo-y);
    } else {
        lemma_fundamental_div_mod_converse(t,y,hi,lo);
    }
}

pub proof fn division_columns(op:GraphOp,x:u64,y:u64)
    requires divides(op,x,y),
    ensures ({
        let (a,b)=division_inputs(op,x,y);
        let total=if quotient_op(op) {a+b} else {a-b};
        &&& total==division_value(op,x,y)
        &&& 0<=total<=x
    }),
{
    let t=x-(positive(op) as int);
    quotient_limits(t,y as int);
    if quotient_op(op) {halve_quotient(t,y as int);}
}

pub open spec fn count_op(op:GraphOp) -> bool {
    matches!(op,GraphOp::Count | GraphOp::Eyes | GraphOp::Shell)
}

pub open spec fn count_domain(op:GraphOp,x:u64) -> bool {
    count_op(op) && (op==GraphOp::Shell ==> x<64)
}

pub open spec fn count_kind(op:GraphOp) -> Operation {
    if op==GraphOp::Eyes {Operation::Sub} else {Operation::Add}
}

pub open spec fn count_word(op:GraphOp,x:u64) -> u64 {
    match op {
        GraphOp::Eyes => (x | (x>>1u32)) & 0x0555555555555555u64,
        GraphOp::Shell => x>>3u32,
        _ => x,
    }
}

pub open spec fn count_value(op:GraphOp,x:u64) -> int {
    let n=nat_count_ones(count_word(op,x) as nat);
    if op==GraphOp::Eyes {30-n} else {n as int}
}

pub open spec fn count_inputs(op:GraphOp,x:u64) -> (u64,u64) {
    let w=count_word(op,x);
    if op==GraphOp::Eyes {(30,nat_count_ones(w as nat) as u64)}
    else {(w%2,nat_count_ones((w/2) as nat) as u64)}
}

proof fn split_count(w:u64)
    ensures nat_count_ones(w as nat) == w%2 + nat_count_ones((w/2) as nat),
{
    reveal(nat_count_ones);
}

proof fn masked(w:u64,m:u64)
    ensures nat_count_ones((w & m) as nat) <= nat_count_ones(m as nat),
    decreases m,
{
    if m!=0 {
        assert((w & m)/2 == (w/2) & (m/2) && (w & m)%2 <= m%2) by(bit_vector);
        masked(w/2,m/2);
        split_count(w & m);
        split_count(m);
    } else {
        assert(w & m == 0) by(bit_vector) requires m==0;
    }
}
proof fn eyes_bound(w:u64)
    ensures nat_count_ones(((w | (w>>1u32)) & 0x0555555555555555u64) as nat)<=30,
{
    assert(nat_count_ones(0x0555555555555555nat)==30) by(compute);
    masked(w | (w>>1u32),0x0555555555555555u64);
}

pub proof fn count_columns(op:GraphOp,x:u64)
    ensures ({
        let (a,b)=count_inputs(op,x);
        let total=if op==GraphOp::Eyes {a-b} else {a+b};
        count_value(op,x)==total && 0<=total<=64
    }),
{
    let w=count_word(op,x);
    if op==GraphOp::Eyes {
        eyes_bound(x);
    } else {
        lemma_unsigned_int_max_is_pow2_minus_1();
        lemma_nat_count_ones_bound(w as nat,64);
        split_count(w);
    }
}

pub open spec fn field_op(op:GraphOp)->bool {
    matches!(op, GraphOp::Zoom | GraphOp::Cell | GraphOp::Conj | GraphOp::Shadow)
}

pub open spec fn field_domain(op:GraphOp,x:u64,y:u64)->bool {
    match op {
        GraphOp::Zoom => y<64,
        GraphOp::Cell => x<8 && y<8,
        GraphOp::Conj => x<64 && y==0,
        GraphOp::Shadow => y==0,
        _ => false,
    }
}

pub open spec fn field_kind(op:GraphOp)->Operation {
    if op==GraphOp::Shadow {Operation::And} else {Operation::Xor}
}

pub open spec fn field_inputs(op:GraphOp,x:u64,y:u64)->(u64,u64) {
    match op {
        GraphOp::Zoom => ((x & 0xf000000000000000u64) | ((x & 0x003fffffffffffffu64)<<6u32),
            0x8000000000000000u64 | y),
        GraphOp::Cell => (x | (x<<3u32),y<<3u32),
        GraphOp::Conj => (x,x>>3u32),
        _ => (x,0x0e38e38e38e38e38u64),
    }
}

pub open spec fn field_value(op:GraphOp,x:u64,y:u64)->u64 {
    match op {
        GraphOp::Zoom => ((x & 0xf000000000000000u64) ^ 0x8000000000000000u64)
            | ((x & 0x003fffffffffffffu64)<<6u32) | y,
        GraphOp::Cell => x | ((x ^ y)<<3u32),
        GraphOp::Conj => x ^ (x>>3u32),
        _ => x & 0x0e38e38e38e38e38u64,
    }
}

pub proof fn field_columns(op:GraphOp,x:u64,y:u64)
    requires field_domain(op,x,y),
    ensures ({
        let (a,b)=field_inputs(op,x,y);
        field_value(op,x,y)==if op==GraphOp::Shadow {a & b} else {a ^ b}
    }),
{
    if op==GraphOp::Zoom {
        assert((((x & 0xf000000000000000u64) | ((x & 0x003fffffffffffffu64)<<6u32))
            ^ (0x8000000000000000u64 | y)) ==
            (((x & 0xf000000000000000u64) ^ 0x8000000000000000u64)
            | ((x & 0x003fffffffffffffu64)<<6u32) | y)) by(bit_vector) requires y<64;
    } else if op==GraphOp::Cell {
        assert(((x | (x<<3u32)) ^ (y<<3u32))==(x | ((x ^ y)<<3u32))) by(bit_vector)
            requires x<8,y<8;
    }
}

pub open spec fn matrix(op:GraphOp)->bool {
    matches!(op,GraphOp::Pinch | GraphOp::Coherence | GraphOp::Transpose)
}

pub open spec fn matrix_bit(op:GraphOp,x:u64,i:u64)->bool {
    match op {
        GraphOp::Pinch => (x>>i)&1==1 && i/8==i%8,
        GraphOp::Coherence => (x>>i)&1==1 && i/8!=i%8,
        _ => (x>>((8*(i%8)+i/8) as u64))&1==1,
    }
}

pub open spec fn transposed(x:u64,n:u64)->u64
    decreases n,
{
    if n==0 {0} else {
        let i=(n-1) as u64;
        transposed(x,i) | ((matrix_bit(GraphOp::Transpose,x,i) as u64)<<i)
    }
}

proof fn transposed_at(x:u64,n:u64,i:u64)
    requires i<64,n<=64,
    ensures ((transposed(x,n)>>i)&1==1)==(i<n && matrix_bit(GraphOp::Transpose,x,i)),
    decreases n,
{
    if n==0 { assert(((0u64>>i)&1)==0) by(bit_vector); }
    else {
        let j=(n-1) as u64;
        let z=transposed(x,j);
        let v=matrix_bit(GraphOp::Transpose,x,j) as u64;
        transposed_at(x,j,i);
        assert((((z | (v<<j))>>i)&1==1)==(((z>>i)&1==1) || (i==j && v==1)))
            by(bit_vector) requires i<64,j<64,v<=1;
    }
}

pub open spec fn matrix_input(op:GraphOp,x:u64)->u64 {
    if op==GraphOp::Transpose {transposed(x,64)} else {x}
}

pub open spec fn matrix_mask(op:GraphOp)->u64 {
    match op {
        GraphOp::Pinch=>0x8040201008040201,
        GraphOp::Coherence=>0x7fbfdfeff7fbfdfe,
        _=>u64::MAX,
    }
}

pub proof fn matrix_at(op:GraphOp,x:u64,i:u64)
    requires matrix(op),i<64,
    ensures (((matrix_input(op,x) & matrix_mask(op))>>i)&1==1)==matrix_bit(op,x,i),
{
    if op==GraphOp::Pinch {
        assert((((x & 0x8040201008040201u64)>>i)&1==1)==((x>>i)&1==1 && i/8==i%8))
            by(bit_vector) requires i<64;
    } else if op==GraphOp::Coherence {
        assert((((x & 0x7fbfdfeff7fbfdfeu64)>>i)&1==1)==((x>>i)&1==1 && i/8!=i%8))
            by(bit_vector) requires i<64;
    } else {
        transposed_at(x,64,i);
        let a=transposed(x,64);
        assert((a & u64::MAX)==a) by(bit_vector);
    }
}

pub open spec fn board_op(op: GraphOp) -> bool {
    matches!(op,GraphOp::Plane | GraphOp::No11)
}

pub open spec fn member(plane:bool,x:u64,y:u64,i:u64) -> bool {
    if plane { (i & x)==y } else { (i & (i << 1u32))==0 }
}

pub open spec fn part_bit(plane:bool,x:u64,y:u64,i:u64,a:bool) -> bool {
    if plane {
        let mask=if a {7u64} else {56u64};
        (i & x & mask)==(y & mask)
    } else {
        let mask=if a {14u64} else {48u64};
        (i & (i << 1u32) & mask)==0
    }
}

pub proof fn parts_cover(plane:bool,x:u64,y:u64,i:u64)
    requires i<64,plane ==> y<64,
    ensures member(plane,x,y,i)==(part_bit(plane,x,y,i,true) && part_bit(plane,x,y,i,false)),
{
    if plane {
        assert(((i & x)==y)==(((i & x & 7)==(y & 7)) && ((i & x & 56)==(y & 56))))
            by(bit_vector) requires i<64,y<64;
    } else {
        assert(((i & (i << 1u32))==0)==(((i & (i << 1u32) & 14)==0) && ((i & (i << 1u32) & 48)==0)))
            by(bit_vector) requires i<64;
    }
}

pub open spec fn part(plane:bool,x:u64,y:u64,a:bool,n:u64)->u64
    decreases n,
{
    if n==0 {0} else {
        let i=(n-1) as u64;
        part(plane,x,y,a,i) | ((part_bit(plane,x,y,i,a) as u64) << i)
    }
}

pub proof fn part_at(plane:bool,x:u64,y:u64,a:bool,n:u64,i:u64)
    requires i<64,n<=64,
    ensures ((part(plane,x,y,a,n)>>i)&1==1)==(i<n && part_bit(plane,x,y,i,a)),
    decreases n,
{
    if n==0 {
        assert(((0u64>>i)&1)==0) by(bit_vector);
    } else {
        let j=(n-1) as u64;
        let z=part(plane,x,y,a,j);
        let v=part_bit(plane,x,y,j,a) as u64;
        part_at(plane,x,y,a,j,i);
        assert((((z | (v<<j))>>i)&1==1)==(((z>>i)&1==1) || (i==j && v==1)))
            by(bit_vector) requires i<64,j<64,v<=1;
    }
}

pub open spec fn selected(plane:bool,x:u64,y:u64)->u64 {
    part(plane,x,y,true,64) & part(plane,x,y,false,64)
}

pub proof fn selected_at(plane:bool,x:u64,y:u64,i:u64)
    requires i<64,plane ==> y<64,
    ensures ((selected(plane,x,y)>>i)&1==1)==member(plane,x,y,i),
{
    part_at(plane,x,y,true,64,i);
    part_at(plane,x,y,false,64,i);
    parts_cover(plane,x,y,i);
    let a=part(plane,x,y,true,64);
    let b=part(plane,x,y,false,64);
    assert((((a&b)>>i)&1==1)==(((a>>i)&1==1) && ((b>>i)&1==1))) by(bit_vector);
}

pub open spec fn transition(op:GraphOp)->bool {op==GraphOp::Step || op==GraphOp::Hit}

pub open spec fn guards()->u64 {0x0802008020080200u64}
pub open spec fn difference(x:u64,z:u64)->u64 {
    (x|guards()).wrapping_sub(z)
}
pub open spec fn fits(x:u64,z:u64)->bool {
    difference(x,z)&guards()==guards()
}
pub open spec fn advanced(x:u64,y:u64,z:u64)->u64 {
    (difference(x,z)&0xf7fdff7fdff7fdffu64).wrapping_add(y)
}
pub open spec fn transition_domain(x:u64,y:u64,z:u64)->bool {
    &&& ((x&guards())|((y|z)&0xf802008020080200u64))==0
    &&& fits(x,z) ==> advanced(x,y,z)&guards()==0
}
pub open spec fn transition_value(step:bool,x:u64,y:u64,z:u64)->u64 {
    if step {
        if fits(x,z) {advanced(x,y,z)} else {x}
    } else {fits(x,z) as u64}
}
pub open spec fn transition_inputs(step:bool,x:u64,y:u64,z:u64)->(u64,u64) {
    let d=difference(x,z);
    if step {
        if fits(x,z) {(x.wrapping_sub(z),y)} else {(x,0)}
    } else {
        (((d&0x20080200u64)==0x20080200u64) as u64,
         ((d&0x0802008000000000u64)==0x0802008000000000u64) as u64)
    }
}
pub proof fn transition_columns(step:bool,x:u64,y:u64,z:u64)
    requires transition_domain(x,y,z),
    ensures ({
        let (a,b)=transition_inputs(step,x,y,z);
        let result=transition_value(step,x,y,z);
        if step {result==a.wrapping_add(b)}
        else {result==a&b && a<=1 && b<=1}
    }),
{
    let d=difference(x,z);
    assert(x&0x0802008020080200u64==0) by(bit_vector)
        requires ((x&0x0802008020080200u64)|((y|z)&0xf802008020080200u64))==0;
    if step && fits(x,z) {
        assert(d&0xf7fdff7fdff7fdffu64==x.wrapping_sub(z)) by(bit_vector)
            requires x&0x0802008020080200u64==0,
                d==(x|0x0802008020080200u64).wrapping_sub(z),
                d&0x0802008020080200u64==0x0802008020080200u64;
    } else if !step {
        assert((d&0x0802008020080200u64==0x0802008020080200u64)
            ==(d&0x20080200u64==0x20080200u64 && d&0x0802008000000000u64==0x0802008000000000u64)) by(bit_vector);
        let (a,b)=transition_inputs(step,x,y,z);
        assert((a&b)==if a==1 && b==1 {1u64} else {0u64}) by(bit_vector) requires a<=1,b<=1;
    }
}

pub open spec fn component(op:GraphOp)->bool {
    op==GraphOp::Dot || op==GraphOp::Spin || op==GraphOp::Mulq
}

pub open spec fn signed_lane(x:u64,i:u64)->int {
    let n=((x >> ((16*(3-i)) as u64))%65536) as int;
    if n>=32768 {n-65536} else {n}
}

pub open spec fn component_term(x:u64,y:u64,z:u64,conj:bool,i:u64)->int {
    let j=i^z;
    let n=signed_lane(x,i)*signed_lane(y,j);
    let reverse=i!=0 && j!=0 && (i==j || (i==2 && j==1) || (i==3 && j==2) || (i==1 && j==3));
    if reverse==(conj && i!=0) {n} else {-n}
}

pub open spec fn half_component(x:u64,y:u64,z:u64,conj:bool,i:u64)->int {
    component_term(x,y,z,conj,i) + component_term(x,y,z,conj,(i+1) as u64)
}

pub open spec fn hamilton(x:u64,y:u64,z:u64,conj:bool)->int {
    half_component(x,y,z,conj,0) + half_component(x,y,z,conj,2)
}

pub open spec fn component_inputs(x:u64,y:u64,z:u64,conj:bool)->(u64,u64) {
    (half_component(x,y,z,conj,0) as u64, half_component(x,y,z,conj,2) as u64)
}

proof fn bound_term(x:u64,y:u64,z:u64,c:bool,i:u64)
    ensures -1073741824 <= component_term(x,y,z,c,i) <= 1073741824,
{
    let a=signed_lane(x,i);
    let b=signed_lane(y,i^z);
    assert(-1073741824<=a*b<=1073741824) by(nonlinear_arith)
        requires -32768<=a<=32767, -32768<=b<=32767;
}

proof fn encode_half(n:int)
    requires -4294967296<=n<=4294967296,
    ensures (n as u64) as int==n%18446744073709551616int,
        (n as u64) as i64 as int==n,
{
    let v=n as i64;
    assert((v as u64) as i64==v && (v as u64) as i128==
        if v>=0 {v as i128} else {(v as i128+18446744073709551616i128) as i128}) by(bit_vector);
    if n>=0 {lemma_small_mod(n as nat,18446744073709551616nat);}
    else {lemma_fundamental_div_mod_converse(n,18446744073709551616int,-1,n+18446744073709551616int);}
}

pub proof fn component_columns(x:u64,y:u64,z:u64,c:bool)
    requires z<4,
    ensures ({
        let (a,b)=component_inputs(x,y,z,c);
        let w=hamilton(x,y,z,c);
        &&& -4294967296<=w<=4294967296
        &&& (a+b)%18446744073709551616int == w as u64 as int
        &&& w as u64 as i64 as int==w
    }),
{
    bound_term(x,y,z,c,0); bound_term(x,y,z,c,1);
    bound_term(x,y,z,c,2); bound_term(x,y,z,c,3);
    let a=half_component(x,y,z,c,0);
    let b=half_component(x,y,z,c,2);
    encode_half(a);
    encode_half(b);
    encode_half(a+b);
    lemma_mod_adds(a,b,18446744073709551616int);
}

pub open spec fn crt_domain(x:u64,y:u64,z:u64)->bool {
    x<3 && y<4 && z<5
}

pub open spec fn crt_sum(x:u64,y:u64,z:u64)->int {
    40*x as int + 45*y as int + 36*z as int
}

pub open spec fn crt_inputs(x:u64,y:u64,z:u64)->(u64,u64) {
    division_inputs(GraphOp::Mod,crt_sum(x,y,z) as u64,60)
}

pub proof fn crt_columns(x:u64,y:u64,z:u64)
    requires crt_domain(x,y,z),
    ensures ({
        let (a,b)=crt_inputs(x,y,z);
        &&& a==crt_sum(x,y,z) && b==(a/60)*60 && b<=a
        &&& a-b==crt_sum(x,y,z)%60 && 0<=a-b<60
        &&& (a-b)%3==x && (a-b)%4==y && (a-b)%5==z
    }),
{
    division_columns(GraphOp::Mod,crt_sum(x,y,z) as u64,60);
}

pub open spec fn computed(op: GraphOp, operation: Operation, x: u64, y: u64, z: u64) -> int {
    match op {
        GraphOp::Dot | GraphOp::Spin | GraphOp::Mulq =>
            hamilton(x,y,z,op!=GraphOp::Mulq) as u64 as int,
        GraphOp::Step | GraphOp::Hit => transition_value(op==GraphOp::Step,x,y,z) as int,
        GraphOp::Crt => crt_sum(x,y,z)%60,
        GraphOp::Tick => clock_ticks(x,y) as int,
        GraphOp::Times => (x as int*y as int)%18446744073709551616int,
        GraphOp::Quot | GraphOp::Rem | GraphOp::Div | GraphOp::Mod => division_value(op,x,y),
        GraphOp::Count | GraphOp::Eyes | GraphOp::Shell => count_value(op,x),
        GraphOp::Zoom | GraphOp::Cell | GraphOp::Conj | GraphOp::Shadow =>
            field_value(op,x,y) as int,
        GraphOp::Pinch | GraphOp::Coherence | GraphOp::Transpose =>
            (matrix_input(op,x) & matrix_mask(op)) as int,
        GraphOp::Plane | GraphOp::No11 => selected(op==GraphOp::Plane,x,y) as int,
        GraphOp::Shl => (x << (y as u32)) as int,
        GraphOp::Shr => (x >> (y as u32)) as int,
        _ => match operation {
            Operation::And => (x & y) as int,
            Operation::Or => (x | y) as int,
            Operation::Xor => (x ^ y) as int,
            Operation::Add => (x as int + y as int) % 0x10000000000000000int,
            Operation::Sub => (x as int - y as int) % 0x10000000000000000int,
        }
    }
}

pub open spec fn graph_value(
    op: GraphOp, x: Operand, y: Operand, z: Operand, prior: Seq<u64>,
) -> Option<(Operation, u64, u64, u64)> {
    if !transition(op) && op!=GraphOp::Crt && op!=GraphOp::Spin && op!=GraphOp::Mulq && z!=Operand::Literal(0) {None} else {match (operand_value(x, prior), operand_value(y, prior), operand_value(z, prior)) {
        (Some(x_value), Some(y_value), Some(z_value)) => match op {
            GraphOp::Dot | GraphOp::Spin | GraphOp::Mulq => if z_value<4 {
                Some((Operation::Add,x_value,y_value,z_value))
            } else {None},
            GraphOp::Step | GraphOp::Hit => if transition_domain(x_value,y_value,z_value) {
                Some((if op==GraphOp::Step {Operation::Add} else {Operation::And},x_value,y_value,z_value))
            } else {None},
            GraphOp::Crt => if crt_domain(x_value,y_value,z_value) {
                Some((Operation::Sub,x_value,y_value,z_value))
            } else {None},
            GraphOp::Tick => if y_value>0 {Some((Operation::Add,x_value,y_value,0))} else {None},
            GraphOp::Times => Some((Operation::Add,x_value,y_value,0)),
            GraphOp::Quot | GraphOp::Rem | GraphOp::Div | GraphOp::Mod =>
                if divides(op,x_value,y_value) { Some((division_kind(op),x_value,y_value,0)) }
                else { None },
            GraphOp::Count | GraphOp::Eyes | GraphOp::Shell =>
                if count_domain(op,x_value) && y==Operand::Literal(0) {
                    Some((count_kind(op),x_value,0,0))
                } else {None},
            GraphOp::Zoom | GraphOp::Cell | GraphOp::Conj | GraphOp::Shadow =>
                if field_domain(op,x_value,y_value) &&
                    (!(op==GraphOp::Conj || op==GraphOp::Shadow) || y==Operand::Literal(0)) {
                    Some((field_kind(op),x_value,y_value,0))
                } else { None },
            GraphOp::Pinch | GraphOp::Coherence | GraphOp::Transpose =>
                if y==Operand::Literal(0) {Some((Operation::And,x_value,0,0))} else {None},
            GraphOp::Plane => if x_value<64 && y_value<64 && x_value & y_value==y_value {
                Some((Operation::And,x_value,y_value,0))
            } else { None },
            GraphOp::No11 => if x==Operand::Literal(0) && y==Operand::Literal(0) {
                Some((Operation::And,0,0,0))
            } else { None },
            GraphOp::Shl | GraphOp::Shr => if y_value<64 {
                Some((Operation::And, x_value, y_value,0))
            } else { None },
            GraphOp::Meet | GraphOp::And => Some((Operation::And, x_value, y_value,0)),
            GraphOp::Or => Some((Operation::Or, x_value, y_value,0)),
            GraphOp::Xor => Some((Operation::Xor, x_value, y_value,0)),
            GraphOp::Plus => Some((Operation::Add, x_value, y_value,0)),
            GraphOp::Minus => Some((Operation::Sub, x_value, y_value,0)),
            GraphOp::Neg => if matches!(y, Operand::Literal(0)) {
                Some((Operation::Sub, 0, x_value,0))
            } else {
                None
            },
        },
        _ => None,
    }}
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == operand_value(operand, prior@),
))]
fn resolve(operand: Operand, prior: &[u64]) -> Option<u64> {
    match operand {
        Operand::Literal(word) => Some(word),
        Operand::Prior(row) if row < prior.len() as u64 => Some(prior[row as usize]),
        Operand::Prior(_) => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.0==part(plane,x,y,true,64),out.1==part(plane,x,y,false,64),
))]
pub fn board_parts(plane:bool,x:u64,y:u64)->(u64,u64) {
    let mut a=0u64;
    let mut b=0u64;
    let mut i=0u64;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=64,a==part(plane,x,y,true,i),b==part(plane,x,y,false,i),
        decreases 64-i,
    ))]
    while i<64 {
        let (p,q) = if plane {
            ((i & x & 7)==(y & 7), (i & x & 56)==(y & 56))
        } else {
            let adjacent=i & (i << 1);
            (adjacent & 14==0, adjacent & 48==0)
        };
        a |= (p as u64) << i;
        b |= (q as u64) << i;
        i += 1;
    }
    (a,b)
}

/// Resolve only already consumed rows and compute the wrapping result.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures out.0==matrix_input(op,x),out.1==matrix_mask(op),
))]
pub fn matrix_parts(op: GraphOp, x: u64) -> (u64, u64) {
    match op {
        GraphOp::Pinch => (x, 0x8040201008040201),
        GraphOp::Coherence => (x, 0x7fbfdfeff7fbfdfe),
        GraphOp::Transpose => {
            let mut word = 0u64;
            let mut i = 0u64;
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant i<=64,word==transposed(x,i),
                decreases 64-i,
            ))]
            while i < 64 {
                let source = 8 * (i % 8) + i / 8;
                let bit = (x >> source) & 1;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(bit<=1) by(bit_vector) requires bit==(x>>source)&1;
                    assert((matrix_bit(GraphOp::Transpose,x,i) as u64)==bit);
                    assert(transposed(x,(i+1) as u64)==word | (bit<<i));
                }
                word |= bit << i;
                i += 1;
            }
            (word, u64::MAX)
        }
        _ => (x, u64::MAX),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures out as nat==clock_ticks(x,y),
))]
fn clock(x: u64, y: u64) -> u64 {
    let mut a = x;
    let mut b = y;
    let mut n = 0u64;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant n+clock_ticks(a,b)==clock_ticks(x,y),
        decreases b,
    ))]
    while b != 0 {
        let r = a % b;
        #[cfg(verus_keep_ghost)]
        proof! {
            clock_limit(x,y);
            lemma_mod_bound(a as int,b as int);
            assert(clock_ticks(a,b)==1+clock_ticks(b,r));
        }
        n += 1;
        a = b;
        b = r;
    }
    n
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures out==product_inputs(x,y),
))]
pub fn product_parts(x: u64, y: u64) -> (u64, u64) {
    (x.wrapping_mul(y & 0xffffffff), x.wrapping_mul(y & 0xffffffff00000000))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires y>0,
    ensures out==tick_inputs(x,y),
))]
pub fn tick_parts(x: u64, y: u64) -> (u64, u64) {
    (1, clock(y, x % y))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires divides(op,x,y),
    ensures out==division_inputs(op,x,y),
))]
pub fn division_parts(op: GraphOp, x: u64, y: u64) -> (u64, u64) {
    let t = if matches!(op, GraphOp::Quot | GraphOp::Rem) { x - 1 } else { x };
    if matches!(op, GraphOp::Quot | GraphOp::Div) {
        #[cfg(verus_keep_ghost)]
        proof! { halve_quotient(t as int,y as int); }
        let half = t / 2;
        (2 * (half / y), (2 * (half % y) + t % 2 >= y) as u64)
    } else {
        #[cfg(verus_keep_ghost)]
        proof! { quotient_limits(t as int,y as int); }
        (x, (t / y) * y)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(n =>
    ensures n as nat == nat_count_ones(w as nat), n<=64,
))]
fn population(w: u64) -> u64
{
    #[cfg(verus_keep_ghost)]
    proof! { lemma_unsigned_int_max_is_pow2_minus_1(); lemma_nat_count_ones_bound(w as nat,64); }
    let mut v = w;
    let mut sum = 0u64;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant sum + nat_count_ones(v as nat) == nat_count_ones(w as nat),
            nat_count_ones(w as nat)<=64,
        decreases v,
    ))]
    while v != 0 {
        #[cfg(verus_keep_ghost)]
        proof! { split_count(v); }
        sum += v % 2;
        v /= 2;
    }
    #[cfg(verus_keep_ghost)]
    proof! { reveal(nat_count_ones); }
    sum
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures out==count_inputs(op,x),
))]
pub fn count_parts(op: GraphOp, x: u64) -> (u64, u64)
{
    if matches!(op, GraphOp::Eyes) {
        (30, population((x | (x >> 1)) & 0x0555555555555555))
    } else {
        let w = if matches!(op, GraphOp::Shell) { x >> 3 } else { x };
        (w % 2, population(w / 2))
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures out==field_inputs(op,x,y),
))]
pub fn field_parts(op: GraphOp, x: u64, y: u64) -> (u64, u64) {
    match op {
        GraphOp::Zoom => ((x & 0xf000000000000000) | ((x & 0x003fffffffffffff) << 6),
            0x8000000000000000 | y),
        GraphOp::Cell => (x | (x << 3), y << 3),
        GraphOp::Conj => (x, x >> 3),
        _ => (x, 0x0e38e38e38e38e38),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(v =>
    requires i<4,
    ensures v as int==signed_lane(x,i), -32768<=v<=32767,
))]
fn lane(x: u64, i: u64) -> i64 {
    let n = (x >> (16 * (3 - i))) % 65536;
    if n >= 32768 { n as i64 - 65536 } else { n as i64 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(v =>
    requires z<4, i<4,
    ensures v as int==component_term(x,y,z,c,i), -1073741824<=v<=1073741824,
))]
fn term(x: u64, y: u64, z: u64, c: bool, i: u64) -> i64 {
    let j = i ^ z;
    #[cfg(verus_keep_ghost)]
    proof! { assert(j<4) by(bit_vector) requires i<4,z<4,j==i^z; }
    let a = lane(x, i);
    let b = lane(y, j);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(-1073741824<=a*b<=1073741824) by(nonlinear_arith)
            requires -32768<=a<=32767,-32768<=b<=32767;
    }
    let n = a * b;
    let reverse = i != 0 && j != 0 && (i == j || (i == 2 && j == 1)
        || (i == 3 && j == 2) || (i == 1 && j == 3));
    if reverse == (c && i != 0) { n } else { -n }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires z<4,
    ensures out==component_inputs(x,y,z,c),
))]
pub fn component_parts(x: u64, y: u64, z: u64, c: bool) -> (u64, u64) {
    let a = term(x, y, z, c, 0) + term(x, y, z, c, 1);
    let b = term(x, y, z, c, 2) + term(x, y, z, c, 3);
    (a as u64, b as u64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires crt_domain(x,y,z),
    ensures out==crt_inputs(x,y,z),
))]
pub fn crt_parts(x: u64, y: u64, z: u64) -> (u64, u64) {
    division_parts(GraphOp::Mod, 40 * x + 45 * y + 36 * z, 60)
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid =>
    ensures valid==transition_domain(x,y,z),
))]
fn valid_transition(x: u64, y: u64, z: u64) -> bool {
    let guard = 0x0802008020080200u64;
    if (x & guard) | ((y | z) & 0xf802008020080200) != 0 { return false; }
    let d = (x | guard).wrapping_sub(z);
    // A miss precedes the overflow check in the other lanes.
    d & guard != guard || (d & 0xf7fdff7fdff7fdff).wrapping_add(y) & guard == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==transition_inputs(step,x,y,z),
))]
pub fn transition_parts(step: bool, x: u64, y: u64, z: u64) -> (u64, u64) {
    let guard = 0x0802008020080200u64;
    let d = (x | guard).wrapping_sub(z);
    if step {
        if d & guard == guard { (x.wrapping_sub(z), y) } else { (x, 0) }
    } else {
        let lo = 0x20080200u64;
        let hi = 0x0802008000000000u64;
        ((d & lo == lo) as u64, (d & hi == hi) as u64)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires transition_domain(x,y,z),
    ensures out==transition_value(step,x,y,z),
))]
fn transition_word(step: bool, x: u64, y: u64, z: u64) -> u64 {
    let (a, b) = transition_parts(step, x, y, z);
    #[cfg(verus_keep_ghost)]
    proof! { transition_columns(step,x,y,z); }
    if step { a.wrapping_add(b) } else { a & b }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn in_domain(op:GraphOp,x:u64,y:u64,z:u64)->bool {
    &&& transition(op) ==> transition_domain(x,y,z)
    &&& component(op) ==> z<4
    &&& op==GraphOp::Crt ==> crt_domain(x,y,z)
    &&& op==GraphOp::Tick ==> y>0
    &&& division_op(op) ==> divides(op,x,y)
    &&& count_op(op) ==> count_domain(op,x)
    &&& field_op(op) ==> field_domain(op,x,y)
    &&& shift(op) ==> y<64
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == graph_value(op,x,y,z,prior@),
        out.is_some() ==> in_domain(op,out.unwrap().1,out.unwrap().2,out.unwrap().3),
))]
fn inputs(op: GraphOp, x: Operand, y: Operand, z: Operand, prior: &[u64])
    -> Option<(Operation, u64, u64, u64)>
{
    if !matches!(op, GraphOp::Step | GraphOp::Hit | GraphOp::Crt | GraphOp::Spin | GraphOp::Mulq) && !matches!(z, Operand::Literal(0)) { return None; }
    let third = resolve(z, prior)?;
    let x_value = resolve(x, prior)?;
    let y_value = resolve(y, prior)?;
    let (operation, left, right) = match op {
        GraphOp::Dot | GraphOp::Spin | GraphOp::Mulq => {
            if third >= 4 { return None; }
            (Operation::Add, x_value, y_value)
        }
        GraphOp::Step | GraphOp::Hit => {
            if !valid_transition(x_value, y_value, third) { return None; }
            let kind = if matches!(op, GraphOp::Step) { Operation::Add } else { Operation::And };
            (kind, x_value, y_value)
        }
        GraphOp::Crt if x_value < 3 && y_value < 4 && third < 5 => (Operation::Sub, x_value, y_value),
        GraphOp::Crt => return None,
        GraphOp::Tick if y_value == 0 => return None,
        GraphOp::Tick | GraphOp::Times => (Operation::Add, x_value, y_value),
        GraphOp::Quot | GraphOp::Rem | GraphOp::Div | GraphOp::Mod => {
            if y_value == 0 || matches!(op, GraphOp::Quot | GraphOp::Rem) && x_value == 0 {
                return None;
            }
            let kind = if matches!(op, GraphOp::Quot | GraphOp::Div) {
                Operation::Add
            } else {
                Operation::Sub
            };
            (kind, x_value, y_value)
        }
        GraphOp::Count | GraphOp::Eyes | GraphOp::Shell => {
            if !matches!(y, Operand::Literal(0)) || matches!(op, GraphOp::Shell) && x_value >= 64 {
                return None;
            }
            let kind = if matches!(op, GraphOp::Eyes) { Operation::Sub } else { Operation::Add };
            (kind, x_value, 0)
        }
        GraphOp::Zoom if y_value < 64 => (Operation::Xor, x_value, y_value),
        GraphOp::Cell if x_value < 8 && y_value < 8 => (Operation::Xor, x_value, y_value),
        GraphOp::Conj if x_value < 64 && matches!(y, Operand::Literal(0)) =>
            (Operation::Xor, x_value, 0),
        GraphOp::Shadow if matches!(y, Operand::Literal(0)) => (Operation::And, x_value, 0),
        GraphOp::Zoom | GraphOp::Cell | GraphOp::Conj | GraphOp::Shadow => return None,
        GraphOp::Pinch | GraphOp::Coherence | GraphOp::Transpose => {
            if !matches!(y, Operand::Literal(0)) { return None; }
            (Operation::And, x_value, 0)
        }
        GraphOp::Plane => {
            if x_value >= 64 || y_value >= 64 || x_value & y_value != y_value { return None; }
            (Operation::And, x_value, y_value)
        }
        GraphOp::No11 => {
            if !matches!(x, Operand::Literal(0)) || !matches!(y, Operand::Literal(0)) { return None; }
            (Operation::And, 0, 0)
        }
        GraphOp::Shl | GraphOp::Shr => {
            if y_value >= 64 { return None; }
            (Operation::And, x_value, y_value)
        }
        GraphOp::Meet | GraphOp::And => (Operation::And, x_value, y_value),
        GraphOp::Or => (Operation::Or, x_value, y_value),
        GraphOp::Xor => (Operation::Xor, x_value, y_value),
        GraphOp::Plus => (Operation::Add, x_value, y_value),
        GraphOp::Minus => (Operation::Sub, x_value, y_value),
        GraphOp::Neg if matches!(y, Operand::Literal(0)) => (Operation::Sub, 0, x_value),
        GraphOp::Neg => return None,
    };
    Some((operation, left, right, third))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires z<4,
    ensures out==hamilton(x,y,z,c) as u64,
))]
fn component_word(x: u64, y: u64, z: u64, c: bool) -> u64 {
    let (a, b) = component_parts(x, y, z, c);
    #[cfg(verus_keep_ghost)]
    proof! { component_columns(x,y,z,c); }
    a.wrapping_add(b)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires divides(op,x,y),
    ensures out as int == division_value(op,x,y),
))]
fn division_word(op: GraphOp, x: u64, y: u64) -> u64 {
    let (a, b) = division_parts(op, x, y);
    #[cfg(verus_keep_ghost)]
    proof! { division_columns(op,x,y); }
    if matches!(op, GraphOp::Quot | GraphOp::Div) { a + b } else { a - b }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires crt_domain(x,y,z),
    ensures out as int == crt_sum(x,y,z)%60,
))]
fn crt_word(x: u64, y: u64, z: u64) -> u64 {
    let (a, b) = crt_parts(x, y, z);
    #[cfg(verus_keep_ghost)]
    proof! { crt_columns(x,y,z); }
    a - b
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires in_domain(op,left,right,third),
    ensures out as int == computed(op,operation,left,right,third),
))]
fn compute(op: GraphOp, operation: Operation, left: u64, right: u64, third: u64) -> u64 {
    match op {
        GraphOp::Dot | GraphOp::Spin | GraphOp::Mulq => {
            component_word(left, right, third, !matches!(op, GraphOp::Mulq))
        }
        GraphOp::Step | GraphOp::Hit =>
            transition_word(matches!(op, GraphOp::Step), left, right, third),
        GraphOp::Crt => crt_word(left, right, third),
        GraphOp::Times => left.wrapping_mul(right),
        GraphOp::Tick => clock(left, right),
        GraphOp::Quot | GraphOp::Rem | GraphOp::Div | GraphOp::Mod =>
            division_word(op, left, right),
        GraphOp::Count | GraphOp::Eyes | GraphOp::Shell => {
            let (a, b) = count_parts(op, left);
            #[cfg(verus_keep_ghost)]
            proof! { count_columns(op,left); }
            if matches!(op, GraphOp::Eyes) { a - b } else { a + b }
        }
        GraphOp::Zoom | GraphOp::Cell | GraphOp::Conj | GraphOp::Shadow => {
            let (a, b) = field_parts(op, left, right);
            #[cfg(verus_keep_ghost)]
            proof! { field_columns(op,left,right); }
            if matches!(op, GraphOp::Shadow) { a & b } else { a ^ b }
        }
        GraphOp::Pinch | GraphOp::Coherence | GraphOp::Transpose => {
            let (input, mask) = matrix_parts(op, left);
            input & mask
        }
        GraphOp::Plane | GraphOp::No11 => {
            let (low, high) = board_parts(matches!(op, GraphOp::Plane), left, right);
            low & high
        }
        GraphOp::Shl => left << (right as u32),
        GraphOp::Shr => left >> (right as u32),
        _ => match operation {
            Operation::And => left & right,
            Operation::Or => left | right,
            Operation::Xor => left ^ right,
            Operation::Add => left.wrapping_add(right),
            Operation::Sub => left.wrapping_sub(right),
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() == graph_value(op, x, y, z, prior@).is_some(),
        out.is_some() ==> {
            let value = out.unwrap();
            &&& graph_value(op, x, y, z, prior@) == Some((value.operation, value.left, value.right, value.third))
            &&& value.result as int == computed(op,value.operation,value.left,value.right,value.third)
        },
))]
pub fn evaluate(op: GraphOp, x: Operand, y: Operand, z: Operand, prior: &[u64]) -> Option<Evaluated> {
    let (operation, left, right, third) = inputs(op, x, y, z, prior)?;
    let result = compute(op, operation, left, right, third);
    Some(Evaluated {
        operation,
        left,
        right,
        third,
        result,
    })
}

pub const THEOREM: [u8; 8] = [b't', b'h', b'e', b'o', b'r', b'e', b'm', b' '];
pub const WITNESS: [u8; 8] = [b'_', b'w', b'i', b't', b'n', b'e', b's', b's'];
pub const SOUND: [u8; 6] = [b'_', b's', b'o', b'u', b'n', b'd'];
pub const BOARD: [u8; 9] = [b':', b' ', b'$', b' ', b'b', b'o', b'a', b'r', b'd'];
pub const IMPLIES: [u8; 12] = [
    b' ', b'$', b' ', b'>', b' ', b'$', b' ', b'b', b'o', b'a', b'r', b'd',
];
pub const OK: [u8; 3] = [b' ', b'o', b'k'];
pub const BAD: [u8; 4] = [b' ', b'b', b'a', b'd'];

#[cfg(verus_keep_ghost)]
verus! {
// Export the spellings of the executable constants to the MM0 reader.
pub proof fn statement_tokens()
    ensures
        THEOREM@ == seq![116u8,104u8,101u8,111u8,114u8,101u8,109u8,32u8],
        WITNESS@ == seq![95u8,119u8,105u8,116u8,110u8,101u8,115u8,115u8],
        SOUND@ == seq![95u8,115u8,111u8,117u8,110u8,100u8],
        BOARD@ == seq![58u8,32u8,36u8,32u8,98u8,111u8,97u8,114u8,100u8],
        IMPLIES@ == seq![32u8,36u8,32u8,62u8,32u8,36u8,32u8,98u8,111u8,97u8,114u8,100u8],
        OK@ == seq![32u8,111u8,107u8],
        BAD@ == seq![32u8,98u8,97u8,100u8],
{
    assert(ext_equal(THEOREM@,seq![116u8,104u8,101u8,111u8,114u8,101u8,109u8,32u8]));
    assert(ext_equal(WITNESS@,seq![95u8,119u8,105u8,116u8,110u8,101u8,115u8,115u8]));
    assert(ext_equal(SOUND@,seq![95u8,115u8,111u8,117u8,110u8,100u8]));
    assert(ext_equal(BOARD@,seq![58u8,32u8,36u8,32u8,98u8,111u8,97u8,114u8,100u8]));
    assert(ext_equal(IMPLIES@,seq![32u8,36u8,32u8,62u8,32u8,36u8,32u8,98u8,111u8,97u8,114u8,100u8]));
    assert(ext_equal(OK@,seq![32u8,111u8,107u8]));
    assert(ext_equal(BAD@,seq![32u8,98u8,97u8,100u8]));
}

pub open spec fn premise(n: int) -> Seq<u8>
    decreases n,
{
    if n <= 0 { Seq::empty() } else { premise(n - 1) + OK@ }
}

pub open spec fn header(name: Seq<u8>, witness: bool) -> Seq<u8> {
    THEOREM@ + name + (if witness { WITNESS@ } else { SOUND@ }) + BOARD@
}

pub open spec fn family(op: Operation, witness: bool) -> Seq<u8> {
    if op == Operation::And { seq![109u8,101u8,101u8,116u8] }
    else if op == Operation::Or { seq![117u8,110u8,105u8,111u8,110u8] }
    else if op == Operation::Xor { seq![120u8,111u8,114u8] }
    else if witness { seq![115u8,117u8,109u8] }
    else if op == Operation::Add { seq![97u8,100u8,100u8] }
    else { seq![115u8,117u8,98u8] }
}

pub open spec fn slot(chosen: bool) -> Seq<u8> {
    if chosen { OK@ } else { BAD@ }
}

pub open spec fn cell_digits(c: Column, op: Operation) -> Seq<u8> {
    let pair = seq![(48+c.left as int) as u8,(48+c.right as int) as u8];
    if logical(op) { pair } else { pair + seq![(48+c.incoming as int) as u8] }
}

pub open spec fn cell(c: Column, op: Operation, witness: bool) -> Seq<u8> {
    let digits = cell_digits(c,op);
    let r = c.result;
    let f = c.outgoing;
    let args = if witness || logical(op) { slot(!r) + slot(r) } else {
        slot(!r && !f) + slot(!r && f) + slot(r && !f) + slot(r && f)
    };
    seq![32u8,40u8,32u8] + family(op,witness) + digits + args + seq![32u8,41u8]
}

pub open spec fn board(cs: Seq<Column>, op: Operation, witness: bool, n: int) -> Seq<u8>
    decreases n,
{
    if n <= 0 { Seq::empty() }
    else { board(cs,op,witness,n-1) + cell(cs[n-1],op,witness) }
}

pub open spec fn line(name: Seq<u8>, cs: Seq<Column>, op: Operation, w: bool) -> Seq<u8> {
    header(name,w) + premise(64) + IMPLIES@ + board(cs,op,w,64) + seq![32u8,36u8,59u8,10u8]
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(binary =>
    ensures binary == logical(op),
        final(out)@ == old(out)@ + family(op,witness) + cell_digits(c,op),
))]
fn emit_operator(out: &mut Vec<u8>, c: Column, op: Operation, witness: bool) -> bool {
    let binary = match op {
        Operation::And => { out.extend_from_slice(&[b'm', b'e', b'e', b't']); true }
        Operation::Or => { out.extend_from_slice(&[b'u', b'n', b'i', b'o', b'n']); true }
        Operation::Xor => { out.extend_from_slice(&[b'x', b'o', b'r']); true }
        _ if witness => { out.extend_from_slice(&[b's', b'u', b'm']); false }
        Operation::Add => { out.extend_from_slice(&[b'a', b'd', b'd']); false }
        Operation::Sub => { out.extend_from_slice(&[b's', b'u', b'b']); false }
    };
    out.extend_from_slice(&[b'0' + c.left as u8, b'0' + c.right as u8]);
    if !binary {
        out.push(b'0' + c.incoming as u8);
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(out@,old(out)@ + family(op,witness) + cell_digits(c,op))); }
    binary
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(out)@ == old(out)@ + cell(c,op,witness),
))]
fn emit_cell(out: &mut Vec<u8>, c: Column, op: Operation, witness: bool) {
    out.extend_from_slice(&[b' ', b'(', b' ']);
    let binary = emit_operator(out, c, op, witness);
    let short = witness || binary;
    let selected = c.selected_slot(short);
    emit_slot(out, selected == 0);
    emit_slot(out, selected == 1);
    if !short {
        emit_slot(out, selected == 2);
        emit_slot(out, selected == 3);
    }
    out.extend_from_slice(&[b' ', b')']);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((selected==0)==(!c.result && (short || !c.outgoing)));
        assert((selected==1)==(if short {c.result} else {!c.result && c.outgoing}));
        assert(ext_equal(out@,old(out)@+cell(c,op,witness)));
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(out)@ == old(out)@ + slot(chosen),
))]
fn emit_slot(out: &mut Vec<u8>, chosen: bool) {
    if chosen {
        out.extend_from_slice(&OK);
    } else {
        out.extend_from_slice(&BAD);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(bytes =>
    requires cs.len() == 64,
    ensures bytes@ == line(name@,cs@,op,w),
))]
fn theorem(name: &[u8], cs: &[Column], op: Operation, w: bool) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&THEOREM);
    out.extend_from_slice(name);
    if w {
        out.extend_from_slice(&WITNESS);
    } else {
        out.extend_from_slice(&SOUND);
    }
    out.extend_from_slice(&BOARD);
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 64, out@ == header(name@,w) + premise(i as int),
        decreases 64-i,
    ))]
    while i < 64 {
        out.extend_from_slice(&OK);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(premise(i+1)==premise(i as int)+OK@);
            assert(ext_equal(out@,header(name@,w) + premise(i+1)));
        }
        i += 1;
    }
    out.extend_from_slice(&IMPLIES);
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! { let ghost prefix = out@; }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= 64, cs.len()==64, out@ == prefix + board(cs@,op,w,j as int),
        decreases 64-j,
    ))]
    while j < 64 {
        emit_cell(&mut out, cs[j], op, w);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(board(cs@,op,w,j+1)==board(cs@,op,w,j as int)+cell(cs@[j as int],op,w));
            assert(ext_equal(out@,prefix + board(cs@,op,w,j+1)));
        }
        j += 1;
    }
    out.extend_from_slice(&[b' ', b'$', b';', b'\n']);
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(out@,line(name@,cs@,op,w)));}
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairError {
    Name,
    Arithmetic,
    Difference { witness: bool, at: usize },
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn valid_name(bytes: Seq<u8>) -> bool {
    &&& bytes.len()>0
    &&& forall |i:int| 0<=i<bytes.len() ==> ({
        let b=#[trigger] bytes[i];
        97<=b<=122 || (i>0 && (48<=b<=57 || b==95))
    })
}

pub open spec fn bound_pair(
    target: Seq<u8>, n: usize, name: Seq<u8>, op: Operation, x: u64, y: u64, z: u64,
) -> bool {
    &&& valid_name(name)
    &&& n <= target.len()
    &&& exists |cs: Seq<Column>| {
        &&& cs.len() == 64
        &&& forall |j: int| 0 <= j < 64 ==> #[trigger] connected(cs,x,y,z,op,j)
        &&& target.take(n as int) == #[trigger] line(name,cs,op,true) + line(name,cs,op,false)
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start<=target.len(),
    ensures r.is_ok() ==> start<=r.unwrap()<=target.len()
        && target@.subrange(start as int,r.unwrap() as int)==expected@,
        r.is_err() ==> match r.unwrap_err() {
            PairError::Name | PairError::Arithmetic => false,
            PairError::Difference {witness: w, at} => {
                &&& w==witness && start<=at<=target.len() && at-start<expected.len()
                &&& target@.subrange(start as int,at as int)==expected@.take(at-start)
                &&& at==target.len() || target@[at as int]!=expected@[at-start]
            }
        },
))]
fn match_line(
    target: &[u8],
    start: usize,
    expected: &[u8],
    witness: bool,
) -> Result<usize, PairError> {
    let end = start + expected.len().min(target.len() - start);
    let (_, tail) = target.split_at(start);
    let (bytes, _) = tail.split_at(end - start);
    if let Some(i) = crate::mismatch(expected, bytes) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(i<expected.len());
            assert(ext_equal(target@.subrange(start as int,start+i),expected@.take(i as int)));
            if start+i<target.len() {assert(i<bytes.len());}
        }
        return Err(PairError::Difference {
            witness,
            at: start + i,
        });
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(target@.subrange(start as int,end as int),expected@));}
    Ok(end)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == valid_name(bytes@),
))]
pub fn is_name(bytes: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=bytes.len(),
            forall |k:int| 0<=k<i ==> ({
                let b=#[trigger] bytes@[k];
                97<=b<=122 || (k>0 && (48<=b<=57 || b==95))
            }),
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if !((b'a' <= b && b <= b'z') || (i > 0 && ((b'0' <= b && b <= b'9') || b == b'_'))) {
            return false;
        }
        i += 1;
    }
    i > 0
}

/// Match exactly one witness/sound pair. A following pair starts at the returned offset.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> bound_pair(target@,r.unwrap(),name@,op,x,y,z),
        r.is_err() ==> match r.unwrap_err() {
            PairError::Name | PairError::Arithmetic => true,
            PairError::Difference {at,..} => at<=target.len(),
        },
))]
pub fn match_pair(
    target: &[u8],
    name: &[u8],
    op: Operation,
    x: u64,
    y: u64,
    z: u64,
) -> Result<usize, PairError> {
    if !is_name(name) {
        return Err(PairError::Name);
    }
    let Some(cs) = columns(op, x, y, z) else {
        return Err(PairError::Arithmetic);
    };
    let a = theorem(name, &cs, op, true);
    let middle = match_line(target, 0, &a, true)?;
    let b = theorem(name, &cs, op, false);
    let end = match_line(target, middle, &b, false)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(target@.take(end as int),a@+b@));
        assert(bound_pair(target@,end,name@,op,x,y,z));
    }
    Ok(end)
}

#[derive(Clone, Copy)]
pub struct Question<'a> {
    pub name: &'a [u8],
    pub op: Operation,
    pub left: u64,
    pub right: u64,
    pub result: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub enum TargetError {
    InvalidGenesis,
    Genesis(usize),
    Empty,
    Pair {
        row: usize,
        start: usize,
        error: PairError,
    },
    Trailing(usize),
}

#[cfg(verus_keep_ghost)]
verus! {
// end counts bytes from the beginning of the same immutable target.
pub open spec fn through(target: Seq<u8>, genesis: Seq<u8>, qs: Seq<Question>, n: int, end: usize) -> bool
    decreases n,
{
    &&& 0<=n<=qs.len()
    &&& end<=target.len()
    &&& if n==0 {
        end==genesis.len() && target.take(end as int)==genesis
    } else {
        let q=qs[n-1];
        exists |start:usize| start<=end && through(target,genesis,qs,n-1,start)
            && #[trigger] bound_pair(target.skip(start as int),(end-start) as usize,q.name@,q.op,q.left,q.right,q.result)
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> 0<qs.len() && r.unwrap()==qs.len() &&
        genesis.len()>0 && genesis@[genesis.len()-1]==10 &&
        through(target@,genesis@,qs@,qs.len() as int,target.len()),
        r.is_err() ==> match r.unwrap_err() {
            TargetError::Pair {row,start,error} => row<qs.len() &&
                through(target@,genesis@,qs@,row as int,start) &&
                match error {
                    PairError::Name | PairError::Arithmetic => true,
                    PairError::Difference{at,..} => start+at<=target.len(),
                },
            TargetError::Trailing(end) => end<target.len() &&
                through(target@,genesis@,qs@,qs.len() as int,end),
            _ => true,
        },
))]
pub fn match_target(genesis: &[u8], qs: &[Question], target: &[u8]) -> Result<usize, TargetError> {
    if genesis.is_empty() || genesis[genesis.len() - 1] != b'\n' {
        return Err(TargetError::InvalidGenesis);
    }
    if qs.is_empty() {
        return Err(TargetError::Empty);
    }
    let mut offset = genesis.len().min(target.len());
    let (prefix, _) = target.split_at(offset);
    if let Some(at) = crate::mismatch(genesis, prefix) {
        return Err(TargetError::Genesis(at));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(target@.take(offset as int),genesis@));
        assert(through(target@,genesis@,qs@,0,offset));
    }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=qs.len(),offset<=target.len(),through(target@,genesis@,qs@,i as int,offset),
        decreases qs.len()-i,
    ))]
    while i < qs.len() {
        let q = qs[i];
        let (_, tail) = target.split_at(offset);
        let size = match match_pair(tail, q.name, q.op, q.left, q.right, q.result) {
            Ok(len) => len,
            Err(error) => {
                return Err(TargetError::Pair {
                    row: i,
                    start: offset,
                    error,
                })
            }
        };
        let end = offset + size;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bound_pair(target@.skip(offset as int),(end-offset) as usize,q.name@,q.op,q.left,q.right,q.result));
            assert(exists |start:usize| start<=end && through(target@,genesis@,qs@,i as int,start)
                && #[trigger] bound_pair(target@.skip(start as int),(end-start) as usize,q.name@,q.op,q.left,q.right,q.result));
            assert(q==qs@[(i+1)-1]);
            assert(end<=target.len());
            assert(through(target@,genesis@,qs@,i+1,end));
        }
        offset = end;
        i += 1;
    }
    if offset != target.len() {
        return Err(TargetError::Trailing(offset));
    }
    Ok(i)
}

// The third slot has already been checked as literal zero. Reference
// flags describe the original operands, including a reference to row zero.
#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn digits(n:u64) -> Seq<u8>
    decreases n,
{
    let d=(48+n%10) as u8;
    if n<10 { seq![d] } else { digits(n/10).push(d) }
}

pub open spec fn ordinal(a:Operand)->u64 {
    match a { Operand::Prior(n) | Operand::Literal(n) => n }
}
pub open spec fn mask(x:Operand,y:Operand,z:Operand)->u8 {
    ((matches!(x,Operand::Prior(_)) as int)+2*(matches!(y,Operand::Prior(_)) as int)
        +4*(matches!(z,Operand::Prior(_)) as int)) as u8
}
pub open spec fn opcode(op:GraphOp)->Seq<u8> {
    match op {
        GraphOp::Step=>seq![55u8],
        GraphOp::Hit=>seq![56u8],
        GraphOp::Dot=>seq![57u8],
        GraphOp::Spin=>seq![49u8,48u8],
        GraphOp::Mulq=>seq![51u8,51u8],
        GraphOp::Crt=>seq![49u8,51u8],
        GraphOp::Tick=>seq![49u8,52u8],
        GraphOp::Times=>seq![50u8,51u8],
        GraphOp::Quot=>seq![49u8,49u8],
        GraphOp::Rem=>seq![49u8,50u8],
        GraphOp::Div=>seq![51u8,48u8],
        GraphOp::Mod=>seq![51u8,49u8],
        GraphOp::Count=>seq![52u8],
        GraphOp::Eyes=>seq![54u8],
        GraphOp::Shell=>seq![49u8,55u8],
        GraphOp::Zoom=>seq![53u8],
        GraphOp::Cell=>seq![49u8,54u8],
        GraphOp::Conj=>seq![49u8,56u8],
        GraphOp::Shadow=>seq![50u8,48u8],
        GraphOp::Pinch=>seq![49u8],
        GraphOp::Coherence=>seq![50u8],
        GraphOp::Transpose=>seq![51u8],
        GraphOp::Plane=>seq![49u8,53u8],
        GraphOp::No11=>seq![49u8,57u8],
        GraphOp::Shl=>seq![50u8,56u8],
        GraphOp::Shr=>seq![50u8,57u8],
        GraphOp::Meet=>seq![50u8,49u8],
        GraphOp::And=>seq![50u8,53u8],
        GraphOp::Or=>seq![50u8,54u8],
        GraphOp::Xor=>seq![50u8,55u8],
        GraphOp::Plus=>seq![50u8,50u8],
        GraphOp::Minus=>seq![50u8,52u8],
        GraphOp::Neg=>seq![51u8,50u8],
    }
}
spec fn values(x:Operand,y:Operand,z:Operand)->Seq<u8> {
    digits(ordinal(x)) + (seq![121u8] + (digits(ordinal(y)) + (seq![122u8] + digits(ordinal(z)))))
}
spec fn operation(op:GraphOp,x:Operand,y:Operand,z:Operand)->Seq<u8> {
    seq![111u8,112u8] + opcode(op)
        + seq![114u8,101u8,102u8,(48+mask(x,y,z)) as u8,120u8] + values(x,y,z)
}
pub closed spec fn identity(row:u64,op:GraphOp,x:Operand,y:Operand,z:Operand)->Seq<u8> {
    seq![114u8,111u8,119u8] + (digits(row) + operation(op,x,y,z))
}

proof fn digits_bound(n:u64,k:nat)
    requires 0<k,n<pow(10,k),
    ensures digits(n).len()<=k,
    decreases k,
{
    if n>=10 {
        reveal(pow);
        lemma_pow1(10);
        lemma_fundamental_div_mod(n as int,10);
        lemma_mod_bound(n as int,10);
        assert(k>1);
        assert(n/10<pow(10,(k-1) as nat));
        digits_bound(n/10,(k-1) as nat);
    }
}

pub proof fn identity_bound(row:u64,op:GraphOp,x:Operand,y:Operand,z:Operand)
    requires row<4096,
    ensures identity(row,op,x,y,z).len()<=78,
{
    assert(pow(10,4)==10000) by(compute_only);
    assert(pow(10,20)==100000000000000000000int) by(compute_only);
    digits_bound(row,4);
    digits_bound(ordinal(x),20);
    digits_bound(ordinal(y),20);
    digits_bound(ordinal(z),20);
    assert(opcode(op).len()<=2);
}

proof fn digits_law(n:u64)
    ensures digits(n).len()>0,forall |i:int| 0<=i<digits(n).len() ==> 48<=#[trigger] digits(n)[i]<=57,
    decreases n,
{
    if n>=10 {
        digits_law(n/10);
        assert forall |i:int| 0<=i<digits(n).len() implies 48<=#[trigger] digits(n)[i]<=57 by {
            if i<digits(n/10).len() {assert(digits(n)[i]==digits(n/10)[i]);}
        }
    }
}

spec fn name_bytes(s:Seq<u8>)->bool {
    forall |i:int| 0<=i<s.len() ==> 97<=#[trigger] s[i]<=122 || 48<=s[i]<=57
}

proof fn join_name(a:Seq<u8>,b:Seq<u8>)
    requires name_bytes(a),name_bytes(b),
    ensures name_bytes(a+b),
{
    assert forall |i:int| 0<=i<(a+b).len() implies
        97<=#[trigger] (a+b)[i]<=122 || 48<=(a+b)[i]<=57 by {
        if i<a.len() {assert((a+b)[i]==a[i]);}
        else {assert((a+b)[i]==b[i-a.len()]);}
    }
}

// Names are derived from the original operands, including their reference
// flags, before reading either of the two declarations.
pub proof fn identity_spelling(row:u64,op:GraphOp,x:Operand,y:Operand,z:Operand)
    requires row<4096,
    ensures 6<=identity(row,op,x,y,z).len()<=78,identity(row,op,x,y,z)[0]==114,
        forall |i:int| 0<=i<identity(row,op,x,y,z).len() ==>
            97<=#[trigger] identity(row,op,x,y,z)[i]<=122 || 48<=identity(row,op,x,y,z)[i]<=57,
{
    identity_bound(row,op,x,y,z);
    digits_law(row);
    digits_law(ordinal(x));
    digits_law(ordinal(y));
    digits_law(ordinal(z));
    let a=digits(ordinal(x));
    let b=digits(ordinal(y));
    let c=digits(ordinal(z));
    let zs=seq![122u8]+c;
    let ys=seq![121u8]+(b+zs);
    join_name(seq![122u8],c);
    join_name(b,zs);
    join_name(seq![121u8],b+zs);
    join_name(a,ys);
    let k=opcode(op);
    assert forall |i:int| 0<=i<k.len() implies 48<=#[trigger] k[i]<=57 by {
        if i==0 {} else {assert(i==1);}
    }
    let pre=seq![111u8,112u8];
    let f=seq![114u8,101u8,102u8,(48+mask(x,y,z)) as u8,120u8];
    assert(mask(x,y,z)<=7);
    assert forall |i:int| 0<=i<f.len() implies 97<=#[trigger] f[i]<=122 || 48<=f[i]<=57 by {
        if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {}
    }
    join_name(pre,k);
    join_name(pre+k,f);
    join_name(pre+k+f,values(x,y,z));
    join_name(digits(row),operation(op,x,y,z));
    let start=seq![114u8,111u8,119u8];
    assert forall |i:int| 0<=i<start.len() implies 97<=#[trigger] start[i]<=122 by {
        if i==0 {} else if i==1 {}
    }
    join_name(start,digits(row)+operation(op,x,y,z));
}

proof fn unique_digits(a:u64,b:u64)
    requires digits(a)==digits(b),
    ensures a==b,
    decreases a,
{
    assert(digits(a).last()==(48+a%10) as u8);
    assert(digits(b).last()==(48+b%10) as u8);
    if a>=10 {digits_law(a/10);}
    if b>=10 {digits_law(b/10);}
    if a>=10 && b>=10 {
        assert(ext_equal(digits(a).drop_last(),digits(a/10)));
        assert(ext_equal(digits(b).drop_last(),digits(b/10)));
        unique_digits(a/10,b/10);
    }
}

proof fn field(a:u64,b:u64,p:Seq<u8>,q:Seq<u8>)
    requires p.len()>0,q.len()>0,p[0]>57,q[0]>57,digits(a)+p==digits(b)+q,
    ensures a==b,p==q,
{
    digits_law(a);
    digits_law(b);
    let s=digits(a)+p;
    let i=digits(a).len() as int;
    let j=digits(b).len() as int;
    if i<j {assert(s[i]==p[0] && s[i]==digits(b)[i]);}
    if j<i {assert(s[j]==q[0] && s[j]==digits(a)[j]);}
    assert(ext_equal(s.take(i),digits(a)));
    assert(ext_equal(s.take(j),digits(b)));
    assert(ext_equal(s.skip(i),p));
    assert(ext_equal(s.skip(j),q));
    unique_digits(a,b);
}

proof fn equal_values(x:Operand,y:Operand,z:Operand,u:Operand,v:Operand,w:Operand)
    requires values(x,y,z)==values(u,v,w),mask(x,y,z)==mask(u,v,w),
    ensures x==u,y==v,z==w,
{
    let t=seq![122u8]+digits(ordinal(z));
    let s=seq![122u8]+digits(ordinal(w));
    let p=digits(ordinal(y))+t;
    let q=digits(ordinal(v))+s;
    field(ordinal(x),ordinal(u),seq![121u8]+p,seq![121u8]+q);
    assert(ext_equal((seq![121u8]+p).skip(1),p));
    assert(ext_equal((seq![121u8]+q).skip(1),q));
    field(ordinal(y),ordinal(v),t,s);
    assert(ext_equal(t.skip(1),digits(ordinal(z))));
    assert(ext_equal(s.skip(1),digits(ordinal(w))));
    unique_digits(ordinal(z),ordinal(w));
}

proof fn equal_ops(a:GraphOp,b:GraphOp,x:Operand,y:Operand,z:Operand,u:Operand,v:Operand,w:Operand)
    requires operation(a,x,y,z)==operation(b,u,v,w),
    ensures a==b,x==u,y==v,z==w,
{
    let h=operation(a,x,y,z);
    // A one-digit opcode ends at 'r' of 'ref'. A second digit is never 'r'.
    assert(h[2]==opcode(a)[0] && h[2]==opcode(b)[0]);
    assert(h[3]==if opcode(a).len()==1 {114u8} else {opcode(a)[1]});
    assert(h[3]==if opcode(b).len()==1 {114u8} else {opcode(b)[1]});
    assert(a==b);
    let start=opcode(a).len() as int+2;
    assert(h[start+3]==48+mask(x,y,z) && h[start+3]==48+mask(u,v,w));
    assert(ext_equal(h.skip(start+5),values(x,y,z)));
    assert(ext_equal(h.skip(start+5),values(u,v,w)));
    equal_values(x,y,z,u,v,w);
}

pub proof fn unique_identity(r:u64,s:u64,a:GraphOp,b:GraphOp,x:Operand,y:Operand,z:Operand,u:Operand,v:Operand,w:Operand)
    requires identity(r,a,x,y,z)==identity(s,b,u,v,w),
    ensures r==s,a==b,x==u,y==v,z==w,
{
    let p=identity(r,a,x,y,z).skip(3);
    assert(ext_equal(p,digits(r)+operation(a,x,y,z)));
    assert(ext_equal(p,digits(s)+operation(b,u,v,w)));
    field(r,s,operation(a,x,y,z),operation(b,u,v,w));
    equal_ops(a,b,x,y,z,u,v,w);
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(
    ensures final(out)@==old(out)@+digits(n),
    decreases n,
))]
fn append_number(out: &mut Vec<u8>, n: u64) {
    if n >= 10 {
        append_number(out, n / 10);
    }
    out.push(b'0' + (n % 10) as u8);
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(out@,old(out)@+digits(n)));}
}

#[cfg_attr(verus_keep_ghost,verus_spec(
    ensures final(out)@==old(out)@+values(x,y,z),
))]
fn append_values(out: &mut Vec<u8>, x: Operand, y: Operand, z: Operand) {
    append_number(out, x.raw().1);
    out.push(b'y');
    append_number(out, y.raw().1);
    out.push(b'z');
    append_number(out, z.raw().1);
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(out@,old(out)@+values(x,y,z)));}
}

#[cfg_attr(verus_keep_ghost,verus_spec(
    ensures final(out)@==old(out)@+operation(op,x,y,z),
))]
fn append_op(out: &mut Vec<u8>, op: GraphOp, x: Operand, y: Operand, z: Operand) {
    out.extend_from_slice(&[b'o', b'p']);
    match op {
        GraphOp::Step => out.push(b'7'),
        GraphOp::Hit => out.push(b'8'),
        GraphOp::Dot => out.push(b'9'),
        GraphOp::Spin => out.extend_from_slice(&[b'1', b'0']),
        GraphOp::Mulq => out.extend_from_slice(&[b'3', b'3']),
        GraphOp::Crt => out.extend_from_slice(&[b'1', b'3']),
        GraphOp::Tick => out.extend_from_slice(&[b'1', b'4']),
        GraphOp::Times => out.extend_from_slice(&[b'2', b'3']),
        GraphOp::Quot => out.extend_from_slice(&[b'1', b'1']),
        GraphOp::Rem => out.extend_from_slice(&[b'1', b'2']),
        GraphOp::Div => out.extend_from_slice(&[b'3', b'0']),
        GraphOp::Mod => out.extend_from_slice(&[b'3', b'1']),
        GraphOp::Count => out.extend_from_slice(&[b'4']),
        GraphOp::Eyes => out.extend_from_slice(&[b'6']),
        GraphOp::Shell => out.extend_from_slice(&[b'1', b'7']),
        GraphOp::Zoom => out.extend_from_slice(&[b'5']),
        GraphOp::Cell => out.extend_from_slice(&[b'1', b'6']),
        GraphOp::Conj => out.extend_from_slice(&[b'1', b'8']),
        GraphOp::Shadow => out.extend_from_slice(&[b'2', b'0']),
        GraphOp::Pinch => out.push(b'1'),
        GraphOp::Coherence => out.push(b'2'),
        GraphOp::Transpose => out.push(b'3'),
        GraphOp::Plane => out.extend_from_slice(&[b'1', b'5']),
        GraphOp::No11 => out.extend_from_slice(&[b'1', b'9']),
        GraphOp::Shl => out.extend_from_slice(&[b'2', b'8']),
        GraphOp::Shr => out.extend_from_slice(&[b'2', b'9']),
        GraphOp::Meet => out.extend_from_slice(&[b'2', b'1']),
        GraphOp::And => out.extend_from_slice(&[b'2', b'5']),
        GraphOp::Or => out.extend_from_slice(&[b'2', b'6']),
        GraphOp::Xor => out.extend_from_slice(&[b'2', b'7']),
        GraphOp::Plus => out.extend_from_slice(&[b'2', b'2']),
        GraphOp::Minus => out.extend_from_slice(&[b'2', b'4']),
        GraphOp::Neg => out.extend_from_slice(&[b'3', b'2']),
    }
    let refs = x.raw().0 as u8 + 2 * y.raw().0 as u8 + 4 * z.raw().0 as u8;
    out.extend_from_slice(&[b'r', b'e', b'f', b'0' + refs, b'x']);
    append_values(out, x, y, z);
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(out@,old(out)@+operation(op,x,y,z)));}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures out@==identity(row,op,x,y,z),
))]
pub fn graph_name(row: u64, op: GraphOp, x: Operand, y: Operand, z: Operand) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&[b'r', b'o', b'w']);
    append_number(&mut out, row);
    append_op(&mut out, op, x, y, z);
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(out@,identity(row,op,x,y,z)));}
    out
}

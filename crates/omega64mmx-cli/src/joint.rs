//! Join the receiver and the pure checker on one immutable target.
use omega64mm0_core::verify_strict;
pub use omega64mmx_core::arithmetic_source::Failure;
use omega64mmx_core::arithmetic_source::{check_graph, pair_results};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use omega64mm0_core::columns as kernel;
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::{bit_at, bound_pair, connected, line, through, Column, Operation, Question};

#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_source::{bound_graph, parsed, recover_questions, same_row, Row};

#[cfg(verus_keep_ghost)]
verus! {
proof fn shift_high(x: u64, i: usize)
    requires i < 64,
    ensures (x >> i) as int == kernel::high(x as int, i as int),
        bit_at(x,i) as int == kernel::digit(x as int,i as int),
    decreases i,
{
    if i == 0 {
        assert(x >> 0usize == x) by(bit_vector);
    } else {
        let j = (i-1) as usize;
        shift_high(x,j);
        assert((x >> i) == ((x >> j) / 2u64)) by(bit_vector)
            requires i < 64, j < 63, i == (j + 1) as usize;
        assert(kernel::high(x as int,i as int) == kernel::high(x as int,j as int)/2);
    }
    let y = x >> i;
    assert((y & 1u64) == (y % 2u64)) by(bit_vector);
}

pub open spec fn word(cs: Seq<Column>, x: u64, y: u64, z: u64, op: Operation) -> kernel::Word {
    kernel::Word {
        left: x, right: y, value: z, sub: op == Operation::Sub,
        flags: Seq::new(65, |i:int| if i==0 {0int} else {cs[i-1].outgoing as int}),
    }
}

proof fn column_slots(cs: Seq<Column>, x: u64, y: u64, z: u64, op: Operation, i: int)
    requires cs.len() == 64, 0 <= i < 64, connected(cs,x,y,z,op,i),
    ensures ({
        let r = word(cs,x,y,z,op);
        &&& kernel::links(r)
        &&& kernel::inputs(r,i) == 4*(cs[i].left as int) + 2*(cs[i].right as int) + (cs[i].incoming as int)
        &&& kernel::outputs(r,i) == 2*(cs[i].result as int) + (cs[i].outgoing as int)
        &&& kernel::equation(r,i)
    }),
{
    let r = word(cs,x,y,z,op);
    assert forall |j:int| 0<=j<=64 implies 0<= #[trigger] r.flags[j] <2 by {}
    shift_high(x,i as usize);
    shift_high(y,i as usize);
    shift_high(z,i as usize);
    assert(r.flags[i] == cs[i].incoming as int);
    assert(r.flags[i+1] == cs[i].outgoing as int);
}

pub open spec fn aligned(cs: Seq<Column>, q: Question, i: int) -> bool {
    let r = word(cs,q.left,q.right,q.result,q.op);
    &&& connected(cs,q.left,q.right,q.result,q.op,i)
    &&& kernel::inputs(r,i) == 4*(cs[i].left as int) + 2*(cs[i].right as int) + (cs[i].incoming as int)
    &&& kernel::outputs(r,i) == 2*(cs[i].result as int) + (cs[i].outgoing as int)
    &&& kernel::equation(r,i)
}

// One boundary vector covers the exact suffix after genesis. Each row uses
// the same columns for the witness, sound theorem and kernel flag sequence.
pub open spec fn row_at(t: Seq<u8>, q: Question, start: usize, end: usize) -> bool {
    &&& start<end<=t.len()
    &&& exists |cs:Seq<Column>| {
        &&& cs.len()==64
        &&& t.subrange(start as int,end as int) ==
            #[trigger] line(q.name@,cs,q.op,true) + line(q.name@,cs,q.op,false)
        &&& kernel::links(word(cs,q.left,q.right,q.result,q.op))
        &&& forall |j:int| 0<=j<64 ==> #[trigger] aligned(cs,q,j)
    }
}

pub open spec fn partition(t: Seq<u8>, g: Seq<u8>, qs: Seq<Question>, n: int, end: usize, b: Seq<usize>) -> bool {
    &&& b.len()==n+1 && b[0]==g.len() && b[n]==end
    &&& forall |i:int| 0<=i<n ==> #[trigger] row_at(t,qs[i],b[i],b[i+1])
}

proof fn locate(t: Seq<u8>, g: Seq<u8>, qs: Seq<Question>, n: int, end: usize)
    requires through(t,g,qs,n,end),
    ensures exists |b:Seq<usize>| #[trigger] partition(t,g,qs,n,end,b),
    decreases n,
{
    if n==0 {
        assert(partition(t,g,qs,0,end,seq![end]));
    } else {
        let q=qs[n-1];
        let start=choose |a:usize| a<=end && through(t,g,qs,n-1,a)
            && #[trigger] bound_pair(t.skip(a as int),(end-a) as usize,q.name@,q.op,q.left,q.right,q.result);
        locate(t,g,qs,n-1,start);
        let p=choose |p:Seq<usize>| #[trigger] partition(t,g,qs,n-1,start,p);
        let tail=t.skip(start as int);
        let len=(end-start) as usize;
        let cs=choose |cs: Seq<Column>| {
            &&& cs.len()==64
            &&& forall |j:int| 0<=j<64 ==> #[trigger] connected(cs,q.left,q.right,q.result,q.op,j)
            &&& tail.take(len as int) == #[trigger] line(q.name@,cs,q.op,true) + line(q.name@,cs,q.op,false)
        };
        assert(ext_equal(t.subrange(start as int,end as int),tail.take(len as int)));
        assert(start<end);
        column_slots(cs,q.left,q.right,q.result,q.op,0);
        assert forall |j:int| 0<=j<64 implies #[trigger] aligned(cs,q,j) by {
            column_slots(cs,q.left,q.right,q.result,q.op,j);
        }
        assert(row_at(t,q,start,end));
        let b=p.push(end);
        assert forall |i:int| 0<=i<n implies #[trigger] row_at(t,qs[i],b[i],b[i+1]) by {
            if i<n-1 {assert(row_at(t,qs[i],p[i],p[i+1]));}
        }
        assert(partition(t,g,qs,n,end,b));
    }
}

pub open spec fn covered(g: Seq<u8>, t: Seq<u8>, rs: Seq<Row>, n: usize) -> bool {
    &&& rs.len()==n
    &&& exists |qs:Seq<Question>,b:Seq<usize>| {
        &&& qs.len()==n
        &&& #[trigger] partition(t,g,qs,n as int,t.len() as usize,b)
        &&& forall |i:int| 0<=i<n ==> #[trigger] same_row(rs[i],qs[i])
    }
}

pub open spec fn all_rows(g: Seq<u8>, src: Seq<u8>, t: Seq<u8>, n: usize) -> bool {
    forall |prior:Seq<u64>,rs:Seq<Row>| #[trigger] parsed(src,src.len() as int,prior,rs)
        ==> covered(g,t,rs,n)
}

proof fn every_row(g: Seq<u8>, src: Seq<u8>, t: Seq<u8>, n: usize)
    requires bound_graph(g,src,t,n), t.len()<=16777216,
    ensures all_rows(g,src,t,n),
{
    assert forall |prior:Seq<u64>,rs:Seq<Row>| #[trigger] parsed(src,src.len() as int,prior,rs)
        implies covered(g,t,rs,n) by {
        recover_questions(g,src,t,n,prior,rs);
        let qs=choose |qs:Seq<Question>| {
            &&& qs.len()==n
            &&& forall |i:int| 0<=i<n ==> #[trigger] same_row(rs[i],qs[i])
            &&& #[trigger] through(t,g,qs,n as int,t.len() as usize)
        };
        locate(t,g,qs,n as int,t.len() as usize);
        let b=choose |b:Seq<usize>| #[trigger] partition(t,g,qs,n as int,t.len() as usize,b);
    }
}

pub open spec fn joined(genesis: Seq<u8>, source: Seq<u8>, target: Seq<u8>, mmb: Seq<u8>, rows: usize) -> bool {
    &&& genesis == omega64mm0_core::GENESIS@
    &&& omega64mmx_core::arithmetic_source::bound_graph(genesis, source, target, rows)
    &&& all_rows(genesis, source, target, rows)
    &&& 0 < rows <= 4096
    &&& omega64mm0_core::checked(target, mmb, (2 * rows) as usize)
}
}

// verus-boundary 0cd6c99487cab6ff2f0864416b2c376800acd15b3d2d288a9719173be910de71 将同一借用目标传给验题和纯 MM0 核验，原样传回配对判决。verify.sh 用两个库的实际契约检查此处的联合断言。
pub fn verify(genesis: &[u8], source: &[u8], target: &[u8], mmb: &[u8]) -> Result<usize, Failure> {
    let questions = check_graph(genesis, source, target);
    let theorems = verify_strict(genesis, target, mmb);
    let verdict = pair_results(questions, theorems);
    #[cfg(verus_keep_ghost)]
    proof! {
        if verdict.is_ok() {
            every_row(genesis@,source@,target@,verdict.unwrap());
        }
        assert(verdict.is_ok() ==> joined(genesis@, source@, target@, mmb@, verdict.unwrap()));
    }
    verdict
}

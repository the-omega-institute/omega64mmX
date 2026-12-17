//! Receiver-side arithmetic source binding. Physical line numbers include
//! comments. References index only earlier, nonempty instructions.
use crate::arithmetic_question::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn space(c:u8)->bool { c==32 || c==9 || c==12 || c==13 }
pub open spec fn word(c:u8)->bool { !space(c) && c!=35 }

pub open spec fn token(s:Seq<u8>,start:int,b:Seq<u8>,end:int)->bool {
    let i=end-b.len();
    &&& 0<=start<=i<=end<=s.len()
    &&& forall |j:int| start<=j<i ==> space(#[trigger] s[j])
    &&& s.subrange(i,end)==b
    &&& forall |j:int| i<=j<end ==> word(#[trigger] s[j])
    &&& end==s.len() || !word(s[end])
    &&& b.len()==0 ==> end==s.len() || s[end]==35
}

pub open spec fn digit(c:u8)->int {
    if 48<=c<=57 {c-48} else if 65<=c<=70 {c-55}
    else if 97<=c<=102 {c-87} else {16}
}

pub open spec fn number(s:Seq<u8>,start:int,end:int,base:int)->int
    decreases end-start,
{
    if end<=start {0} else {number(s,start,end-1,base)*base+digit(s[end-1])}
}

pub open spec fn operand(s:Seq<u8>,arg:Operand)->bool {
    let reference=s.len()>0 && s[0]==36;
    let hex=s.len()>=2 && s[0]==48 && s[1]==120;
    let i=if reference {1int} else if hex {2int} else {0int};
    let base=if hex {16int} else {10int};
    let n=number(s,i,s.len() as int,base);
    &&& i<s.len()
    &&& forall |j:int| i<=j<s.len() ==> 0<=digit(#[trigger] s[j])<base
    &&& 0<=n<=u64::MAX
    &&& arg==if reference {Operand::Prior(n as u64)} else {Operand::Literal(n as u64)}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r => ensures r==space(c)))]
fn blank(c: u8) -> bool {
    c == b' ' || c == b'\t' || c == 12 || c == b'\r'
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    requires start<=s.len(),
    ensures token(s@,start as int,r.0@,r.1 as int),r.1<=s.len(),
))]
fn next(s: &[u8], start: usize) -> (&[u8], usize) {
    let mut i = start;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant start<=i<=s.len(),forall |k:int| start<=k<i ==> space(#[trigger] s@[k]),
        decreases s.len()-i,
    ))]
    while i < s.len() && blank(s[i]) {
        i += 1;
    }
    let mut end = i;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=end<=s.len(),forall |k:int| i<=k<end ==> word(#[trigger] s@[k]),
        decreases s.len()-end,
    ))]
    while end < s.len() && !blank(s[end]) && s[end] != b'#' {
        end += 1;
    }
    let (_, tail) = s.split_at(i);
    let (bytes, _) = tail.split_at(end - i);
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(bytes@,s@.subrange(i as int,end as int)));}
    (bytes, end)
}

#[cfg_attr(verus_keep_ghost,verus_spec(r => ensures r as int==digit(c)))]
fn decode(c: u8) -> u64 {
    if b'0' <= c && c <= b'9' {
        (c - 48) as u64
    } else if b'A' <= c && c <= b'F' {
        (c - 55) as u64
    } else if b'a' <= c && c <= b'f' {
        (c - 87) as u64
    } else {
        16
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    ensures r.is_some() ==> operand(s@,r.unwrap()),
))]
fn read_operand(s: &[u8]) -> Option<Operand> {
    if s.len() == 0 {
        return None;
    }
    let reference = s[0] == b'$';
    let hex = s.len() >= 2 && s[0] == b'0' && s[1] == b'x';
    let start = if reference {
        1usize
    } else if hex {
        2usize
    } else {
        0usize
    };
    if start >= s.len() {
        return None;
    }
    let base = if hex { 16u64 } else { 10u64 };
    let mut n = 0u64;
    let mut j = start;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant start<=j<=s.len(),base==10||base==16,
            n as int==number(s@,start as int,j as int,base as int),
            forall |k:int| start<=k<j ==> 0<=digit(#[trigger] s@[k])<base,
        decreases s.len()-j,
    ))]
    while j < s.len() {
        let d = decode(s[j]);
        if d >= base {
            return None;
        }
        n = n.checked_mul(base)?.checked_add(d)?;
        j += 1;
    }
    Some(if reference {
        Operand::Prior(n)
    } else {
        Operand::Literal(n)
    })
}

pub const LIMIT: usize = 4096;

#[derive(Debug, PartialEq, Eq)]
pub enum Problem {
    Empty,
    Size,
    Limit,
    Operation,
    Operand(usize),
    Reference(usize),
    Extra,
    Padding,
    NegPadding,
}

#[derive(Debug)]
pub struct Error {
    pub line: usize,
    pub problem: Problem,
}

#[derive(Debug)]
pub struct Row {
    pub name: Vec<u8>,
    pub op: Operation,
    pub left: u64,
    pub right: u64,
    pub result: u64,
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn instruction(s:Seq<u8>,op:GraphOp)->bool {
    s==match op {
        GraphOp::Plus=>seq![112u8,108u8,117u8,115u8],
        GraphOp::Minus=>seq![109u8,105u8,110u8,117u8,115u8],
        GraphOp::Neg=>seq![110u8,101u8,103u8],
    }
}
pub open spec fn field(s:Seq<u8>,i:int,j:int,a:Operand)->bool {
    exists |b:Seq<u8>| #[trigger] token(s,i,b,j) && operand(b,a)
}
pub open spec fn form(s:Seq<u8>,op:GraphOp,x:Operand,y:Operand)->bool {
    exists |b:Seq<u8>,i:int,j:int,k:int,l:int,h:int| {
        &&& #[trigger] token(s,0,b,i) && instruction(b,op)
        &&& #[trigger] field(s,i,j,x) && #[trigger] field(s,j,k,y)
        &&& #[trigger] field(s,k,l,Operand::Literal(0))
        &&& #[trigger] token(s,l,seq![],h)
    }
}
pub open spec fn denotes(s:Seq<u8>,prior:Seq<u64>,r:Row)->bool {
    &&& prior.len()<4096
    &&& exists |op:GraphOp,x:Operand,y:Operand| {
        &&& #[trigger] form(s,op,x,y)
        &&& graph_value(op,x,y,prior)==Some((r.op,r.left,r.right))
        &&& r.name@==identity(prior.len() as u64,op,x,y)
    }
    &&& r.result as int==match r.op {
        Operation::Add=>(r.left as int+r.right as int)%0x10000000000000000int,
        Operation::Sub=>(r.left as int-r.right as int)%0x10000000000000000int,
    }
}
pub open spec fn empty(s:Seq<u8>)->bool {
    exists |h:int| #[trigger] token(s,0,seq![],h)
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    requires start<=s.len(),
    ensures r.is_ok() ==> field(s@,start as int,r.unwrap().1 as int,r.unwrap().0)
        && r.unwrap().1<=s.len(),
))]
fn argument(s: &[u8], start: usize, slot: usize, row: usize) -> Result<(Operand, usize), Problem> {
    let (b, end) = next(s, start);
    let Some(a) = read_operand(b) else {
        return Err(Problem::Operand(slot));
    };
    if let Operand::Prior(n) = a {
        if n >= row as u64 {
            return Err(Problem::Reference(slot));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(field(s@,start as int,end as int,a));}
    Ok((a, end))
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    ensures r.is_ok() ==> match r.unwrap() {
        None=>empty(s@),
        Some(row)=>denotes(s@,prior@,row),
    },
))]
fn read_line(s: &[u8], prior: &[u64]) -> Result<Option<Row>, Problem> {
    let (b, i) = next(s, 0);
    if b.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(b@,seq![])); assert(empty(s@));}
        return Ok(None);
    }
    let row = prior.len();
    if row >= LIMIT {
        return Err(Problem::Limit);
    }
    let op = if crate::mismatch(b, &[b'p', b'l', b'u', b's']).is_none() {
        GraphOp::Plus
    } else if crate::mismatch(b, &[b'm', b'i', b'n', b'u', b's']).is_none() {
        GraphOp::Minus
    } else if crate::mismatch(b, &[b'n', b'e', b'g']).is_none() {
        GraphOp::Neg
    } else {
        return Err(Problem::Operation);
    };
    let (x, j) = argument(s, i, 1, row)?;
    let (y, k) = argument(s, j, 2, row)?;
    let (z, l) = argument(s, k, 3, row)?;
    let (extra, _h) = next(s, l);
    if !extra.is_empty() {
        return Err(Problem::Extra);
    }
    if !matches!(z, Operand::Literal(0)) {
        return Err(Problem::Padding);
    }
    let Some(v) = evaluate(op, x, y, prior) else {
        return Err(Problem::NegPadding);
    };
    let name = graph_name(row as u64, op, x, y);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(extra@,seq![]));
        match op {
            GraphOp::Plus=>assert(ext_equal(b@,seq![112u8,108u8,117u8,115u8])),
            GraphOp::Minus=>assert(ext_equal(b@,seq![109u8,105u8,110u8,117u8,115u8])),
            GraphOp::Neg=>assert(ext_equal(b@,seq![110u8,101u8,103u8])),
        }
        assert(instruction(b@,op));
        assert(form(s@,op,x,y));
    }
    Ok(Some(Row {
        name,
        op: v.operation,
        left: v.left,
        right: v.right,
        result: v.result,
    }))
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn physical(src:Seq<u8>,start:int,end:int,s:Seq<u8>)->bool {
    let stop=start+s.len();
    &&& 0<=start<end<=src.len()
    &&& stop<=src.len()
    &&& s==src.subrange(start,stop)
    &&& forall |i:int| start<=i<stop ==> #[trigger] src[i]!=10
    &&& if stop<src.len() {src[stop]==10 && end==stop+1} else {end==stop}
}

pub open spec fn parsed(src:Seq<u8>,end:int,prior:Seq<u64>,rows:Seq<Row>)->bool
    decreases end,
{
    &&& prior.len()==rows.len()<=4096
    &&& 0<=end<=src.len()
    &&& if end==0 {rows.len()==0} else {
        exists |start:int,s:Seq<u8>| {
            &&& #[trigger] physical(src,start,end,s)
            &&& (empty(s) && parsed(src,start,prior,rows)) || (
                rows.len()>0 && prior.last()==rows.last().result
                && denotes(s,prior.drop_last(),rows.last())
                && parsed(src,start,prior.drop_last(),rows.drop_last())
            )
        }
    }
}

proof fn consume(src:Seq<u8>,i:int,j:int,s:Seq<u8>,prior:Seq<u64>,rows:Seq<Row>,r:Row)
    requires physical(src,i,j,s),parsed(src,i,prior,rows),denotes(s,prior,r),
    ensures parsed(src,j,prior.push(r.result),rows.push(r)),
{
    let words=prior.push(r.result);
    let out=rows.push(r);
    assert(ext_equal(words.drop_last(),prior));
    assert(ext_equal(out.drop_last(),rows));
    assert(words.last()==r.result && out.last()==r);
    assert(parsed(src,j,words,out));
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    requires i<src.len(),
    ensures physical(src@,i as int,r.1 as int,r.0@),
))]
fn physical_line(src: &[u8], i: usize) -> (&[u8], usize) {
    let mut stop = i;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=stop<=src.len(),forall |k:int| i<=k<stop ==> #[trigger] src@[k]!=10,
        decreases src.len()-stop,
    ))]
    while stop < src.len() && src[stop] != b'\n' {
        stop += 1;
    }
    let (_, tail) = src.split_at(i);
    let (bytes, _) = tail.split_at(stop - i);
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(bytes@,src@.subrange(i as int,stop as int)));}
    (bytes, if stop < src.len() { stop + 1 } else { stop })
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    ensures r.is_ok() ==> 0<r.unwrap().len()<=4096 && src.len()<=524288 &&
        exists |prior:Seq<u64>| #[trigger] parsed(src@,src.len() as int,prior,r.unwrap()@),
))]
pub fn parse(src: &[u8]) -> Result<Vec<Row>, Error> {
    if src.len() > 524288 {
        return Err(Error {
            line: 0,
            problem: Problem::Size,
        });
    }
    let mut prior = Vec::new();
    let mut rows = Vec::new();
    let mut i = 0usize;
    let mut line = 0usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant line<=i<=src.len(),parsed(src@,i as int,prior@,rows@),
        decreases src.len()-i,
    ))]
    while i < src.len() {
        let (bytes, end) = physical_line(src, i);
        line += 1;
        match read_line(bytes, &prior) {
            Err(problem) => return Err(Error { line, problem }),
            Ok(None) => {
                #[cfg(verus_keep_ghost)]
                proof! {assert(parsed(src@,end as int,prior@,rows@));}
            }
            Ok(Some(r)) => {
                #[cfg(verus_keep_ghost)]
                proof! {consume(src@,i as int,end as int,bytes@,prior@,rows@,r);}
                prior.push(r.result);
                rows.push(r);
            }
        }
        i = end;
    }
    if rows.is_empty() {
        return Err(Error {
            line: 0,
            problem: Problem::Empty,
        });
    }
    Ok(rows)
}

#[derive(Debug)]
pub enum GraphError {
    Source(Error),
    Target(TargetError, Vec<Row>),
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn same_row(r:Row,q:Question)->bool {
    &&& r.name@==q.name@
    &&& r.op==q.op && r.left==q.left && r.right==q.right && r.result==q.result
}
pub open spec fn bound_graph(genesis:Seq<u8>,src:Seq<u8>,target:Seq<u8>,n:usize)->bool {
    &&& 0<n<=4096 && src.len()<=524288
    &&& genesis.len()>0 && genesis[genesis.len()-1]==10
    &&& exists |prior:Seq<u64>,rs:Seq<Row>,qs:Seq<Question>| {
        &&& rs.len()==n && qs.len()==n
        &&& #[trigger] parsed(src,src.len() as int,prior,rs)
        &&& forall |i:int| 0<=i<n ==> #[trigger] same_row(rs[i],qs[i])
        &&& #[trigger] through(target,genesis,qs,n as int,target.len() as usize)
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    ensures r.len()==rs.len(),forall |i:int| 0<=i<rs.len() ==> #[trigger] same_row(rs@[i],r@[i]),
))]
fn questions(rs: &[Row]) -> Vec<Question<'_>> {
    let mut qs = Vec::new();
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rs.len(),qs.len()==i,forall |j:int| 0<=j<i ==> #[trigger] same_row(rs@[j],qs@[j]),
        decreases rs.len()-i,
    ))]
    while i < rs.len() {
        let row = &rs[i];
        let q = Question {
            name: &row.name,
            op: row.op,
            left: row.left,
            right: row.right,
            result: row.result,
        };
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof_decl! {let ghost before=qs@;}
        qs.push(q);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |j:int| 0<=j<=i implies #[trigger] same_row(rs@[j],qs@[j]) by {
                if j<i {assert(same_row(rs@[j],before[j]));}
            }
        }
        i += 1;
    }
    qs
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    ensures r.is_ok() ==> bound_graph(genesis@,src@,target@,r.unwrap()),
))]
pub fn check_graph(genesis: &[u8], src: &[u8], target: &[u8]) -> Result<usize, GraphError> {
    let rows = match parse(src) {
        Err(e) => return Err(GraphError::Source(e)),
        Ok(rs) => rs,
    };
    let qs = questions(&rows);
    match match_target(genesis, &qs, target) {
        Ok(n) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                let prior=choose |v:Seq<u64>| #[trigger] parsed(src@,src@.len() as int,v,rows@);
                assert(through(target@,genesis@,qs@,n as int,target@.len() as usize));
                assert forall |i:int| 0<=i<n implies #[trigger] same_row(rows@[i],qs@[i]) by {}
                assert(parsed(src@,src@.len() as int,prior,rows@));
                assert(bound_graph(genesis@,src@,target@,n));
            }
            Ok(n)
        }
        Err(e) => Err(GraphError::Target(e, rows)),
    }
}

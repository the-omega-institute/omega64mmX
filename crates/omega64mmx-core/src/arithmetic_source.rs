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

#[verifier::opaque]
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

proof fn number_prefix_bound(s:Seq<u8>, start:int, prefix:int, end:int, base:int)
    requires
        0<=start<=prefix<=end<=s.len(),
        base>=1,
        number(s,start,prefix,base)>=0,
        forall |i:int| prefix<=i<end ==> digit(#[trigger] s[i])>=0,
    ensures number(s,start,prefix,base)<=number(s,start,end,base),
    decreases end-prefix,
{
    if prefix<end {
        number_prefix_bound(s,start,prefix,end-1,base);
        let previous=number(s,start,end-1,base);
        assert(digit(s[end-1])>=0);
        assert(previous<=previous*base) by(nonlinear_arith)
            requires previous>=0,base>=1;
    }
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
    proof! {reveal(token); assert(ext_equal(bytes@,s@.subrange(i as int,end as int)));}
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
        forall |a:Operand| #[trigger] operand(s@,a) ==> r==Some(a),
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
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |a:Operand| #[trigger] operand(s@,a) implies
            number(s@,start as int,s.len() as int,base as int)<=u64::MAX
            && forall |k:int| start<=k<s.len() ==> 0<=digit(#[trigger] s@[k])<base by {};
    }
    let mut n = 0u64;
    let mut j = start;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant start<=j<=s.len(),base==10||base==16,
            n as int==number(s@,start as int,j as int,base as int),
            forall |k:int| start<=k<j ==> 0<=digit(#[trigger] s@[k])<base,
            forall |a:Operand| #[trigger] operand(s@,a) ==>
                number(s@,start as int,s.len() as int,base as int)<=u64::MAX
                && (forall |k:int| start<=k<s.len() ==> 0<=digit(#[trigger] s@[k])<base),
        decreases s.len()-j,
    ))]
    while j < s.len() {
        let d = decode(s[j]);
        if d >= base {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall |a:Operand| #[trigger] operand(s@,a) implies false by {
                    assert(0<=digit(s@[j as int])<base);
                }
            }
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let prefix=number(s@,start as int,j as int+1,base as int);
            assert(prefix==n as int*base as int+d as int);
            if exists |a:Operand| operand(s@,a) {
                let a=choose |a:Operand| operand(s@,a);
                assert(number(s@,start as int,s.len() as int,base as int)<=u64::MAX) by {
                    assert(operand(s@,a));
                }
                assert(prefix>=0) by(nonlinear_arith)
                    requires prefix==n as int*base as int+d as int;
                number_prefix_bound(s@,start as int,j as int+1,s.len() as int,base as int);
                assert(prefix<=u64::MAX);
            }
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

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn instruction_names(names:Seq<Seq<u8>>)->bool {
    &&& names.len()==33
    &&& instruction(names[0],GraphOp::Pinch)
    &&& instruction(names[1],GraphOp::Coherence)
    &&& instruction(names[2],GraphOp::Transpose)
    &&& instruction(names[3],GraphOp::Count)
    &&& instruction(names[4],GraphOp::Zoom)
    &&& instruction(names[5],GraphOp::Eyes)
    &&& instruction(names[6],GraphOp::Step)
    &&& instruction(names[7],GraphOp::Hit)
    &&& instruction(names[8],GraphOp::Dot)
    &&& instruction(names[9],GraphOp::Spin)
    &&& instruction(names[10],GraphOp::Quot)
    &&& instruction(names[11],GraphOp::Rem)
    &&& instruction(names[12],GraphOp::Crt)
    &&& instruction(names[13],GraphOp::Tick)
    &&& instruction(names[14],GraphOp::Plane)
    &&& instruction(names[15],GraphOp::Cell)
    &&& instruction(names[16],GraphOp::Shell)
    &&& instruction(names[17],GraphOp::Conj)
    &&& instruction(names[18],GraphOp::No11)
    &&& instruction(names[19],GraphOp::Shadow)
    &&& instruction(names[20],GraphOp::Meet)
    &&& instruction(names[21],GraphOp::Plus)
    &&& instruction(names[22],GraphOp::Times)
    &&& instruction(names[23],GraphOp::Minus)
    &&& instruction(names[24],GraphOp::And)
    &&& instruction(names[25],GraphOp::Or)
    &&& instruction(names[26],GraphOp::Xor)
    &&& instruction(names[27],GraphOp::Shl)
    &&& instruction(names[28],GraphOp::Shr)
    &&& instruction(names[29],GraphOp::Div)
    &&& instruction(names[30],GraphOp::Mod)
    &&& instruction(names[31],GraphOp::Neg)
    &&& instruction(names[32],GraphOp::Mulq)
}

pub open spec fn name_bytes(names:Seq<&[u8]>)->Seq<Seq<u8>> {
    Seq::new(names.len(), |i:int| names[i]@)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures instruction_names(name_bytes(out@)),
))]
pub fn rust_names() -> [&'static [u8]; 33] {
    let mut names: [&[u8]; 33] = [&[]; 33];
    names[0] = &[b'p', b'i', b'n', b'c', b'h'];
    names[1] = &[b'c', b'o', b'h', b'e', b'r', b'e', b'n', b'c', b'e'];
    names[2] = &[b't', b'r', b'a', b'n', b's', b'p', b'o', b's', b'e'];
    names[3] = &[b'c', b'o', b'u', b'n', b't'];
    names[4] = &[b'z', b'o', b'o', b'm'];
    names[5] = &[b'e', b'y', b'e', b's'];
    names[6] = &[b's', b't', b'e', b'p'];
    names[7] = &[b'h', b'i', b't'];
    names[8] = &[b'd', b'o', b't'];
    names[9] = &[b's', b'p', b'i', b'n'];
    names[10] = &[b'q', b'u', b'o', b't'];
    names[11] = &[b'r', b'e', b'm'];
    names[12] = &[b'c', b'r', b't'];
    names[13] = &[b't', b'i', b'c', b'k'];
    names[14] = &[b'p', b'l', b'a', b'n', b'e'];
    names[15] = &[b'c', b'e', b'l', b'l'];
    names[16] = &[b's', b'h', b'e', b'l', b'l'];
    names[17] = &[b'c', b'o', b'n', b'j'];
    names[18] = &[b'n', b'o', b'1', b'1'];
    names[19] = &[b's', b'h', b'a', b'd', b'o', b'w'];
    names[20] = &[b'm', b'e', b'e', b't'];
    names[21] = &[b'p',b'l',b'u',b's'];
    names[22] = &[b't', b'i', b'm', b'e', b's'];
    names[23] = &[b'm',b'i',b'n',b'u',b's'];
    names[24] = &[b'a', b'n', b'd'];
    names[25] = &[b'o', b'r'];
    names[26] = &[b'x', b'o', b'r'];
    names[27] = &[b's', b'h', b'l'];
    names[28] = &[b's', b'h', b'r'];
    names[29] = &[b'd', b'i', b'v'];
    names[30] = &[b'm', b'o', b'd'];
    names[31] = &[b'n',b'e',b'g'];
    names[32] = &[b'm', b'u', b'l', b'q'];
    #[cfg(verus_keep_ghost)]
    proof! {
        let table=name_bytes(names@);
        assert(ext_equal(table[0],seq![b'p', b'i', b'n', b'c', b'h']));
        assert(ext_equal(table[1],seq![b'c', b'o', b'h', b'e', b'r', b'e', b'n', b'c', b'e']));
        assert(ext_equal(table[2],seq![b't', b'r', b'a', b'n', b's', b'p', b'o', b's', b'e']));
        assert(ext_equal(table[3],seq![b'c', b'o', b'u', b'n', b't']));
        assert(ext_equal(table[4],seq![b'z', b'o', b'o', b'm']));
        assert(ext_equal(table[5],seq![b'e', b'y', b'e', b's']));
        assert(ext_equal(table[6],seq![115u8,116u8,101u8,112u8]));
        assert(ext_equal(table[7],seq![104u8,105u8,116u8]));
        assert(ext_equal(table[8],seq![b'd', b'o', b't']));
        assert(ext_equal(table[9],seq![b's', b'p', b'i', b'n']));
        assert(ext_equal(table[10],seq![b'q', b'u', b'o', b't']));
        assert(ext_equal(table[11],seq![b'r', b'e', b'm']));
        assert(ext_equal(table[12],seq![b'c', b'r', b't']));
        assert(ext_equal(table[13],seq![b't', b'i', b'c', b'k']));
        assert(ext_equal(table[14],seq![b'p', b'l', b'a', b'n', b'e']));
        assert(ext_equal(table[15],seq![b'c', b'e', b'l', b'l']));
        assert(ext_equal(table[16],seq![b's', b'h', b'e', b'l', b'l']));
        assert(ext_equal(table[17],seq![b'c', b'o', b'n', b'j']));
        assert(ext_equal(table[18],seq![b'n', b'o', b'1', b'1']));
        assert(ext_equal(table[19],seq![b's', b'h', b'a', b'd', b'o', b'w']));
        assert(ext_equal(table[20],seq![b'm', b'e', b'e', b't']));
        assert(ext_equal(table[21],seq![b'p',b'l',b'u',b's']));
        assert(ext_equal(table[22],seq![b't', b'i', b'm', b'e', b's']));
        assert(ext_equal(table[23],seq![b'm',b'i',b'n',b'u',b's']));
        assert(ext_equal(table[24],seq![b'a', b'n', b'd']));
        assert(ext_equal(table[25],seq![b'o', b'r']));
        assert(ext_equal(table[26],seq![b'x', b'o', b'r']));
        assert(ext_equal(table[27],seq![b's', b'h', b'l']));
        assert(ext_equal(table[28],seq![b's', b'h', b'r']));
        assert(ext_equal(table[29],seq![b'd', b'i', b'v']));
        assert(ext_equal(table[30],seq![b'm', b'o', b'd']));
        assert(ext_equal(table[31],seq![b'n',b'e',b'g']));
        assert(ext_equal(table[32],seq![b'm', b'u', b'l', b'q']));
    }
    names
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
    ShiftDistance,
    PlaneDomain,
    No11Padding,
    MatrixPadding,
    TransitionDomain,
    ComponentDomain,
    CrtDomain,
    TickDomain,
    DivisionDomain,
    CountDomain,
    FieldDomain,
}

#[derive(Debug)]
pub struct Error {
    pub line: usize,
    pub problem: Problem,
}

#[derive(Debug)]
pub struct Row {
    pub original: GraphOp,
    pub x: Operand,
    pub y: Operand,
    pub z: Operand,
    pub name: Vec<u8>,
    pub op: Operation,
    pub left: u64,
    pub right: u64,
    pub third: u64,
    pub result: u64,
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn instruction(s:Seq<u8>,op:GraphOp)->bool {
    s==match op {
        GraphOp::Step=>seq![115u8,116u8,101u8,112u8],
        GraphOp::Hit=>seq![104u8,105u8,116u8],
        GraphOp::Dot=>seq![100u8,111u8,116u8],
        GraphOp::Spin=>seq![115u8,112u8,105u8,110u8],
        GraphOp::Mulq=>seq![109u8,117u8,108u8,113u8],
        GraphOp::Crt=>seq![99u8,114u8,116u8],
        GraphOp::Tick=>seq![116u8,105u8,99u8,107u8],
        GraphOp::Times=>seq![116u8,105u8,109u8,101u8,115u8],
        GraphOp::Quot=>seq![113u8,117u8,111u8,116u8],
        GraphOp::Rem=>seq![114u8,101u8,109u8],
        GraphOp::Div=>seq![100u8,105u8,118u8],
        GraphOp::Mod=>seq![109u8,111u8,100u8],
        GraphOp::Count=>seq![99u8,111u8,117u8,110u8,116u8],
        GraphOp::Eyes=>seq![101u8,121u8,101u8,115u8],
        GraphOp::Shell=>seq![115u8,104u8,101u8,108u8,108u8],
        GraphOp::Zoom=>seq![122u8,111u8,111u8,109u8],
        GraphOp::Cell=>seq![99u8,101u8,108u8,108u8],
        GraphOp::Conj=>seq![99u8,111u8,110u8,106u8],
        GraphOp::Shadow=>seq![115u8,104u8,97u8,100u8,111u8,119u8],
        GraphOp::Pinch=>seq![112u8,105u8,110u8,99u8,104u8],
        GraphOp::Coherence=>seq![99u8,111u8,104u8,101u8,114u8,101u8,110u8,99u8,101u8],
        GraphOp::Transpose=>seq![116u8,114u8,97u8,110u8,115u8,112u8,111u8,115u8,101u8],
        GraphOp::Plane=>seq![112u8,108u8,97u8,110u8,101u8],
        GraphOp::No11=>seq![110u8,111u8,49u8,49u8],
        GraphOp::Shl=>seq![115u8,104u8,108u8],
        GraphOp::Shr=>seq![115u8,104u8,114u8],
        GraphOp::Meet=>seq![109u8,101u8,101u8,116u8],
        GraphOp::And=>seq![97u8,110u8,100u8],
        GraphOp::Or=>seq![111u8,114u8],
        GraphOp::Xor=>seq![120u8,111u8,114u8],
        GraphOp::Plus=>seq![112u8,108u8,117u8,115u8],
        GraphOp::Minus=>seq![109u8,105u8,110u8,117u8,115u8],
        GraphOp::Neg=>seq![110u8,101u8,103u8],
    }
}
pub open spec fn field(s:Seq<u8>,i:int,j:int,a:Operand)->bool {
    exists |b:Seq<u8>| #[trigger] token(s,i,b,j) && operand(b,a)
}
proof fn instruction_unique(s:Seq<u8>,p:GraphOp,q:GraphOp)
    requires instruction(s,p),instruction(s,q),
    ensures p==q,
{
    assert(s.len()>0);
    let (a,b)=(s[0],s.last());
}
pub open spec fn form(s:Seq<u8>,op:GraphOp,x:Operand,y:Operand,z:Operand)->bool {
    exists |b:Seq<u8>,i:int,j:int,k:int,l:int,h:int| {
        &&& #[trigger] token(s,0,b,i) && instruction(b,op)
        &&& #[trigger] field(s,i,j,x) && #[trigger] field(s,j,k,y)
        &&& #[trigger] field(s,k,l,z)
        &&& #[trigger] token(s,l,seq![],h)
    }
}
pub open spec fn denotes(s:Seq<u8>,prior:Seq<u64>,r:Row)->bool {
    &&& prior.len()<4096
    &&& form(s,r.original,r.x,r.y,r.z)
    &&& graph_value(r.original,r.x,r.y,r.z,prior)==Some((r.op,r.left,r.right,r.third))
    &&& r.name@==identity(prior.len() as u64,r.original,r.x,r.y,r.z)
    &&& r.result as int==computed(r.original,r.op,r.left,r.right,r.third)
}
pub open spec fn empty(s:Seq<u8>)->bool {
    exists |h:int| #[trigger] token(s,0,seq![],h)
}

// Extract the fields of a legal line at the scanner's actual first token.
proof fn line_fields(s:Seq<u8>,prior:Seq<u64>,r:Row,b:Seq<u8>,i:int)
    requires denotes(s,prior,r),token(s,0,b,i),
    ensures
        b.len()>0, instruction(b,r.original),prior.len()<4096,
        operand_value(r.x,prior).is_some(),operand_value(r.y,prior).is_some(),
        operand_value(r.z,prior).is_some(),
        (!matches!(r.original,GraphOp::Step|GraphOp::Hit|GraphOp::Crt|GraphOp::Spin|GraphOp::Mulq)
            ==> r.z==Operand::Literal(0)),
        exists |j:int,k:int,l:int,h:int| #[trigger] field(s,i,j,r.x)
            && #[trigger] field(s,j,k,r.y) && #[trigger] field(s,k,l,r.z)
            && #[trigger] token(s,l,seq![],h),
{
    let (op,x,y,z)=(r.original,r.x,r.y,r.z);
    let (c,a,j,k,l,h)=choose |c:Seq<u8>,a:int,j:int,k:int,l:int,h:int|
        #[trigger] token(s,0,c,a) && instruction(c,op) &&
        #[trigger] field(s,a,j,x) && #[trigger] field(s,j,k,y) &&
        #[trigger] field(s,k,l,z) && #[trigger] token(s,l,seq![],h);
    token_unique(s,0,b,c,i,a);
    assert(b.len()>0);
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    requires start<=s.len(),
    ensures r.is_ok() ==> field(s@,start as int,r.unwrap().1 as int,r.unwrap().0)
        && r.unwrap().1<=s.len(),
        forall |j:int,a:Operand| #[trigger] field(s@,start as int,j,a)
            && (match a { Operand::Prior(n) => n<row, _ => true })
            ==> r.is_ok() && r.unwrap().0==a && r.unwrap().1 as int==j,
))]
fn argument(s: &[u8], start: usize, slot: usize, row: usize) -> Result<(Operand, usize), Problem> {
    let (b, end) = next(s, start);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |j:int,a:Operand| #[trigger] field(s@,start as int,j,a)
            implies end as int==j && operand(b@,a) by {
            let bytes=choose |bytes:Seq<u8>| #[trigger] token(s@,start as int,bytes,j) && operand(bytes,a);
            token_unique(s@,start as int,b@,bytes,end as int,j);
        }
    }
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> instruction(b@,r.unwrap()),
        forall |op:GraphOp| #[trigger] instruction(b@,op) ==> r.is_ok() && r.unwrap()==op,
))]
fn read_op(b: &[u8]) -> Result<GraphOp, Problem> {
    let op = if crate::mismatch(b, &[b'p', b'l', b'u', b's']).is_none() {
        GraphOp::Plus
    } else if crate::mismatch(b, &[b'm', b'i', b'n', b'u', b's']).is_none() {
        GraphOp::Minus
    } else if crate::mismatch(b, &[b'n', b'e', b'g']).is_none() {
        GraphOp::Neg
    } else if crate::mismatch(b, &[b'm', b'e', b'e', b't']).is_none() {
        GraphOp::Meet
    } else if crate::mismatch(b, &[b'a', b'n', b'd']).is_none() {
        GraphOp::And
    } else if crate::mismatch(b, &[b'o', b'r']).is_none() {
        GraphOp::Or
    } else if crate::mismatch(b, &[b'x', b'o', b'r']).is_none() {
        GraphOp::Xor
    } else if crate::mismatch(b, &[b's', b'h', b'l']).is_none() {
        GraphOp::Shl
    } else if crate::mismatch(b, &[b's', b'h', b'r']).is_none() {
        GraphOp::Shr
    } else if crate::mismatch(b, &[b's', b't', b'e', b'p']).is_none() {
        GraphOp::Step
    } else if crate::mismatch(b, &[b'h', b'i', b't']).is_none() {
        GraphOp::Hit
    } else if crate::mismatch(b, &[b'd', b'o', b't']).is_none() {
        GraphOp::Dot
    } else if crate::mismatch(b, &[b's', b'p', b'i', b'n']).is_none() {
        GraphOp::Spin
    } else if crate::mismatch(b, &[b'm', b'u', b'l', b'q']).is_none() {
        GraphOp::Mulq
    } else if crate::mismatch(b, &[b'c', b'r', b't']).is_none() {
        GraphOp::Crt
    } else if crate::mismatch(b, &[b't', b'i', b'c', b'k']).is_none() {
        GraphOp::Tick
    } else if crate::mismatch(b, &[b't', b'i', b'm', b'e', b's']).is_none() {
        GraphOp::Times
    } else if crate::mismatch(b, &[b'q', b'u', b'o', b't']).is_none() {
        GraphOp::Quot
    } else if crate::mismatch(b, &[b'r', b'e', b'm']).is_none() {
        GraphOp::Rem
    } else if crate::mismatch(b, &[b'd', b'i', b'v']).is_none() {
        GraphOp::Div
    } else if crate::mismatch(b, &[b'm', b'o', b'd']).is_none() {
        GraphOp::Mod
    } else if crate::mismatch(b, &[b'c', b'o', b'u', b'n', b't']).is_none() {
        GraphOp::Count
    } else if crate::mismatch(b, &[b'e', b'y', b'e', b's']).is_none() {
        GraphOp::Eyes
    } else if crate::mismatch(b, &[b's', b'h', b'e', b'l', b'l']).is_none() {
        GraphOp::Shell
    } else if crate::mismatch(b, &[b'z', b'o', b'o', b'm']).is_none() {
        GraphOp::Zoom
    } else if crate::mismatch(b, &[b'c', b'e', b'l', b'l']).is_none() {
        GraphOp::Cell
    } else if crate::mismatch(b, &[b'c', b'o', b'n', b'j']).is_none() {
        GraphOp::Conj
    } else if crate::mismatch(b, &[b's', b'h', b'a', b'd', b'o', b'w']).is_none() {
        GraphOp::Shadow
    } else if crate::mismatch(b, &[b'p', b'i', b'n', b'c', b'h']).is_none() {
        GraphOp::Pinch
    } else if crate::mismatch(b, &[b'c', b'o', b'h', b'e', b'r', b'e', b'n', b'c', b'e']).is_none() {
        GraphOp::Coherence
    } else if crate::mismatch(b, &[b't', b'r', b'a', b'n', b's', b'p', b'o', b's', b'e']).is_none() {
        GraphOp::Transpose
    } else if crate::mismatch(b, &[b'p', b'l', b'a', b'n', b'e']).is_none() {
        GraphOp::Plane
    } else if crate::mismatch(b, &[b'n', b'o', b'1', b'1']).is_none() {
        GraphOp::No11
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |p:GraphOp| ! #[trigger] instruction(b@,p) by {
                reveal(instruction);
            }
        }
        return Err(Problem::Operation);
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        match op {
            GraphOp::Step=>assert(ext_equal(b@,seq![115u8,116u8,101u8,112u8])),
            GraphOp::Hit=>assert(ext_equal(b@,seq![104u8,105u8,116u8])),
            GraphOp::Dot=>assert(ext_equal(b@,seq![100u8,111u8,116u8])),
            GraphOp::Spin=>assert(ext_equal(b@,seq![115u8,112u8,105u8,110u8])),
            GraphOp::Mulq=>assert(ext_equal(b@,seq![109u8,117u8,108u8,113u8])),
            GraphOp::Crt=>assert(ext_equal(b@,seq![99u8,114u8,116u8])),
            GraphOp::Tick=>assert(ext_equal(b@,seq![116u8,105u8,99u8,107u8])),
            GraphOp::Times=>assert(ext_equal(b@,seq![116u8,105u8,109u8,101u8,115u8])),
            GraphOp::Quot=>assert(ext_equal(b@,seq![113u8,117u8,111u8,116u8])),
            GraphOp::Rem=>assert(ext_equal(b@,seq![114u8,101u8,109u8])),
            GraphOp::Div=>assert(ext_equal(b@,seq![100u8,105u8,118u8])),
            GraphOp::Mod=>assert(ext_equal(b@,seq![109u8,111u8,100u8])),
            GraphOp::Count=>assert(ext_equal(b@,seq![99u8,111u8,117u8,110u8,116u8])),
            GraphOp::Eyes=>assert(ext_equal(b@,seq![101u8,121u8,101u8,115u8])),
            GraphOp::Shell=>assert(ext_equal(b@,seq![115u8,104u8,101u8,108u8,108u8])),
            GraphOp::Zoom=>assert(ext_equal(b@,seq![122u8,111u8,111u8,109u8])),
            GraphOp::Cell=>assert(ext_equal(b@,seq![99u8,101u8,108u8,108u8])),
            GraphOp::Conj=>assert(ext_equal(b@,seq![99u8,111u8,110u8,106u8])),
            GraphOp::Shadow=>assert(ext_equal(b@,seq![115u8,104u8,97u8,100u8,111u8,119u8])),
            GraphOp::Pinch=>assert(ext_equal(b@,seq![112u8,105u8,110u8,99u8,104u8])),
            GraphOp::Coherence=>assert(ext_equal(b@,seq![99u8,111u8,104u8,101u8,114u8,101u8,110u8,99u8,101u8])),
            GraphOp::Transpose=>assert(ext_equal(b@,seq![116u8,114u8,97u8,110u8,115u8,112u8,111u8,115u8,101u8])),
            GraphOp::Plane=>assert(ext_equal(b@,seq![112u8,108u8,97u8,110u8,101u8])),
            GraphOp::No11=>assert(ext_equal(b@,seq![110u8,111u8,49u8,49u8])),
            GraphOp::Shl=>assert(ext_equal(b@,seq![115u8,104u8,108u8])),
            GraphOp::Shr=>assert(ext_equal(b@,seq![115u8,104u8,114u8])),
            GraphOp::Meet=>assert(ext_equal(b@,seq![109u8,101u8,101u8,116u8])),
            GraphOp::And=>assert(ext_equal(b@,seq![97u8,110u8,100u8])),
            GraphOp::Or=>assert(ext_equal(b@,seq![111u8,114u8])),
            GraphOp::Xor=>assert(ext_equal(b@,seq![120u8,111u8,114u8])),
            GraphOp::Plus=>assert(ext_equal(b@,seq![112u8,108u8,117u8,115u8])),
            GraphOp::Minus=>assert(ext_equal(b@,seq![109u8,105u8,110u8,117u8,115u8])),
            GraphOp::Neg=>assert(ext_equal(b@,seq![110u8,101u8,103u8])),
        }
        assert(instruction(b@,op)) by { reveal(instruction); }
        assert forall |p:GraphOp| #[trigger] instruction(b@,p) implies p==op by {
            instruction_unique(b@,p,op);
        }
    }
    Ok(op)
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    ensures r.is_ok() ==> match r.unwrap() {
        None=>empty(s@),
        Some(row)=>denotes(s@,prior@,row),
    },
        empty(s@) || (exists |w:Row| #[trigger] denotes(s@,prior@,w)) ==> r.is_ok(),
))]
fn read_line(s: &[u8], prior: &[u64]) -> Result<Option<Row>, Problem> {
    let (b, i) = next(s, 0);
    if b.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(b@,seq![])); assert(empty(s@));}
        return Ok(None);
    }
    let row = prior.len();
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! {
        let ghost w=choose |w:Row| denotes(s@,prior@,w);
        let ghost legal=exists |r:Row| denotes(s@,prior@,r);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if empty(s@) {
            let h=choose |h:int| #[trigger] token(s@,0,seq![],h);
            token_unique(s@,0,b@,seq![],i as int,h);
        }
        if legal { line_fields(s@,prior@,w,b@,i as int); }
        assert(!empty(s@));
        assert(legal ==> row<LIMIT);
    }
    #[cfg(verus_keep_ghost)]
    vstd::prelude::proof_decl! {
        let ghost (jx,ky,lz,tail)=choose |j:int,k:int,l:int,h:int|
            #[trigger] field(s@,i as int,j,w.x) && #[trigger] field(s@,j,k,w.y)
            && #[trigger] field(s@,k,l,w.z) && #[trigger] token(s@,l,seq![],h);
    }
    if row >= LIMIT {
        return Err(Problem::Limit);
    }
    let op = read_op(b)?;
    #[cfg(verus_keep_ghost)]
    proof! { assert(legal ==> op==w.original); }
    let (x, j) = argument(s, i, 1, row)?;
    #[cfg(verus_keep_ghost)]
    proof! { assert(legal ==> x==w.x && j==jx); }
    let (y, k) = argument(s, j, 2, row)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        if legal {
            assert(op==w.original && x==w.x && y==w.y && j==jx && k==ky);
        }
    }
    // Defer a padding diagnostic until the preceding operands have been checked.
    let ternary = matches!(op, GraphOp::Step | GraphOp::Hit | GraphOp::Crt | GraphOp::Spin | GraphOp::Mulq);
    let (z, end) = if ternary { argument(s, k, 3, row)? } else { (Operand::Literal(0), k) };
    #[cfg(verus_keep_ghost)]
    proof! {
        if legal {
            assert(z==w.z && (ternary ==> end==lz));
            assert(graph_value(op,x,y,z,prior@).is_some());
        }
    }
    let Some(v) = evaluate(op, x, y, z, prior) else {
        return Err(match op {
            GraphOp::Spin | GraphOp::Mulq => Problem::ComponentDomain,
            GraphOp::Step | GraphOp::Hit => Problem::TransitionDomain,
            GraphOp::Crt => Problem::CrtDomain,
            GraphOp::Tick => Problem::TickDomain,
            GraphOp::Quot | GraphOp::Rem | GraphOp::Div | GraphOp::Mod => Problem::DivisionDomain,
            GraphOp::Count | GraphOp::Eyes | GraphOp::Shell => Problem::CountDomain,
            GraphOp::Zoom | GraphOp::Cell | GraphOp::Conj | GraphOp::Shadow => Problem::FieldDomain,
            GraphOp::Pinch | GraphOp::Coherence | GraphOp::Transpose => Problem::MatrixPadding,
            GraphOp::Plane => Problem::PlaneDomain,
            GraphOp::No11 => Problem::No11Padding,
            GraphOp::Shl | GraphOp::Shr => Problem::ShiftDistance,
            _ => Problem::NegPadding,
        });
    };
    let l = if ternary {
        end
    } else {
        let (padding, l) = argument(s, k, 3, row)?;
        #[cfg(verus_keep_ghost)]
        proof! { assert(legal ==> padding==w.z && l==lz); }
        if !matches!(padding, Operand::Literal(0)) { return Err(Problem::Padding); }
        l
    };
    let (extra, _h) = next(s, l);
    #[cfg(verus_keep_ghost)]
    proof! {
        if legal {
            assert(l==lz);
            token_unique(s@,l as int,extra@,seq![],_h as int,tail);
        }
    }
    if !extra.is_empty() {
        return Err(Problem::Extra);
    }
    let name = graph_name(row as u64, op, x, y, z);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(extra@,seq![]));
        assert(form(s@,op,x,y,z));
    }
    Ok(Some(Row {
        original: op,
        x,
        y,
        z,
        name,
        op: v.operation,
        left: v.left,
        right: v.right,
        third: v.third,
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
        r.is_ok() <==> admissible(src@),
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
        #[cfg(verus_keep_ghost)]
        proof! {
            if admissible(src@) {
                let (ps,rs)=choose |ps:Seq<u64>,rs:Seq<Row>|
                    #[trigger] parsed(src@,src@.len() as int,ps,rs) && rs.len()>0;
                next_admissible(src@,src@.len() as int,ps,rs,i as int,prior@,rows@,end as int,bytes@);
            }
        }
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
        #[cfg(verus_keep_ghost)]
        proof! {
            if admissible(src@) {
                let (ps,rs)=choose |ps:Seq<u64>,rs:Seq<Row>|
                    #[trigger] parsed(src@,src@.len() as int,ps,rs) && rs.len()>0;
                parsed_unique(src@,i as int,prior@,ps,rows@,rs);
            }
        }
        return Err(Error {
            line: 0,
            problem: Problem::Empty,
        });
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(admissible(src@));}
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
    &&& r.op==q.op && r.result==q.result
    &&& if shift(r.original) && r.right<64 {
        let left=r.original==GraphOp::Shl;
        let d=r.right as u32;
        q.left==routed(left,r.left,d) && q.right==keep(left,d)
    } else if transition(r.original) {
        (q.left,q.right)==transition_inputs(r.original==GraphOp::Step,r.left,r.right,r.third)
    } else if component(r.original) && r.third<4 {
        (q.left,q.right)==component_inputs(r.left,r.right,r.third,r.original!=GraphOp::Mulq)
    } else if r.original==GraphOp::Crt && crt_domain(r.left,r.right,r.third) {
        (q.left,q.right)==crt_inputs(r.left,r.right,r.third)
    } else if r.original==GraphOp::Times {
        (q.left,q.right)==product_inputs(r.left,r.right)
    } else if r.original==GraphOp::Tick && r.right>0 {
        (q.left,q.right)==tick_inputs(r.left,r.right)
    } else if divides(r.original,r.left,r.right) {
        (q.left,q.right)==division_inputs(r.original,r.left,r.right)
    } else if count_op(r.original) {
        (q.left,q.right)==count_inputs(r.original,r.left)
    } else if field_op(r.original) {
        (q.left,q.right)==field_inputs(r.original,r.left,r.right)
    } else if matrix(r.original) {
        q.left==matrix_input(r.original,r.left) && q.right==matrix_mask(r.original)
    } else if board_op(r.original) {
        let plane=r.original==GraphOp::Plane;
        q.left==part(plane,r.left,r.right,true,64) && q.right==part(plane,r.left,r.right,false,64)
    } else { r.left==q.left && r.right==q.right }
}
proof fn token_unique(s:Seq<u8>,start:int,b:Seq<u8>,c:Seq<u8>,end:int,finish:int)
    requires token(s,start,b,end),token(s,start,c,finish),
    ensures end==finish,b==c,
{
    reveal(token);
    let i=end-b.len();
    let j=finish-c.len();
    if i<j {
        assert(space(s[i]));
        if b.len()==0 { assert(i<s.len() && s[i]==35); }
        else { assert(word(s[i])); }
    }
    if j<i {
        assert(space(s[j]));
        if c.len()==0 { assert(j<s.len() && s[j]==35); }
        else { assert(word(s[j])); }
    }
    assert(i==j);
    if end<finish { assert(word(s[end]) && !word(s[end])); }
    if finish<end { assert(word(s[finish]) && !word(s[finish])); }
}

proof fn empty_has_no_instruction(s:Seq<u8>,prior:Seq<u64>,r:Row)
    requires empty(s),denotes(s,prior,r),
    ensures false,
{
    let e=choose |h:int| #[trigger] token(s,0,seq![],h);
    let (op,x,y,z)=(r.original,r.x,r.y,r.z);
    let (b,i,j,k,l,h)=choose |b:Seq<u8>,i:int,j:int,k:int,l:int,h:int|
        #[trigger] token(s,0,b,i) && instruction(b,op) &&
        #[trigger] field(s,i,j,x) && #[trigger] field(s,j,k,y) &&
        #[trigger] field(s,k,l,z) &&
        #[trigger] token(s,l,seq![],h);
    token_unique(s,0,b,seq![],i,e);
    assert(b.len()>0);
}

/// Index the physical-line derivation by executable row, skipping comments.
pub proof fn parsed_row(src:Seq<u8>,end:int,prior:Seq<u64>,rows:Seq<Row>,i:int)
    requires parsed(src,end,prior,rows),0<=i<rows.len(),
    ensures prior[i]==rows[i].result,
        exists |s:Seq<u8>| #[trigger] denotes(s,prior.take(i),rows[i]),
    decreases end,
{
    reveal_with_fuel(parsed,2);
    let (start,s)=choose |start:int,s:Seq<u8>|
        #[trigger] physical(src,start,end,s) &&
        ((empty(s) && parsed(src,start,prior,rows)) ||
          (rows.len()>0 && prior.last()==rows.last().result &&
           denotes(s,prior.drop_last(),rows.last()) &&
           parsed(src,start,prior.drop_last(),rows.drop_last())));
    if empty(s) && parsed(src,start,prior,rows) {
        parsed_row(src,start,prior,rows,i);
    } else if i+1==rows.len() {
        assert(ext_equal(prior.take(i),prior.drop_last()));
        assert(denotes(s,prior.take(i),rows[i]));
    } else {
        parsed_row(src,start,prior.drop_last(),rows.drop_last(),i);
        assert(ext_equal(prior.drop_last().take(i),prior.take(i)));
        assert(rows.drop_last()[i]==rows[i]);
    }
}

proof fn breaks_between_lines(src:Seq<u8>,end:int,prior:Seq<u64>,rows:Seq<Row>)
    requires parsed(src,end,prior,rows),0<end<src.len(),
    ensures src[end-1]==10,
{
    reveal_with_fuel(parsed,2);
    let (start,s)=choose |start:int,s:Seq<u8>|
        #[trigger] physical(src,start,end,s) &&
        ((empty(s) && parsed(src,start,prior,rows)) ||
          (rows.len()>0 && prior.last()==rows.last().result &&
           denotes(s,prior.drop_last(),rows.last()) &&
           parsed(src,start,prior.drop_last(),rows.drop_last())));
    assert(end==start+s.len()+1);
}
proof fn same_physical_line(src:Seq<u8>,i:int,j:int,end:int,s:Seq<u8>,t:Seq<u8>)
    requires physical(src,i,end,s),physical(src,j,end,t),
        i==0 || src[i-1]==10,
        j==0 || src[j-1]==10,
    ensures i==j,s==t,
{
    let m=i+s.len();
    let n=j+t.len();
    if m<n {
        assert(m<src.len());
        assert(end==m+1 && n==end);
        assert(j<=m<n);
        assert(src[m]==10 && src[m]!=10);
    }
    if n<m {
        assert(n<src.len());
        assert(end==n+1 && m==end);
        assert(i<=n<m);
        assert(src[n]==10 && src[n]!=10);
    }
    assert(m==n);
    if i<j {
        assert(i<=j-1<m);
        assert(src[j-1]==10 && src[j-1]!=10);
    }
    if j<i {
        assert(j<=i-1<n);
        assert(src[i-1]==10 && src[i-1]!=10);
    }
}

proof fn field_unique(s:Seq<u8>,i:int,j:int,k:int,
    x:Operand,y:Operand)
    requires field(s,i,j,x),field(s,i,k,y),
    ensures j==k,x==y,
{
    let b=choose |b:Seq<u8>| #[trigger] token(s,i,b,j) && operand(b,x);
    let c=choose |c:Seq<u8>| #[trigger] token(s,i,c,k) && operand(c,y);
    token_unique(s,i,b,c,j,k);
}


proof fn form_unique(s:Seq<u8>,op:GraphOp,p:GraphOp,x:Operand,y:Operand,z:Operand,u:Operand,v:Operand,w:Operand)
    requires form(s,op,x,y,z),form(s,p,u,v,w),
    ensures op==p,x==u,y==v,z==w,
{
    hide(field);
    hide(operand);
    let (b,i,j,k,l,h)=choose |b:Seq<u8>,i:int,j:int,k:int,l:int,h:int|
        #[trigger] token(s,0,b,i) && instruction(b,op) &&
        #[trigger] field(s,i,j,x) && #[trigger] field(s,j,k,y) &&
        #[trigger] field(s,k,l,z) && #[trigger] token(s,l,seq![],h);
    let (c,a,d,e,f,g)=choose |c:Seq<u8>,a:int,d:int,e:int,f:int,g:int|
        #[trigger] token(s,0,c,a) && instruction(c,p) &&
        #[trigger] field(s,a,d,u) && #[trigger] field(s,d,e,v) &&
        #[trigger] field(s,e,f,w) && #[trigger] token(s,f,seq![],g);
    token_unique(s,0,b,c,i,a);
    instruction_unique(b,op,p);
    field_unique(s,i,j,d,x,u);
    field_unique(s,j,k,e,y,v);
    field_unique(s,k,l,f,z,w);
}

pub open spec fn equal_row(r:Row,t:Row)->bool {
    &&& r.original==t.original && r.x==t.x && r.y==t.y && r.z==t.z
    &&& r.name@==t.name@
    &&& r.op==t.op && r.left==t.left && r.right==t.right && r.third==t.third && r.result==t.result
}

proof fn denotes_unique(s:Seq<u8>,prior:Seq<u64>,r:Row,t:Row)
    requires denotes(s,prior,r),denotes(s,prior,t),
    ensures equal_row(r,t),
{
    form_unique(s,r.original,t.original,r.x,r.y,r.z,t.x,t.y,t.z);
}

proof fn physical_bounds(src:Seq<u8>,i:int,end:int,s:Seq<u8>)
    requires physical(src,i,end,s),
    ensures 0<=i<end<=src.len(),
{}

pub proof fn parsed_unique(src:Seq<u8>,end:int,prior:Seq<u64>,ps:Seq<u64>,rows:Seq<Row>,rs:Seq<Row>)
    requires parsed(src,end,prior,rows),parsed(src,end,ps,rs),
    ensures prior==ps,rows.len()==rs.len(),
        forall |k:int| 0<=k<rows.len() ==> #[trigger] equal_row(rows[k],rs[k]),
    decreases end,
{
    hide(physical);
    hide(denotes);
    hide(empty);
    reveal_with_fuel(parsed,2);
    if end==0 {
        assert(rows.len()==0 && rs.len()==0);
        assert(ext_equal(prior,ps));
    } else {
        let (i,s)=choose |i:int,s:Seq<u8>| #[trigger] physical(src,i,end,s)
            && ((empty(s) && parsed(src,i,prior,rows))
                || (rows.len()>0 && prior.last()==rows.last().result && denotes(s,prior.drop_last(),rows.last())
                    && parsed(src,i,prior.drop_last(),rows.drop_last())));
        let (j,t)=choose |j:int,t:Seq<u8>| #[trigger] physical(src,j,end,t)
            && ((empty(t) && parsed(src,j,ps,rs))
                || (rs.len()>0 && ps.last()==rs.last().result && denotes(t,ps.drop_last(),rs.last())
                    && parsed(src,j,ps.drop_last(),rs.drop_last())));
        physical_bounds(src,i,end,s);
        physical_bounds(src,j,end,t);
        if i>0 {
            if empty(s) {
                if parsed(src,i,prior,rows) { breaks_between_lines(src,i,prior,rows); }
                else { empty_has_no_instruction(s,prior.drop_last(),rows.last()); }
            } else { breaks_between_lines(src,i,prior.drop_last(),rows.drop_last()); }
        }
        if j>0 {
            if empty(t) {
                if parsed(src,j,ps,rs) { breaks_between_lines(src,j,ps,rs); }
                else { empty_has_no_instruction(t,ps.drop_last(),rs.last()); }
            } else { breaks_between_lines(src,j,ps.drop_last(),rs.drop_last()); }
        }
        same_physical_line(src,i,j,end,s,t);
        if empty(s) {
            if !parsed(src,i,prior,rows) { empty_has_no_instruction(s,prior.drop_last(),rows.last()); }
            if !parsed(src,i,ps,rs) { empty_has_no_instruction(s,ps.drop_last(),rs.last()); }
            parsed_unique(src,i,prior,ps,rows,rs);
        } else {
            let a=prior.drop_last();
            let b=ps.drop_last();
            let r=rows.drop_last();
            let u=rs.drop_last();
            parsed_unique(src,i,a,b,r,u);
            denotes_unique(s,a,rows.last(),rs.last());
            assert(a==b && prior.len()==ps.len());
            assert(prior.last()==ps.last());
            assert forall |k:int| 0<=k<prior.len() implies prior[k]==ps[k] by {
                if k<a.len() {assert(prior[k]==a[k] && ps[k]==b[k]);}
                else {assert(k==prior.len()-1);}
            }
            assert(ext_equal(prior,ps));
            assert forall |k:int| 0<=k<rows.len() implies #[trigger] equal_row(rows[k],rs[k]) by {
                if k<r.len() {assert(rows[k]==r[k] && rs[k]==u[k]);}
                else {assert(k==rows.len()-1);}
            }
        }
    }
}

pub open spec fn admissible(src:Seq<u8>)->bool {
    src.len()<=524288 && exists |ps:Seq<u64>,rs:Seq<Row>|
        #[trigger] parsed(src,src.len() as int,ps,rs) && rs.len()>0
}

// Walk the specification backwards to the scanner's current prefix. A
// physical line cannot straddle the newline ending that prefix.
proof fn next_admissible(src:Seq<u8>,end:int,ps:Seq<u64>,rs:Seq<Row>,
    i:int,prior:Seq<u64>,rows:Seq<Row>,j:int,s:Seq<u8>)
    requires parsed(src,end,ps,rs),parsed(src,i,prior,rows),physical(src,i,j,s),i<end,
    ensures empty(s) || exists |r:Row| #[trigger] denotes(s,prior,r),
    decreases end,
{
    hide(denotes);
    hide(empty);
    reveal_with_fuel(parsed,2);
    let (start,t)=choose |start:int,t:Seq<u8>| #[trigger] physical(src,start,end,t)
        && ((empty(t) && parsed(src,start,ps,rs))
            || (rs.len()>0 && ps.last()==rs.last().result && denotes(t,ps.drop_last(),rs.last())
                && parsed(src,start,ps.drop_last(),rs.drop_last())));
    if start<i {
        breaks_between_lines(src,i,prior,rows);
        assert(start<=i-1<start+t.len());
        assert(src[i-1]!=10);
    }
    if i<start {
        if empty(t) && parsed(src,start,ps,rs) {
            next_admissible(src,start,ps,rs,i,prior,rows,j,s);
        } else {
            next_admissible(src,start,ps.drop_last(),rs.drop_last(),i,prior,rows,j,s);
        }
    } else {
        assert(i==start);
        if s.len()<t.len() {assert(src[i+s.len()]!=10);}
        if t.len()<s.len() {assert(src[i+t.len()]!=10);}
        assert(s==t);
        if !empty(s) {
            parsed_unique(src,i,prior,ps.drop_last(),rows,rs.drop_last());
            assert(denotes(s,prior,rs.last()));
        }
    }
}

// A receiver may use its own parsing derivation of the same input bytes.
pub proof fn recover_questions(g:Seq<u8>,src:Seq<u8>,target:Seq<u8>,n:usize,
    prior:Seq<u64>,rows:Seq<Row>)
    requires bound_graph(g,src,target,n),parsed(src,src.len() as int,prior,rows),
    ensures rows.len()==n,
        exists |qs:Seq<Question>| {
            &&& qs.len()==n
            &&& forall |i:int| 0<=i<n ==> #[trigger] same_row(rows[i],qs[i])
            &&& #[trigger] through(target,g,qs,n as int,target.len() as usize)
        },
{
    let (ps,rs,qs)=choose |ps:Seq<u64>,rs:Seq<Row>,qs:Seq<Question>| {
        &&& rs.len()==n && qs.len()==n
        &&& #[trigger] parsed(src,src.len() as int,ps,rs)
        &&& forall |i:int| 0<=i<n ==> #[trigger] same_row(rs[i],qs[i])
        &&& #[trigger] through(target,g,qs,n as int,target.len() as usize)
    };
    parsed_unique(src,src.len() as int,prior,ps,rows,rs);
    assert forall |i:int| 0<=i<n implies #[trigger] same_row(rows[i],qs[i]) by {
        assert(equal_row(rows[i],rs[i]));
        assert(same_row(rs[i],qs[i]));
    }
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
        let (left, right) = match row.original {
            GraphOp::Step | GraphOp::Hit =>
                transition_parts(matches!(row.original, GraphOp::Step), row.left, row.right, row.third),
            GraphOp::Dot | GraphOp::Spin | GraphOp::Mulq => {
                if row.third < 4 {
                    component_parts(row.left, row.right, row.third, !matches!(row.original, GraphOp::Mulq))
                } else {
                    (row.left, row.right)
                }
            }
            GraphOp::Crt if row.left < 3 && row.right < 4 && row.third < 5 =>
                crt_parts(row.left, row.right, row.third),
            GraphOp::Times => product_parts(row.left, row.right),
            GraphOp::Tick if row.right != 0 => tick_parts(row.left, row.right),
            GraphOp::Quot | GraphOp::Rem | GraphOp::Div | GraphOp::Mod => {
                if row.right != 0 && (row.left != 0 || matches!(row.original, GraphOp::Div | GraphOp::Mod)) {
                    division_parts(row.original, row.left, row.right)
                } else {
                    (row.left, row.right)
                }
            }
            GraphOp::Count | GraphOp::Eyes | GraphOp::Shell => count_parts(row.original, row.left),
            GraphOp::Zoom | GraphOp::Cell | GraphOp::Conj | GraphOp::Shadow =>
                field_parts(row.original,row.left,row.right),
            GraphOp::Pinch | GraphOp::Coherence | GraphOp::Transpose =>
                matrix_parts(row.original,row.left),
            GraphOp::Plane | GraphOp::No11 =>
                board_parts(matches!(row.original,GraphOp::Plane), row.left, row.right),
            GraphOp::Shl if row.right < 64 => {
                let d = row.right as u32;
                let bits = if d == 0 { row.left } else { (row.left << d) | (row.left >> (64-d)) };
                (bits, u64::MAX << d)
            }
            GraphOp::Shr if row.right < 64 => {
                let d = row.right as u32;
                let bits = if d == 0 { row.left } else { (row.left >> d) | (row.left << (64-d)) };
                (bits, u64::MAX >> d)
            }
            _ => (row.left, row.right),
        };
        let q = Question {
            name: &row.name,
            op: row.op,
            left,
            right,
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
    match check_rows(genesis, src, target) {
        Ok(rows) => Ok(rows.len()),
        Err(e) => Err(e),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    ensures r.is_ok() ==> {
        &&& bound_graph(genesis@,src@,target@,r.unwrap()@.len() as usize)
        &&& exists |prior:Seq<u64>| #[trigger] parsed(src@,src@.len() as int,prior,r.unwrap()@)
    },
))]
pub fn check_rows(genesis: &[u8], src: &[u8], target: &[u8]) -> Result<Vec<Row>, GraphError> {
    let rows = match parse(src) {
        Err(e) => return Err(GraphError::Source(e)),
        Ok(rs) => rs,
    };
    let qs = questions(&rows);
    match match_target(genesis, &qs, target) {
        Ok(_n) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                let n=_n;
                let prior=choose |v:Seq<u64>| #[trigger] parsed(src@,src@.len() as int,v,rows@);
                assert(through(target@,genesis@,qs@,n as int,target@.len() as usize));
                assert forall |i:int| 0<=i<n implies #[trigger] same_row(rows@[i],qs@[i]) by {}
                assert(parsed(src@,src@.len() as int,prior,rows@));
                assert(bound_graph(genesis@,src@,target@,n));
            }
            Ok(rows)
        }
        Err(e) => Err(GraphError::Target(e, rows)),
    }
}

#[derive(Debug)]
pub enum Failure {
    Question(GraphError),
    Proof(&'static str),
    Count,
}

/// A successful pair consumes both results, with exactly two theorems per row.
#[cfg_attr(verus_keep_ghost,verus_spec(r =>
    ensures
        r.is_ok() <==> (questions.is_ok() && theorems.is_ok()
            && 0 < questions.unwrap() <= 4096 && theorems.unwrap() == 2 * questions.unwrap()),
        r.is_ok() ==> r.unwrap() == questions.unwrap(),
))]
pub fn pair_results(
    questions: Result<usize, GraphError>,
    theorems: Result<usize, &'static str>,
) -> Result<usize, Failure> {
    match questions {
        Err(e) => Err(Failure::Question(e)),
        Ok(rows) => match theorems {
            Err(e) => Err(Failure::Proof(e)),
            Ok(count) => {
                if rows > 0 && rows <= LIMIT && count == 2 * rows {
                    Ok(rows)
                } else {
                    Err(Failure::Count)
                }
            }
        },
    }
}

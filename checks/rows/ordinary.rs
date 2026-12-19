use super::*;
use omega64mmx_core::arithmetic_question::{columns,field_parts,matrix_parts,board_parts,OK,BAD};
use omega64mm0_core::text::Expected;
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
    let selected = if short {c.result as usize} else {2*(c.result as usize)+c.outgoing as usize};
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

verus! {
fn agrees(body:&[u8],cs:&[Column],op:Operation,w:bool)->(ok:bool)
    requires cs.len()==64,
    ensures ok ==> body@==seq![40u8,32u8]+formula(cs@,op,w)+seq![32u8,41u8],
{
    let mut out=Vec::new();
    out.extend_from_slice(&[b'(',b' ',b'b',b'o',b'a',b'r',b'd']);
    let ghost prefix=seq![40u8,32u8]+board_name();
    assert(ext_equal(out@,prefix+board(cs@,op,w,0)));
    let mut j=0;
    while j<64
        invariant j<=64, cs.len()==64, out@==prefix+board(cs@,op,w,j as int),
        decreases 64-j,
    {
        emit_cell(&mut out,cs[j],op,w);
        assert(board(cs@,op,w,j+1)==board(cs@,op,w,j as int)+cell(cs@[j as int],op,w));
        assert(ext_equal(out@,prefix+board(cs@,op,w,j+1)));
        j+=1;
    }
    out.extend_from_slice(&[b' ',b')']);
    if omega64mmx_core::mismatch(body,&out).is_some(){return false;}
    assert(ext_equal(body@,out@));
    assert(ext_equal(out@,seq![40u8,32u8]+formula(cs@,op,w)+seq![32u8,41u8]));
    true
}
pub open spec fn direct(op:GraphOp)->bool {
    matches!(op, GraphOp::And|GraphOp::Meet|GraphOp::Or|GraphOp::Xor|
        GraphOp::Plus|GraphOp::Minus|GraphOp::Neg)
        || shift(op) || field_op(op) || matrix(op) || board_op(op)
}

// Route resolved operands, including the zero on the left of neg.
// This is only used by the ordinary arm of the receiver.
pub open spec fn route(op:GraphOp,x:u64,y:u64)->(Operation,u64,u64) {
    if shift(op) {
        let left=op==GraphOp::Shl;
        (Operation::And,routed(left,x,y as u32),keep(left,y as u32))
    } else if field_op(op) {
        let (a,b)=field_inputs(op,x,y);
        (field_kind(op),a,b)
    } else if matrix(op) {
        (Operation::And,matrix_input(op,x),matrix_mask(op))
    } else if board_op(op) {
        let plane=op==GraphOp::Plane;
        (Operation::And,part(plane,x,y,true,64),part(plane,x,y,false,64))
    } else {
        match op {
            GraphOp::Plus=>(Operation::Add,x,y),
            GraphOp::Minus=>(Operation::Sub,x,y),
            GraphOp::Neg=>(Operation::Sub,0,y),
            GraphOp::Xor=>(Operation::Xor,x,y),
            GraphOp::Or=>(Operation::Or,x,y),
            _=>(Operation::And,x,y),
        }
    }
}

pub open spec fn answer(op:Operation,x:u64,y:u64)->u64 {
    match op {
        Operation::And=>x & y,Operation::Or=>x | y,Operation::Xor=>x ^ y,
        _=>kernel::canonical(x,y,op==Operation::Sub).value,
    }
}

pub open spec fn chain(op:Operation,x:u64,y:u64)->Seq<Column> {
    let flags=kernel::canonical(x,y,op==Operation::Sub).flags;
    Seq::new(64,|j:int| Column {
        left:bit_at(x,j as usize),right:bit_at(y,j as usize),
        incoming:!logical(op) && flags[j]==1,
        result:bit_at(answer(op,x,y),j as usize),
        outgoing:!logical(op) && flags[j+1]==1,
    })
}

pub open spec fn bodies(t:Expected,i:int,op:GraphOp,x:u64,y:u64)->bool {
    let (kind,a,b)=route(op,x,y);
    let cs=chain(kind,a,b);
    &&& direct(op)
    &&& 0<=i && 2*i+1<t.rows.len()
    &&& t.rows@[2*i].0@==seq![40u8,32u8]+formula(cs,kind,true)+seq![32u8,41u8]
    &&& t.rows@[2*i+1].0@==seq![40u8,32u8]+formula(cs,kind,false)+seq![32u8,41u8]
}

proof fn exact_chain(cs:Seq<Column>,op:Operation,x:u64,y:u64)
    requires cs.len()==64,
        forall |j:int| 0<=j<64 ==> #[trigger] connected(cs,x,y,answer(op,x,y),op,j),
        !logical(op) ==> word(cs,x,y,answer(op,x,y),op)==kernel::canonical(x,y,op==Operation::Sub),
    ensures cs==chain(op,x,y),
{
    let result=answer(op,x,y);
    let w=word(cs,x,y,result,op);
    let expected=chain(op,x,y);
    assert forall |j:int| 0<=j<64 implies #[trigger] cs[j]==expected[j] by {
        assert(connected(cs,x,y,result,op,j));
        if logical(op) {
            assert(!cs[j].outgoing);
            if j>0 {
                assert(connected(cs,x,y,result,op,j-1));
                assert(!cs[j-1].outgoing);
            }
        } else {
            assert(w.flags[j]==cs[j].incoming as int);
            assert(w.flags[j+1]==cs[j].outgoing as int);
        }
    }
    assert(ext_equal(cs,expected));
}

proof fn canonical_pair(t:Expected,i:int,q:Question)
    requires arithmetic(t,i,q),0<=i,2*i+1<t.rows.len(),
    ensures q.result==answer(q.op,q.left,q.right),
        actual(t,2*i,q,chain(q.op,q.left,q.right),true),
        actual(t,2*i+1,q,chain(q.op,q.left,q.right),false),
{
    let cs=choose |cs:Seq<Column>| {
        &&& cs.len()==64
        &&& #[trigger] actual(t,2*i,q,cs,true)
        &&& actual(t,2*i+1,q,cs,false)
        &&& forall |j:int| 0<=j<64 ==> #[trigger] aligned(cs,q,j)
        &&& !logical(q.op) ==> word(cs,q.left,q.right,q.result,q.op)
            ==kernel::canonical(q.left,q.right,q.op==Operation::Sub)
    };
    if logical(q.op) {checked_logic(t,i,q);}
    assert(q.result==answer(q.op,q.left,q.right));
    assert forall |j:int| 0<=j<64 implies
        #[trigger] connected(cs,q.left,q.right,q.result,q.op,j) by {assert(aligned(cs,q,j));}
    exact_chain(cs,q.op,q.left,q.right);
}

proof fn resolve(r:Row,p:Seq<u64>,q:Question)
    requires same_row(r,q),graph_value(r.original,r.x,r.y,r.z,p)==Some((r.op,r.left,r.right,r.third)),
        direct(r.original),
    ensures route(r.original,r.left,r.right)==(q.op,q.left,q.right),
{
    match r.original {
        GraphOp::Zoom|GraphOp::Cell|GraphOp::Conj|GraphOp::Shadow=>{},
        GraphOp::Plane|GraphOp::No11=>{},
        GraphOp::Pinch|GraphOp::Coherence|GraphOp::Transpose=>{},
        GraphOp::Shl|GraphOp::Shr=>{},
        _=>{},
    }
}

pub open spec fn ordinary(t:Expected,i:int,r:Row)->bool {
    &&& bodies(t,i,r.original,r.left,r.right)
    &&& ({let (op,x,y)=route(r.original,r.left,r.right); r.result==answer(op,x,y)})
    &&& exists |q:Question| #[trigger] same_row(r,q) && arithmetic(t,i,q) && row_wiring(r,q)
}
proof fn wired_pair(t:Expected,i:int,r:Row,p:Seq<u64>,q:Question)
    requires 0<=i,2*i+1<t.rows.len(),direct(r.original),same_row(r,q),arithmetic(t,i,q),
        graph_value(r.original,r.x,r.y,r.z,p)==Some((r.op,r.left,r.right,r.third)),
    ensures ordinary(t,i,r),
{
    if shift(r.original) {
        checked_shift(t,i,q,r.original==GraphOp::Shl,r.left,r.right);
    } else if board_op(r.original) {
        checked_board(t,i,q,r.original==GraphOp::Plane,r.left,r.right);
    } else if matrix(r.original) {
        checked_matrix(t,i,q,r.original,r.left);
    } else if field_op(r.original) {
        checked_field(t,i,q,r.original,r.left,r.right);
    }
    assert(row_wiring(r,q));
    resolve(r,p,q);
    canonical_pair(t,i,q);
}

pub fn plain(t:Expected,i:usize,row:&Row,mmb:&[u8],n:usize,Ghost(p):Ghost<Seq<u64>>)->(ok:bool)
    requires 2*i+1<t.rows.len(),n==t.rows.len(),n%2==0,text::canonical_text(t),fixed_target(t),
        reference::established(omega64mm0_core::GENESIS@),omega64mm0_core::checked(t.source.0@,mmb@,n),
        crate::named(t,i as int,*row),exists |a:Seq<u8>| #[trigger] denotes(a,p,*row),
    ensures ok ==> ordinary(t,i as int,*row),
{
    let (left,right)=match row.original {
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
        GraphOp::Meet|GraphOp::And|GraphOp::Or|GraphOp::Xor|GraphOp::Plus|GraphOp::Minus|GraphOp::Neg=>(row.left,row.right),
        _=>return false,
    };
    let q=Question{name:&row.name,op:row.op,left,right,result:row.result};
    let cs=match columns(q.op,left,right,q.result){Some(v)=>v,None=>return false};
    if !agrees(t.rows[2*i].0,&cs,q.op,true) || !agrees(t.rows[2*i+1].0,&cs,q.op,false){return false;}
    proof {
        statement_tokens();
        assert(actual(t,2*i,q,cs@,true));
        assert(actual(t,2*i+1,q,cs@,false));
        column_slots(cs@,left,right,q.result,q.op,0);
        assert forall |j:int| 0<=j<64 implies #[trigger] aligned(cs@,q,j) by {
            column_slots(cs@,left,right,q.result,q.op,j);
        }
        assert(matched(t,i as int,q));
        checked_word(t,mmb@,n/2,i as int,q);
        let r=*row;
        let s=choose |a:Seq<u8>| #[trigger] denotes(a,p,r);
        assert(denotes(s,p,r));
        assert(same_row(r,q));
        wired_pair(t,i as int,r,p,q);
    }
    true
}
}

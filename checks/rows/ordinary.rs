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
pub open spec fn ordinary(t:Expected,i:int,r:Row)->bool {
    &&& !(transition(r.original) || component(r.original) || r.original==GraphOp::Crt ||
          r.original==GraphOp::Tick || r.original==GraphOp::Times || count_op(r.original) || division_op(r.original))
    &&& exists |q:Question| #[trigger] same_row(r,q) && arithmetic(t,i,q) && row_wiring(r,q)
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
        if shift(r.original) {
            checked_shift(t,i as int,q,r.original==GraphOp::Shl,r.left,r.right);
        } else if board_op(r.original) {
            checked_board(t,i as int,q,r.original==GraphOp::Plane,r.left,r.right);
        } else if matrix(r.original) {
            checked_matrix(t,i as int,q,r.original,r.left);
        } else if field_op(r.original) {
            checked_field(t,i as int,q,r.original,r.left,r.right);
        }
        assert(row_wiring(r,q));
    }
    true
}
}

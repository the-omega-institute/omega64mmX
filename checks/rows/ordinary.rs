use super::*;
use omega64mmx_core::arithmetic_question::{columns,field_parts,matrix_parts,board_parts,OK,BAD};
use omega64mm0_core::text::Expected;
#[cfg(verus_keep_ghost)]
use omega64mm0_core::conversion::Definition;
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::{part_at,part_bit,parts_cover};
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

// For a routed word, both statements have to name the same definition
// in every column. Keep both inputs visible even if one masks the other.
pub open spec fn gate(t:Expected,d:Seq<Definition>,w:kernel::LogicWord,j:u64)->bool {
    let a=bit_at(w.x,j as usize);
    let b=bit_at(w.y,j as usize);
    let v=if w.base==5 {a && b} else if w.base==9 {a || b} else {a!=b};
    let id=kernel::logic_id(w.base,w.x,w.y,j as usize);
    &&& id==w.base+2*(a as int)+(b as int)
    &&& t.names@[id].0@==reference::logic_name(id)
    &&& file::definition_at(t,d,id-3)
    &&& kernel::head(d,id)==Some(v as usize)
    &&& bit_at(w.value,j as usize)==v
}

proof fn checked_gate(t:Expected,m:Seq<u8>,d:Seq<Definition>,k:int,w:kernel::LogicWord,j:u64)
    requires j<64,kernel::fixed_library(t,d),file::accepted(m,t),
        text::canonical_text(t),reference::established(omega64mm0_core::GENESIS@),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),kernel::logic_request(t,k,w),
    ensures gate(t,d,w,j),file::conclusion(t,d,k),w.value==kernel::logic_value(w.base,w.x,w.y),
{
    kernel::logic_from_checked(t.source.0@,m,t.rows.len(),t,k,w);
    let a=w.x;
    let b=w.y;
    let z=w.value;
    assert((a>>j)&1<=1 && (b>>j)&1<=1 && (z>>j)&1<=1) by(bit_vector);
    if w.base==5 {
        assert(((z>>j)&1==1)==(((a>>j)&1==1) && ((b>>j)&1==1))) by(bit_vector) requires z==a & b;
    } else if w.base==9 {
        assert(((z>>j)&1==1)==(((a>>j)&1==1) || ((b>>j)&1==1))) by(bit_vector) requires z==a | b;
    } else {
        assert(((z>>j)&1==1)==(((a>>j)&1==1) != ((b>>j)&1==1))) by(bit_vector) requires z==a ^ b;
    }
    kernel::logic_entry(t,m,d,w.base,a,b,j as usize);
    assert(file::definition_at(t,d,kernel::logic_id(w.base,a,b,j as usize)-3));
    assert(file::conclusion(t,d,k));
}

pub open spec fn routed_op(op:GraphOp)->bool {
    shift(op) || board_op(op) || field_op(op)
        || matches!(op,GraphOp::And|GraphOp::Meet|GraphOp::Or|GraphOp::Xor)
}

pub open spec fn routed_domain(op:GraphOp,x:u64,y:u64)->bool {
    if shift(op) {y<64}
    else if op==GraphOp::Plane {x<64 && y<64 && x & y==y}
    else if op==GraphOp::No11 {x==0 && y==0}
    else if field_op(op) {field_domain(op,x,y)}
    else {routed_op(op)}
}

pub open spec fn routed_word(op:GraphOp,x:u64,y:u64,z:u64)->kernel::LogicWord {
    let (kind,a,b)=route(op,x,y);
    kernel::LogicWord{base:if kind==Operation::And {5int} else if kind==Operation::Or {9int} else {13int},
        x:a,y:b,value:z}
}

pub open spec fn routed_column(t:Expected,d:Seq<Definition>,op:GraphOp,x:u64,y:u64,z:u64,j:u64)->bool {
    let w=routed_word(op,x,y,z);
    let plane=op==GraphOp::Plane;
    &&& gate(t,d,w,j)
    &&& shift(op) ==> shift_bit(op==GraphOp::Shl,x,y as u32,j as u32)
    &&& board_op(op) ==> {
        &&& bit_at(w.x,j as usize)==part_bit(plane,x,y,j,true)
        &&& bit_at(w.y,j as usize)==part_bit(plane,x,y,j,false)
        &&& bit_at(z,j as usize)==member(plane,x,y,j)
    }
    &&& field_op(op) ==> bit_at(z,j as usize)==bit_at(field_value(op,x,y),j as usize)
}

pub open spec fn routed_pair(t:Expected,d:Seq<Definition>,i:int,op:GraphOp,x:u64,y:u64,z:u64)->bool {
    let w=routed_word(op,x,y,z);
    &&& kernel::logic_request(t,2*i,w) && kernel::logic_request(t,2*i+1,w)
    &&& file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1)
    &&& z==kernel::logic_value(w.base,w.x,w.y)
    &&& shift(op) ==> z==if op==GraphOp::Shl {x<<(y as u32)} else {x>>(y as u32)}
    &&& board_op(op) ==> z==selected(op==GraphOp::Plane,x,y)
    &&& field_op(op) ==> z==field_value(op,x,y)
    &&& forall |j:u64| j<64 ==> #[trigger] routed_column(t,d,op,x,y,z,j)
}

pub proof fn routed_from_checked(t:Expected,m:Seq<u8>,d:Seq<Definition>,i:int,
    op:GraphOp,x:u64,y:u64,z:u64)
    requires routed_domain(op,x,y),kernel::fixed_library(t,d),file::accepted(m,t),
        text::canonical_text(t),reference::established(omega64mm0_core::GENESIS@),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        kernel::logic_request(t,2*i,routed_word(op,x,y,z)),
        kernel::logic_request(t,2*i+1,routed_word(op,x,y,z)),
    ensures routed_pair(t,d,i,op,x,y,z),
{
    let w=routed_word(op,x,y,z);
    checked_gate(t,m,d,2*i,w,0);
    checked_gate(t,m,d,2*i+1,w,0);
    if shift(op) {shift_result(op==GraphOp::Shl,x,y as u32);}
    if field_op(op) {field_columns(op,x,y);}
    assert forall |j:u64| j<64 implies #[trigger] routed_column(t,d,op,x,y,z,j) by {
        checked_gate(t,m,d,2*i,w,j);
        checked_gate(t,m,d,2*i+1,w,j);
        if shift(op) {
            shift_wiring(op==GraphOp::Shl,x,y as u32,j as u32);
        } else if board_op(op) {
            let plane=op==GraphOp::Plane;
            part_at(plane,x,y,true,64,j);
            part_at(plane,x,y,false,64,j);
            parts_cover(plane,x,y,j);
        }
    }
}

pub proof fn derive_routed(t:Expected,m:Seq<u8>,d:Seq<Definition>,i:int,r:Row,p:Seq<u64>)
    requires ordinary(t,i,r),routed_domain(r.original,r.left,r.right),
        graph_value(r.original,r.x,r.y,r.z,p)==Some((r.op,r.left,r.right,r.third)),
        kernel::fixed_library(t,d),file::accepted(m,t),text::canonical_text(t),
        reference::established(omega64mm0_core::GENESIS@),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
    ensures routed_pair(t,d,i,r.original,r.left,r.right,r.result),
{
    let q=choose |q:Question| #[trigger] same_row(r,q) && arithmetic(t,i,q) && row_wiring(r,q);
    resolve(r,p,q);
    assert(logical(q.op));
    let cs=choose |cs:Seq<Column>| {
        &&& #[trigger] actual(t,2*i,q,cs,true)
        &&& kernel::logic_request(t,2*i,logic_word(q))
        &&& kernel::logic_request(t,2*i+1,logic_word(q))
    };
    assert(logic_word(q)==routed_word(r.original,r.left,r.right,r.result));
    routed_from_checked(t,m,d,i,r.original,r.left,r.right,r.result);
}

// The input of a meet gate matters even when the mask clears its output.
pub open spec fn matrix_column(t:Expected,d:Seq<Definition>,op:GraphOp,x:u64,z:u64,j:u64)->bool {
    let source=if op==GraphOp::Transpose {(8*(j%8)+j/8) as u64} else {j};
    let input=(x>>source)&1==1;
    let keep=match op {
        GraphOp::Pinch=>j/8==j%8,
        GraphOp::Coherence=>j/8!=j%8,
        _=>true,
    };
    let id=kernel::logic_id(5,matrix_input(op,x),matrix_mask(op),j as usize);
    &&& source<64
    &&& ((matrix_input(op,x)>>j)&1==1)==input
    &&& ((matrix_mask(op)>>j)&1==1)==keep
    &&& id==5+2*(input as int)+(keep as int)
    &&& t.names@[id].0@==reference::logic_name(id)
    &&& file::definition_at(t,d,id-3)
    &&& kernel::head(d,id)==Some((input && keep) as usize)
    &&& ((z>>j)&1==1)==(input && keep)
}

pub open spec fn matrix_word(op:GraphOp,x:u64,z:u64)->kernel::LogicWord {
    kernel::LogicWord{base:5,x:matrix_input(op,x),y:matrix_mask(op),value:z}
}

pub open spec fn matrix_pair(t:Expected,d:Seq<Definition>,i:int,r:Row)->bool {
    let w=matrix_word(r.original,r.left,r.result);
    &&& kernel::logic_request(t,2*i,w) && kernel::logic_request(t,2*i+1,w)
    &&& file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1)
    &&& forall |j:u64| j<64 ==> #[trigger] matrix_column(t,d,r.original,r.left,r.result,j)
}

// The expected result is derived from the checked statement, with no
// assumption that the candidate word already has the requested bits.
pub proof fn matrix_from_checked(t:Expected,m:Seq<u8>,d:Seq<Definition>,k:int,
    op:GraphOp,x:u64,z:u64,j:u64)
    requires matrix(op),j<64,kernel::fixed_library(t,d),file::accepted(m,t),
        text::canonical_text(t),reference::established(omega64mm0_core::GENESIS@),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        kernel::logic_request(t,k,matrix_word(op,x,z)),
    ensures matrix_column(t,d,op,x,z,j),file::conclusion(t,d,k),
{
    let w=matrix_word(op,x,z);
    checked_gate(t,m,d,k,w,j);
    let a=w.x;
    if op==GraphOp::Transpose {
        matrix_at(op,x,j);
        assert(a & u64::MAX==a && (u64::MAX>>j)&1==1) by(bit_vector) requires j<64;
        assert(j%8<8 && j/8<8);
    } else if op==GraphOp::Pinch {
        assert(((0x8040201008040201u64>>j)&1==1)==(j/8==j%8)) by(bit_vector) requires j<64;
    } else {
        assert(((0x7fbfdfeff7fbfdfeu64>>j)&1==1)==(j/8!=j%8)) by(bit_vector) requires j<64;
    }
}

pub proof fn derive_matrix(t:Expected,m:Seq<u8>,d:Seq<Definition>,i:int,r:Row)
    requires ordinary(t,i,r),matrix(r.original),0<=i,2*i+1<t.rows.len(),
        kernel::fixed_library(t,d),file::accepted(m,t),text::canonical_text(t),
        reference::established(omega64mm0_core::GENESIS@),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
    ensures matrix_pair(t,d,i,r),
{
    let q=choose |q:Question| #[trigger] same_row(r,q) && arithmetic(t,i,q) && row_wiring(r,q);
    assert(q.op==Operation::And);
    let cs=choose |cs:Seq<Column>| {
        &&& #[trigger] actual(t,2*i,q,cs,true)
        &&& kernel::logic_request(t,2*i,logic_word(q))
        &&& kernel::logic_request(t,2*i+1,logic_word(q))
    };
    assert(logic_word(q)==matrix_word(r.original,r.left,r.result));
    assert(file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1));
    assert forall |j:u64| j<64 implies #[trigger] matrix_column(t,d,r.original,r.left,r.result,j) by {
        matrix_from_checked(t,m,d,2*i,r.original,r.left,r.result,j);
        matrix_from_checked(t,m,d,2*i+1,r.original,r.left,r.result,j);
    }
}

// The witness checks a sum bit. The sound column also checks the outgoing flag.
pub open spec fn additive(op:GraphOp)->bool {
    matches!(op,GraphOp::Plus|GraphOp::Minus|GraphOp::Neg)
}

pub open spec fn additive_word(r:Row)->kernel::Word {
    let (op,x,y)=route(r.original,r.left,r.right);
    kernel::canonical(x,y,op==Operation::Sub)
}

pub open spec fn additive_column(t:Expected,d:Seq<Definition>,w:kernel::Word,j:int)->bool {
    let input=kernel::inputs(w,j);
    let sound=kernel::pair_id(input,w.sub);
    let sum=89+input;
    let flag=kernel::flag_id(input,w.sub);
    &&& kernel::encoded(w,j)
    &&& t.names@[sound].0@==reference::operation_name(input,w.sub)
    &&& file::definition_at(t,d,sound-3) && d[sound-3].vars==4
    &&& file::definition_at(t,d,sum-3) && d[sum-3].vars==2
    &&& file::definition_at(t,d,flag-3) && d[flag-3].vars==2
    &&& kernel::head(d,sound)==Some(kernel::outputs(w,j) as usize)
    &&& kernel::head(d,sum)==Some(kernel::digit(w.value as int,j) as usize)
    &&& kernel::head(d,flag)==Some(w.flags[j+1] as usize)
}

pub open spec fn additive_sound(t:Expected,d:Seq<Definition>,k:int,w:kernel::Word)->bool {
    &&& kernel::request(t,k,w.left,w.right,w.sub,w)
    &&& file::conclusion(t,d,k)
    &&& kernel::result(w) && w==kernel::canonical(w.left,w.right,w.sub)
    &&& w.flags.len()==65 && w.flags[0]==0
    &&& forall |j:int| 0<=j<64 ==> #[trigger] additive_column(t,d,w,j)
}

// Sound supplies the complete result and flags from an untrusted proposed word.
pub proof fn additive_from_checked(t:Expected,m:Seq<u8>,d:Seq<Definition>,k:int,w:kernel::Word)
    requires kernel::fixed_library(t,d),text::canonical_text(t),
        reference::established(omega64mm0_core::GENESIS@),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        kernel::request(t,k,w.left,w.right,w.sub,w),
    ensures additive_sound(t,d,k,w),
{
    kernel::from_checked(t.source.0@,m,t.rows.len(),t,k,w.left,w.right,w.sub,w);
    kernel::all_inputs(w.left,w.right,w.sub);
    assert(file::conclusion(t,d,k));
    assert forall |j:int| 0<=j<64 implies #[trigger] additive_column(t,d,w,j) by {
        assert(kernel::encoded(w,j));
        let input=kernel::inputs(w,j);
        let sound=kernel::pair_id(input,w.sub);
        let sum=89+input;
        let flag=kernel::flag_id(input,w.sub);
        reference::selected_name(t,input,w.sub);
        assert(file::definition_at(t,d,sound-3));
        assert(file::definition_at(t,d,sum-3));
        assert(file::definition_at(t,d,flag-3));
        assert(kernel::expected_slot(sound)==kernel::outputs(w,j));
        assert(kernel::expected_slot(sum)==kernel::digit(w.value as int,j));
        assert(kernel::expected_slot(flag)==w.flags[j+1]);
    }
}

pub open spec fn additive_pair(t:Expected,d:Seq<Definition>,i:int,r:Row)->bool {
    let w=additive_word(r);
    &&& bodies(t,i,r.original,r.left,r.right)
    &&& file::conclusion(t,d,2*i)
    &&& additive_sound(t,d,2*i+1,w) && r.result==w.value
}

pub proof fn derive_additive(t:Expected,m:Seq<u8>,d:Seq<Definition>,i:int,r:Row,p:Seq<u64>)
    requires ordinary(t,i,r),additive(r.original),0<=i,2*i+1<t.rows.len(),
        graph_value(r.original,r.x,r.y,r.z,p)==Some((r.op,r.left,r.right,r.third)),
        kernel::fixed_library(t,d),text::canonical_text(t),
        reference::established(omega64mm0_core::GENESIS@),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
    ensures additive_pair(t,d,i,r),
{
    let q=choose |q:Question| #[trigger] same_row(r,q) && arithmetic(t,i,q) && row_wiring(r,q);
    resolve(r,p,q);
    assert(!logical(q.op));
    let cs=choose |cs:Seq<Column>| {
        let w=word(cs,q.left,q.right,q.result,q.op);
        &&& #[trigger] actual(t,2*i,q,cs,true)
        &&& kernel::request(t,2*i+1,q.left,q.right,q.op==Operation::Sub,w)
        &&& w==kernel::canonical(q.left,q.right,q.op==Operation::Sub)
    };
    let w=word(cs,q.left,q.right,q.result,q.op);
    assert(w==additive_word(r));
    additive_from_checked(t,m,d,2*i+1,w);
    assert(file::conclusion(t,d,2*i));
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

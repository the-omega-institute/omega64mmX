//! Join the receiver and the pure checker on one immutable target.
#[cfg(verus_keep_ghost)]
#[path = "../../../checks/rows/ordinary.rs"]
pub mod ordinary;
use omega64mm0_core::verify_strict;
use omega64lang_core::{business_graph::RawNode, business_render as render};
use omega64mmx_core::arithmetic_question::GraphOp;
#[cfg(verus_keep_ghost)]
use omega64lang_core::business_graph::{self as graph, rendered};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::{graph_value,operand_value,Operand,routed,keep,shift,shift_bit,shift_wiring,shift_result,board_op,member,part,selected,selected_at};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_source::{parsed_row,denotes,instruction_names,name_bytes};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::claims;
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::{transition,transition_value,transition_domain,transition_inputs,transition_columns};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::{component,component_term,component_columns,component_inputs,hamilton};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::{crt_domain,crt_sum,crt_columns,crt_inputs};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::{clock_ticks,tick_inputs,tick_columns,product_inputs,product_columns};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::{division_op,divides,division_kind,division_inputs,division_columns,division_value};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::{count_op,count_domain,count_kind,count_inputs,count_columns,count_value};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::{field_op,field_domain,field_kind,field_inputs,field_columns,field_value};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::{matrix,matrix_bit,matrix_at,matrix_input,matrix_mask};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::{mask,ordinal};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_source::{equal_row,parsed_unique};
use omega64mmx_core::arithmetic_source::{check_rows, pair_results, Failure as PairFailure, GraphError};

#[derive(Debug)]
pub enum Failure {
    Question(GraphError),
    Proof(&'static str),
    Count,
    Rust(render::ProgramError),
    Layout(omega64lang_core::business_graph::ViewError),
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use omega64mm0_core::{columns as kernel, file, reference, text};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::{statement_tokens,valid_name,slot,cell,family,logical,cell_digits,board,premise,WITNESS,SOUND};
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
        &&& !logical(op) ==> kernel::equation(r,i)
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
    &&& !logical(q.op) ==> kernel::equation(r,i)
}

// One boundary vector covers the exact suffix after genesis. Each row uses
// the same columns for the witness, sound theorem and kernel flag sequence.
pub open spec fn row_at(t: Seq<u8>, q: Question, start: usize, end: usize) -> bool {
    &&& start<end<=t.len() && valid_name(q.name@)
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

spec fn clean(s: Seq<u8>) -> bool {
    forall |i:int| 0<=i<s.len() ==> #[trigger] s[i]!=36
}

proof fn append_clean(a: Seq<u8>, b: Seq<u8>)
    requires clean(a),clean(b),
    ensures clean(a+b),
{
    assert forall |i:int| 0<=i<(a+b).len() implies #[trigger] (a+b)[i]!=36 by {
        if i<a.len() {assert(a[i]!=36);}
        else {assert(b[i-a.len()]!=36);}
    }
}

proof fn clean_slot(x: bool)
    ensures clean(slot(x)),
{
    statement_tokens();
    let a=slot(x);
    assert forall |i:int| 0<=i<a.len() implies #[trigger] a[i]!=36 by {
        if i==0 {} else if i==1 {} else if i==2 {} else {assert(i==3);}
    }
}

proof fn clean_cell(c: Column, op: Operation, w: bool)
    ensures clean(cell(c,op,w)),cell(c,op,w).len()>0,cell(c,op,w)[0]==32,
{
    let a=seq![32u8,40u8,32u8];
    let f=family(op,w);
    let d=cell_digits(c,op);
    let tail=seq![32u8,41u8];
    assert forall |i:int| 0<=i<f.len() implies #[trigger] f[i]!=36 by {
        if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {} else {assert(i==4);}
    }
    assert forall |i:int| 0<=i<d.len() implies #[trigger] d[i]!=36 by {
        if i==0 {} else if i==1 {} else {assert(i==2);}
    }
    assert forall |i:int| 0<=i<3 implies #[trigger] a[i]!=36 by {
        if i==0 {} else if i==1 {} else {assert(i==2);}
    }
    assert forall |i:int| 0<=i<2 implies #[trigger] tail[i]!=36 by {
        if i!=0 {assert(i==1);}
    }
    append_clean(a,f);
    append_clean(a+f,d);
    let r=c.result;
    let b=c.outgoing;
    if w || logical(op) {
        clean_slot(!r);
        clean_slot(r);
        append_clean(slot(!r),slot(r));
        let args=slot(!r)+slot(r);
        append_clean(a+f+d,args);
        append_clean(a+f+d+args,tail);
    } else {
        let u=slot(!r && !b);
        let v=slot(!r && b);
        let x=slot(r && !b);
        let y=slot(r && b);
        clean_slot(!r && !b);
        clean_slot(!r && b);
        clean_slot(r && !b);
        clean_slot(r && b);
        append_clean(u,v);
        append_clean(u+v,x);
        append_clean(u+v+x,y);
        append_clean(a+f+d,u+v+x+y);
        append_clean(a+f+d+(u+v+x+y),tail);
    }
}

proof fn clean_board(cs: Seq<Column>, op: Operation, w: bool, n: int)
    requires 0<=n<=cs.len(),
    ensures clean(board(cs,op,w,n)),clean(premise(n)),
        n>0 ==> board(cs,op,w,n).len()>0 && board(cs,op,w,n)[0]==32,
    decreases n,
{
    if n>0 {
        clean_board(cs,op,w,n-1);
        clean_cell(cs[n-1],op,w);
        append_clean(board(cs,op,w,n-1),cell(cs[n-1],op,w));
        clean_slot(true);
        append_clean(premise(n-1),slot(true));
    }
}

pub open spec fn board_name() -> Seq<u8> { seq![98u8,111u8,97u8,114u8,100u8] }

pub open spec fn label(q: Question,w: bool) -> Seq<u8> {
    q.name@ + (if w { WITNESS@ } else { SOUND@ })
}

pub open spec fn formula(cs: Seq<Column>,op: Operation,w: bool) -> Seq<u8> {
    board_name()+board(cs,op,w,64)
}

proof fn line_format(q: Question, cs: Seq<Column>, w: bool)
    requires valid_name(q.name@),cs.len()==64,
    ensures line(q.name@,cs,q.op,w)==text::statement(label(q,w),board_name()+premise(64),formula(cs,q.op,w)),
        clean(board_name()+premise(64)),clean(formula(cs,q.op,w)),
        formula(cs,q.op,w)[5]==32,formula(cs,q.op,w).len()>5,
        forall |i:int| 0<=i<label(q,w).len() ==> #[trigger] label(q,w)[i]!=58,
{
    statement_tokens();
    let s=if w { WITNESS@ } else { SOUND@ };
    assert forall |i:int| 0<=i<s.len() implies #[trigger] s[i]!=58 by {
        if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {}
        else if i==4 {} else if i==5 {} else if i==6 {} else {assert(i==7);}
    }
    assert forall |i:int| 0<=i<label(q,w).len() implies #[trigger] label(q,w)[i]!=58 by {
        if i<q.name@.len() {assert(q.name@[i]!=58);}
        else {assert(s[i-q.name@.len()]!=58);}
    }
    assert forall |i:int| 0<=i<5 implies #[trigger] board_name()[i]!=36 by {
        if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {} else {assert(i==4);}
    }
    clean_board(cs,q.op,w,64);
    append_clean(board_name(),premise(64));
    append_clean(board_name(),board(cs,q.op,w,64));
    assert(ext_equal(line(q.name@,cs,q.op,w),
        text::statement(label(q,w),board_name()+premise(64),formula(cs,q.op,w))));
}

pub open spec fn actual(t: text::Expected, k: int, q: Question, cs: Seq<Column>, w: bool) -> bool {
    &&& t.hyp.0@==seq![40u8,32u8]+(board_name()+premise(64))+seq![32u8,41u8]
    &&& t.labels@[k].0@==label(q,w)
    &&& t.rows@[k].0@==seq![40u8,32u8]+formula(cs,q.op,w)+seq![32u8,41u8]
}

proof fn read_one(t: text::Expected, k: int, q: Question, cs: Seq<Column>, w: bool, rest: Seq<u8>)
    requires text::canonical_text(t), 0<=k<t.rows@.len(), k==0 || t.bodies@.len()==126,
        valid_name(q.name@), cs.len()==64,
        text::remaining(t,k,line(q.name@,cs,q.op,w)+rest),
    ensures actual(t,k,q,cs,w),t.bodies@.len()==126,text::remaining(t,k+1,rest),
{
    line_format(q,cs,w);
    let body=formula(cs,q.op,w);
    assert(exists |j:int| 0<=j<body.len() && #[trigger] body[j]==32);
    text::read_statement(t,k,label(q,w),board_name()+premise(64),body,rest);
}

pub open spec fn matched(t: text::Expected, i: int, q: Question) -> bool {
    exists |cs:Seq<Column>| {
        &&& cs.len()==64
        &&& #[trigger] actual(t,2*i,q,cs,true)
        &&& actual(t,2*i+1,q,cs,false)
        &&& kernel::links(word(cs,q.left,q.right,q.result,q.op))
        &&& forall |j:int| 0<=j<64 ==> #[trigger] aligned(cs,q,j)
    }
}

proof fn read_pair(t: text::Expected, i: int, q: Question, start: usize, end: usize)
    requires text::canonical_text(t),0<=i,2*i+1<t.rows@.len(),
        i==0 || t.bodies@.len()==126,
        row_at(t.source.0@,q,start,end),
        text::remaining(t,2*i,t.source.0@.skip(start as int)),
    ensures matched(t,i,q),t.bodies@.len()==126,
        text::remaining(t,2*i+2,t.source.0@.skip(end as int)),
{
    let src=t.source.0@;
    let cs=choose |cs:Seq<Column>| {
        &&& cs.len()==64
        &&& src.subrange(start as int,end as int) ==
            #[trigger] line(q.name@,cs,q.op,true) + line(q.name@,cs,q.op,false)
        &&& kernel::links(word(cs,q.left,q.right,q.result,q.op))
        &&& forall |j:int| 0<=j<64 ==> #[trigger] aligned(cs,q,j)
    };
    let tail=src.skip(end as int);
    let sound=line(q.name@,cs,q.op,false);
    let pair=src.subrange(start as int,end as int);
    let witness=line(q.name@,cs,q.op,true);
    assert(pair==witness+sound);
    assert(ext_equal(src.skip(start as int),pair+tail));
    assert(ext_equal((witness+sound)+tail,witness+(sound+tail)));
    read_one(t,2*i,q,cs,true,sound+tail);
    read_one(t,2*i+1,q,cs,false,tail);
}

proof fn read_all(t: text::Expected, qs: Seq<Question>, b: Seq<usize>, i: int)
    requires text::canonical_text(t), t.source.0@.len()<=16777216, t.rows@.len()==2*qs.len(), 0<=i<=qs.len(),
        partition(t.source.0@,omega64mm0_core::GENESIS@,qs,qs.len() as int,t.source.0@.len() as usize,b),
    ensures text::remaining(t,2*i,t.source.0@.skip(b[i] as int)),
        i>0 ==> t.bodies@.len()==126,
        forall |j:int| 0<=j<i ==> #[trigger] matched(t,j,qs[j]),
    decreases i,
{
    if i==0 {
        text::begin_rows(t);
    } else {
        read_all(t,qs,b,i-1);
        let j=i-1;
        assert(0<=j<qs.len());
        assert(row_at(t.source.0@,qs[j],b[j],b[j+1]));
        read_pair(t,i-1,qs[i-1],b[i-1],b[i]);
        assert forall |j:int| 0<=j<i implies #[trigger] matched(t,j,qs[j]) by {
            if j<i-1 {assert(matched(t,j,qs[j]));}
        }
    }
}

pub open spec fn restored(t: text::Expected, rs: Seq<Row>, n: usize) -> bool {
    &&& rs.len()==n
    &&& exists |qs:Seq<Question>| {
        &&& qs.len()==n
        &&& forall |i:int| 0<=i<n ==> #[trigger] same_row(rs[i],qs[i]) && matched(t,i,qs[i])
    }
}

// Both protocols must account for every byte after genesis, with the
// same literal premise independently spelled by the receiver.
pub open spec fn fixed_target(t:text::Expected)->bool {
    &&& t.bodies@.len()==126 && t.labels@.len()==t.rows@.len()
    &&& t.source.0@==omega64mm0_core::GENESIS@+text::theorems(t,0)
    &&& t.hyp.0@==seq![40u8,32u8]+(board_name()+premise(64))+seq![32u8,41u8]
}

proof fn literal_slots(n:int)
    requires 0<=n,
    ensures text::literal_board(n)==board_name()+premise(n),
    decreases n,
{
    if n>0 {
        literal_slots(n-1);
        statement_tokens();
    }
    assert(ext_equal(text::literal_board(n),board_name()+premise(n)));
}

pub proof fn recover_target(t:text::Expected)
    requires text::canonical_text(t),t.bodies@.len()==126,
    ensures fixed_target(t),
{
    text::fixed_theorems(t);
    literal_slots(64);
}

pub open spec fn received(t: text::Expected, src: Seq<u8>, target: Seq<u8>, mmb: Seq<u8>, n: usize) -> bool {
    &&& fixed_target(t)
    &&& t.source.0@==target && t.rows@.len()==2*n && t.bodies@.len()==126
    &&& file::accepted(mmb,t) && file::expanded(t) && text::canonical_text(t)
    &&& text::remaining(t,2*n,Seq::empty())
    &&& forall |prior:Seq<u64>,rs:Seq<Row>| #[trigger] parsed(src,src.len() as int,prior,rs)
        ==> restored(t,rs,n)
}

// Count the three primitives, every definition and all theorem pairs.
pub open spec fn billed(t:text::Expected,mmb:Seq<u8>)->bool {
    &&& t.names@.len()==3+t.bodies@.len()
    &&& t.bodies@.len()+t.rows@.len()<=file::proof_commands(mmb)
    &&& exists |c:Seq<usize>,left:usize| #[trigger] file::recorded(mmb,t,c)
        && #[trigger] file::settled(mmb,t,left)
        && c.len()==t.names@.len()+t.rows@.len()
        && file::total_cost(c)+left==64*mmb.len()
        && file::debit(c,64*mmb.len())==Some(left as nat)
        && file::proof_commands(mmb)+2*t.bodies@.len()+65*t.rows@.len()<=file::total_cost(c)
}

pub proof fn recover_cost(t:text::Expected,mmb:Seq<u8>)
    requires file::accepted(mmb,t),
    ensures billed(t,mmb),
{
    file::sound(mmb,t);
    let left=choose |left:usize| #[trigger] file::settled(mmb,t,left);
    file::account(mmb,t,left);
    let c=choose |c:Seq<usize>| #[trigger] file::recorded(mmb,t,c)
        && c.len()==t.names@.len()+t.rows@.len()
        && file::total_cost(c)+left==64*mmb.len() && file::debit(c,64*mmb.len())==Some(left as nat);
    file::inspect_expansion(t);
    let d=choose |d:Seq<omega64mm0_core::conversion::Definition>| #[trigger] file::complete_library(t,d);
    assert(file::proof_commands(mmb)+2*t.bodies@.len()+65*t.rows@.len()<=file::total_cost(c));
}

pub open spec fn accounted(src:Seq<u8>,target:Seq<u8>,mmb:Seq<u8>,n:usize)->bool {
    exists |t:text::Expected| #[trigger] received(t,src,target,mmb,n) && billed(t,mmb)
}

proof fn restore_parse(t: text::Expected, rs: Seq<Row>, n: usize)
    requires text::canonical_text(t), t.rows@.len()==2*n, 0<n<=4096,
        t.source.0@.len()<=16777216, covered(omega64mm0_core::GENESIS@,t.source.0@,rs,n),
    ensures restored(t,rs,n),t.bodies@.len()==126,text::remaining(t,2*n,Seq::empty()),
{
    let g=omega64mm0_core::GENESIS@;
    let src=t.source.0@;
    let (qs,b)=choose |qs:Seq<Question>,b:Seq<usize>| {
        &&& qs.len()==n
        &&& #[trigger] partition(src,g,qs,n as int,src.len() as usize,b)
        &&& forall |i:int| 0<=i<n ==> #[trigger] same_row(rs[i],qs[i])
    };
    read_all(t,qs,b,n as int);
    assert(ext_equal(src.skip(b[n as int] as int),Seq::<u8>::empty()));
    assert forall |i:int| 0<=i<n implies #[trigger] same_row(rs[i],qs[i]) && matched(t,i,qs[i]) by {
        assert(same_row(rs[i],qs[i]));
        assert(matched(t,i,qs[i]));
    }
}

proof fn restore_layout(src: Seq<u8>, target: Seq<u8>, mmb: Seq<u8>, n: usize)
    requires 0<n<=4096,target.len()<=16777216,
        bound_graph(omega64mm0_core::GENESIS@,src,target,n),
        all_rows(omega64mm0_core::GENESIS@,src,target,n),
        omega64mm0_core::checked(target,mmb,(2*n) as usize),
    ensures exists |t:text::Expected| #[trigger] received(t,src,target,mmb,n),
        accounted(src,target,mmb,n),
{
    let t=choose |t:text::Expected| t.source.0@==target && t.rows@.len()==(2*n) as usize
        && #[trigger] file::accepted(mmb,t) && file::expanded(t)
        && omega64mm0_core::pairing(t.labels@)==Some(None)
        && text::fixed(t) && text::unique_names(t.names@) && text::unique_names(t.labels@);
    file::accepted_source(mmb,t);
    text::checked_layout(t);
    let (ps,rows,qs)=choose |ps:Seq<u64>,rows:Seq<Row>,qs:Seq<Question>| {
        &&& rows.len()==n && qs.len()==n
        &&& #[trigger] parsed(src,src.len() as int,ps,rows)
        &&& forall |i:int| 0<=i<n ==> #[trigger] same_row(rows[i],qs[i])
        &&& #[trigger] through(target,omega64mm0_core::GENESIS@,qs,n as int,target.len() as usize)
    };
    restore_parse(t,rows,n);
    assert forall |prior:Seq<u64>,rs:Seq<Row>| #[trigger] parsed(src,src.len() as int,prior,rs)
        implies restored(t,rs,n) by {
        restore_parse(t,rs,n);
    }
    recover_target(t);
    assert(received(t,src,target,mmb,n));
    recover_cost(t,mmb);
}

spec fn args(c:Column)->Seq<u8> {
    let r=c.result;
    let f=c.outgoing;
    slot(!r && !f) + slot(!r && f) + slot(r && !f) + slot(r && f)
}

proof fn args_at(t:text::Expected,r:kernel::Word,c:Column,i:int,tail:Seq<u8>)
    requires text::canonical_text(t),
        kernel::outputs(r,i)==2*(c.result as int)+(c.outgoing as int),
    ensures seq![32u8]+kernel::args_text(t,r,i,0,tail)
        ==args(c)+(seq![32u8,41u8,32u8]+tail),
{
    statement_tokens();
    text::primitive_names(t);
    reveal_with_fuel(kernel::args_text,5);
    assert(ext_equal(seq![32u8]+kernel::args_text(t,r,i,0,tail),
        args(c)+(seq![32u8,41u8,32u8]+tail)));
}

proof fn column_name(t:text::Expected,cs:Seq<Column>,q:Question,i:int)
    requires !logical(q.op),reference::established(omega64mm0_core::GENESIS@),text::canonical_text(t),
        0<=i<64,cs.len()==64,aligned(cs,q,i),
    ensures ({
        let r=word(cs,q.left,q.right,q.result,q.op);
        let c=cs[i];
        let id=kernel::pair_id(kernel::inputs(r,i),r.sub);
        t.names@[id].0@==family(q.op,false)+cell_digits(c,q.op)
    }),
{
    let c=cs[i];
    let r=word(cs,q.left,q.right,q.result,q.op);
    let k=kernel::inputs(r,i);
    let d=seq![(48+c.left as int) as u8,(48+c.right as int) as u8,(48+c.incoming as int) as u8];
    assert(ext_equal(d,cell_digits(c,q.op)));
    reference::selected_name(t,k,r.sub);
    assert(reference::operation_name(k,r.sub)==family(q.op,false)+d);
    let id=kernel::pair_id(k,r.sub);
    assert(t.names@[id].0@==family(q.op,false)+d);
}

proof fn join_cell(head:Seq<u8>,slots:Seq<u8>,tail:Seq<u8>,body:Seq<u8>,encoded:Seq<u8>)
    requires body==head+(slots+(seq![32u8,41u8,32u8]+tail)),
        encoded==seq![32u8]+head+slots+seq![32u8,41u8],
    ensures seq![32u8]+body==encoded+(seq![32u8]+tail),
{
    assert(ext_equal(seq![32u8]+body,encoded+(seq![32u8]+tail)));
}

proof fn sound_cell(t:text::Expected,cs:Seq<Column>,q:Question,i:int)
    requires !logical(q.op),reference::established(omega64mm0_core::GENESIS@),text::canonical_text(t),
        0<=i<64,cs.len()==64,aligned(cs,q,i),
    ensures ({
        let r=word(cs,q.left,q.right,q.result,q.op);
        seq![32u8]+kernel::cells_text(t,r,i)
          ==cell(cs[i],q.op,false)+(seq![32u8]+kernel::cells_text(t,r,i+1))
    }),
{
    let c=cs[i];
    let r=word(cs,q.left,q.right,q.result,q.op);
    let k=kernel::inputs(r,i);
    let id=kernel::pair_id(k,r.sub);
    column_name(t,cs,q,i);
    let tail=kernel::cells_text(t,r,i+1);
    args_at(t,r,c,i,tail);
    let head=seq![40u8,32u8]+t.names@[id].0@;
    assert(kernel::cells_text(t,r,i)==head+seq![32u8]+kernel::args_text(t,r,i,0,tail));
    assert(ext_equal(kernel::cells_text(t,r,i),head+(seq![32u8]+kernel::args_text(t,r,i,0,tail))));
    assert(kernel::cells_text(t,r,i)==head+(args(c)+(seq![32u8,41u8,32u8]+tail)));
    assert(ext_equal(cell(c,q.op,false),seq![32u8]+head+args(c)+seq![32u8,41u8]));
    join_cell(head,args(c),tail,kernel::cells_text(t,r,i),cell(c,q.op,false));
}

proof fn whole_board(t:text::Expected,cs:Seq<Column>,q:Question,i:int)
    requires !logical(q.op),reference::established(omega64mm0_core::GENESIS@),text::canonical_text(t),
        0<=i<=64,cs.len()==64,forall |j:int| 0<=j<64 ==> #[trigger] aligned(cs,q,j),
    ensures ({
        let r=word(cs,q.left,q.right,q.result,q.op);
        board(cs,q.op,false,i)+(seq![32u8]+kernel::cells_text(t,r,i))
            ==board(cs,q.op,false,64)+seq![32u8,41u8]
    }),
    decreases 64-i,
{
    let r=word(cs,q.left,q.right,q.result,q.op);
    if i==64 {
        assert(kernel::cells_text(t,r,i)==seq![41u8]);
        assert(ext_equal(seq![32u8]+seq![41u8],seq![32u8,41u8]));
    } else {
        sound_cell(t,cs,q,i);
        whole_board(t,cs,q,i+1);
        assert(ext_equal(board(cs,q.op,false,i)+(seq![32u8]+kernel::cells_text(t,r,i)),
            board(cs,q.op,false,i+1)+(seq![32u8]+kernel::cells_text(t,r,i+1))));
    }
}

pub open spec fn logic_word(q:Question)->kernel::LogicWord {
    kernel::LogicWord {
        base: if q.op==Operation::And {5int} else if q.op==Operation::Or {9int} else {13int},
        x:q.left,y:q.right,value:q.result,
    }
}

proof fn bit_label(x:u64,i:usize)
    requires i<64,
    ensures ((x>>i)&1) as int==bit_at(x,i) as int,
{
    let a=x>>i;
    assert((a&1u64)<=1u64) by(bit_vector);
}

proof fn logic_column_name(t:text::Expected,q:Question,c:Column,i:usize,w:bool)
    requires logical(q.op),reference::established(omega64mm0_core::GENESIS@),text::canonical_text(t),
        i<64,c.left==bit_at(q.left,i),c.right==bit_at(q.right,i),
    ensures t.names@[kernel::logic_id(logic_word(q).base,q.left,q.right,i)].0@
        ==family(q.op,w)+cell_digits(c,q.op),
{
    bit_label(q.left,i);
    bit_label(q.right,i);
    let r=logic_word(q);
    let id=kernel::logic_id(r.base,r.x,r.y,i);
    assert(id==r.base+2*(c.left as int)+(c.right as int));
    reference::selected_logic(t,id);
    assert((id-5)%4==2*(c.left as int)+(c.right as int));
    assert(reference::logic_name(id)==family(q.op,w)+cell_digits(c,q.op));
}

proof fn logic_cell(t:text::Expected,cs:Seq<Column>,q:Question,i:int,w:bool)
    requires logical(q.op),reference::established(omega64mm0_core::GENESIS@),text::canonical_text(t),
        0<=i<64,cs.len()==64,aligned(cs,q,i),
    ensures ({
        let r=logic_word(q);
        seq![32u8]+kernel::logic_cells(t,r,i)
          ==cell(cs[i],q.op,w)+(seq![32u8]+kernel::logic_cells(t,r,i+1))
    }),
{
    let c=cs[i];
    let r=logic_word(q);
    let id=kernel::logic_id(r.base,r.x,r.y,i as usize);
    logic_column_name(t,q,c,i as usize,w);
    bit_label(q.result,i as usize);
    let tail=kernel::logic_cells(t,r,i+1);
    let p=c.result as int;
    let head=seq![40u8,32u8]+t.names@[id].0@;
    let args=slot(!c.result)+slot(c.result);
    statement_tokens();
    text::primitive_names(t);
    assert(ext_equal(seq![32u8]+kernel::logic_args(t,p,tail),args+(seq![32u8,41u8,32u8]+tail)));
    assert(kernel::logic_cells(t,r,i)==head+seq![32u8]+kernel::logic_args(t,p,tail));
    assert(ext_equal(kernel::logic_cells(t,r,i),head+(seq![32u8]+kernel::logic_args(t,p,tail))));
    assert(ext_equal(cell(c,q.op,w),seq![32u8]+head+args+seq![32u8,41u8]));
    assert(ext_equal(seq![32u8]+kernel::logic_cells(t,r,i),cell(c,q.op,w)+(seq![32u8]+tail)));
}

proof fn logic_board(t:text::Expected,cs:Seq<Column>,q:Question,i:int,w:bool)
    requires logical(q.op),reference::established(omega64mm0_core::GENESIS@),text::canonical_text(t),
        0<=i<=64,cs.len()==64,forall |j:int| 0<=j<64 ==> #[trigger] aligned(cs,q,j),
    ensures ({
        let r=logic_word(q);
        board(cs,q.op,w,i)+(seq![32u8]+kernel::logic_cells(t,r,i))
            ==board(cs,q.op,w,64)+seq![32u8,41u8]
    }),
    decreases 64-i,
{
    let r=logic_word(q);
    if i==64 {
        assert(kernel::logic_cells(t,r,i)==seq![41u8]);
        assert(ext_equal(seq![32u8]+seq![41u8],seq![32u8,41u8]));
    } else {
        logic_cell(t,cs,q,i,w);
        logic_board(t,cs,q,i+1,w);
        assert(ext_equal(board(cs,q.op,w,i)+(seq![32u8]+kernel::logic_cells(t,r,i)),
            board(cs,q.op,w,i+1)+(seq![32u8]+kernel::logic_cells(t,r,i+1))));
    }
}

proof fn logic_row(t:text::Expected,cs:Seq<Column>,q:Question,k:int,w:bool)
    requires logical(q.op),reference::established(omega64mm0_core::GENESIS@),text::canonical_text(t),
        0<=k<t.rows@.len(),actual(t,k,q,cs,w),cs.len()==64,
        forall |j:int| 0<=j<64 ==> #[trigger] aligned(cs,q,j),
    ensures kernel::logic_request(t,k,logic_word(q)),
{
    let r=logic_word(q);
    text::primitive_names(t);
    logic_board(t,cs,q,0,w);
    let cells=seq![32u8]+kernel::logic_cells(t,r,0);
    assert(board(cs,q.op,w,0)==Seq::<u8>::empty());
    assert(ext_equal(board(cs,q.op,w,0)+cells,cells));
    assert(ext_equal(kernel::call_text(t,2,kernel::logic_cells(t,r,0)),seq![40u8,32u8]+board_name()+cells));
    assert(ext_equal(t.rows@[k].0@,seq![40u8,32u8]+board_name()+cells));
}

// Use the actual sound row. Its spelling supplies the request, while the
// checked proof and this build's reference supply the expansion and tables.
pub open spec fn arithmetic(t:text::Expected,i:int,q:Question)->bool {
    exists |cs:Seq<Column>| {
        let r=word(cs,q.left,q.right,q.result,q.op);
        &&& cs.len()==64
        &&& #[trigger] actual(t,2*i,q,cs,true)
        &&& actual(t,2*i+1,q,cs,false)
        &&& forall |j:int| 0<=j<64 ==> #[trigger] aligned(cs,q,j)
        &&& if logical(q.op) {
            let l=logic_word(q);
            &&& kernel::logic_request(t,2*i,l) && kernel::logic_request(t,2*i+1,l)
            &&& l.value==kernel::logic_value(l.base,l.x,l.y)
        } else {
            &&& kernel::request(t,2*i+1,q.left,q.right,q.op==Operation::Sub,r)
            &&& kernel::result(r)
            &&& r==kernel::canonical(q.left,q.right,q.op==Operation::Sub)
        }
    }
}

proof fn checked_word(t:text::Expected,mmb:Seq<u8>,n:usize,i:int,q:Question)
    requires reference::established(omega64mm0_core::GENESIS@),
        text::canonical_text(t),t.rows@.len()==2*n,0<=i<n,matched(t,i,q),
        omega64mm0_core::checked(t.source.0@,mmb,(2*n) as usize),
    ensures arithmetic(t,i,q),
{
    let cs=choose |cs:Seq<Column>| {
        &&& cs.len()==64
        &&& #[trigger] actual(t,2*i,q,cs,true)
        &&& actual(t,2*i+1,q,cs,false)
        &&& kernel::links(word(cs,q.left,q.right,q.result,q.op))
        &&& forall |j:int| 0<=j<64 ==> #[trigger] aligned(cs,q,j)
    };
    if logical(q.op) {
        logic_row(t,cs,q,2*i,true);
        logic_row(t,cs,q,2*i+1,false);
        kernel::logic_from_checked(t.source.0@,mmb,(2*n) as usize,t,2*i+1,logic_word(q));
    } else {
        let r=word(cs,q.left,q.right,q.result,q.op);
        text::primitive_names(t);
        whole_board(t,cs,q,0);
        assert(board(cs,q.op,false,0)==Seq::<u8>::empty());
        let cells=seq![32u8]+kernel::cells_text(t,r,0);
        assert(ext_equal(board(cs,q.op,false,0)+cells,cells));
        assert(ext_equal(kernel::board_text(t,r),seq![40u8,32u8]+board_name()+cells));
        assert(ext_equal(t.rows@[2*i+1].0@,seq![40u8,32u8]+board_name()+cells));
        assert(kernel::request(t,2*i+1,q.left,q.right,r.sub,r));
        kernel::from_checked(t.source.0@,mmb,(2*n) as usize,t,2*i+1,q.left,q.right,r.sub,r);
    }
}

pub open spec fn shifted(q:Question,left:bool,x:u64,d:u64)->bool {
    &&& d<64 && q.op==Operation::And
    &&& q.left==routed(left,x,d as u32) && q.right==keep(left,d as u32)
    &&& q.result==if left {x << (d as u32)} else {x >> (d as u32)}
    &&& forall |j:u32| j<64 ==> #[trigger] shift_bit(left,x,d as u32,j)
}

proof fn checked_logic(t:text::Expected,k:int,q:Question)
    requires arithmetic(t,k,q),logical(q.op),
    ensures q.result==match q.op {
        Operation::And=>q.left & q.right,Operation::Or=>q.left | q.right,_=>q.left ^ q.right,
    },
{
    let cs=choose |cs:Seq<Column>| {
        let l=logic_word(q);
        &&& cs.len()==64
        &&& #[trigger] actual(t,2*k,q,cs,true)
        &&& actual(t,2*k+1,q,cs,false)
        &&& forall |j:int| 0<=j<64 ==> #[trigger] aligned(cs,q,j)
        &&& kernel::logic_request(t,2*k,l) && kernel::logic_request(t,2*k+1,l)
        &&& l.value==kernel::logic_value(l.base,l.x,l.y)
    };
    assert(logic_word(q).value==kernel::logic_value(logic_word(q).base,q.left,q.right));
}

pub open spec fn board_result(q:Question,plane:bool,x:u64,y:u64)->bool {
    &&& q.op==Operation::And
    &&& if plane {x<64 && y<64 && x & y==y} else {x==0 && y==0}
    &&& q.left==part(plane,x,y,true,64) && q.right==part(plane,x,y,false,64)
    &&& forall |j:u64| j<64 ==> ((#[trigger] (q.result>>j))&1==1)==member(plane,x,y,j)
}

pub proof fn checked_board(t:text::Expected,k:int,q:Question,plane:bool,x:u64,y:u64)
    requires arithmetic(t,k,q),q.op==Operation::And,
        if plane {x<64 && y<64 && x & y==y} else {x==0 && y==0},
        q.left==part(plane,x,y,true,64),q.right==part(plane,x,y,false,64),
    ensures board_result(q,plane,x,y),
{
    checked_logic(t,k,q);
    assert(q.result==selected(plane,x,y));
    assert forall |j:u64| j<64 implies ((#[trigger] (q.result>>j))&1==1)==member(plane,x,y,j) by {
        selected_at(plane,x,y,j);
    }
}

// No parsed result equation is needed to recover the shift from the two MM0 rows.
pub proof fn checked_shift(t:text::Expected,k:int,q:Question,left:bool,x:u64,d:u64)
    requires arithmetic(t,k,q),d<64,q.op==Operation::And,
        q.left==routed(left,x,d as u32),q.right==keep(left,d as u32),
    ensures shifted(q,left,x,d),
{
    checked_logic(t,k,q);
    shift_result(left,x,d as u32);
    assert forall |j:u32| j<64 implies #[trigger] shift_bit(left,x,d as u32,j) by {
        shift_wiring(left,x,d as u32,j);
    }
}

pub open spec fn matrix_result(q:Question,op:GraphOp,x:u64)->bool {
    &&& matrix(op) && q.op==Operation::And
    &&& q.left==matrix_input(op,x) && q.right==matrix_mask(op)
    &&& forall |i:u64| i<64 ==> ((#[trigger] (q.result>>i))&1==1)==matrix_bit(op,x,i)
}

pub proof fn checked_matrix(t:text::Expected,k:int,q:Question,op:GraphOp,x:u64)
    requires arithmetic(t,k,q),matrix(op),q.op==Operation::And,
        q.left==matrix_input(op,x),q.right==matrix_mask(op),
    ensures matrix_result(q,op,x),
{
    checked_logic(t,k,q);
    assert forall |i:u64| i<64 implies ((#[trigger] (q.result>>i))&1==1)==matrix_bit(op,x,i) by {
        matrix_at(op,x,i);
    }
}

pub open spec fn multiplied(q:Question,x:u64,y:u64)->bool {
    &&& q.op==Operation::Add && (q.left,q.right)==product_inputs(x,y)
    &&& q.result as int==(x as int*y as int)%18446744073709551616int
}

pub proof fn checked_product(t:text::Expected,k:int,q:Question,x:u64,y:u64)
    requires arithmetic(t,k,q),q.op==Operation::Add,(q.left,q.right)==product_inputs(x,y),
    ensures multiplied(q,x,y),
{
    product_columns(x,y);
    wrapped_arithmetic(t,k,q);
}

pub open spec fn ticked(q:Question,x:u64,y:u64)->bool {
    &&& y>0 && q.op==Operation::Add && (q.left,q.right)==tick_inputs(x,y)
    &&& q.result as nat==clock_ticks(x,y) && 1<=q.result<=y
}

pub proof fn checked_tick(t:text::Expected,k:int,q:Question,x:u64,y:u64)
    requires arithmetic(t,k,q),y>0,q.op==Operation::Add,(q.left,q.right)==tick_inputs(x,y),
    ensures ticked(q,x,y),
{
    tick_columns(x,y);
    exact_arithmetic(t,k,q,clock_ticks(x,y) as int);
}

proof fn same_ticks(x:u64,y:u64)
    ensures clock_ticks(x,y)==graph::tick_steps(x,y),
    decreases y,
{
    if y>0 {same_ticks(y,(x%y) as u64);}
}

pub open spec fn transition_result(q:Question,step:bool,x:u64,y:u64,z:u64)->bool {
    let g=graph::io(if step {7u64} else {8u64},x,y,z,q.result);
    &&& transition_domain(x,y,z)
    &&& q.op==if step {Operation::Add} else {Operation::And}
    &&& (q.left,q.right)==transition_inputs(step,x,y,z)
    &&& q.result==transition_value(step,x,y,z)
    &&& graph::transition_lane_domain(g) && graph::transition_lanes(g)
}

pub proof fn lane_call(g:graph::Observation)
    requires g.op==7 || g.op==8,transition_domain(g.x,g.y,g.z),
        g.out==transition_value(g.op==7,g.x,g.y,g.z),
    ensures graph::transition_value(0,g.x,g.y,g.z)==1,
        graph::transition_value(g.op,g.x,g.y,g.z)==g.out,
        graph::transition_lane_domain(g),graph::transition_lanes(g),
{
    graph::transition_lane_equivalence(g);
}

pub proof fn checked_transition(t:text::Expected,k:int,q:Question,step:bool,x:u64,y:u64,z:u64)
    requires arithmetic(t,k,q),transition_domain(x,y,z),
        q.op==if step {Operation::Add} else {Operation::And},
        (q.left,q.right)==transition_inputs(step,x,y,z),
    ensures transition_result(q,step,x,y,z),
{
    transition_columns(step,x,y,z);
    if step {wrapped_arithmetic(t,k,q);} else {checked_logic(t,k,q);}
    lane_call(graph::io(if step {7u64} else {8u64},x,y,z,q.result));
}

pub open spec fn component_result(q:Question,x:u64,y:u64,z:u64,c:bool)->bool {
    &&& z<4 && q.op==Operation::Add
    &&& (q.left,q.right)==component_inputs(x,y,z,c)
    &&& q.result as i64 as int==hamilton(x,y,z,c)
    &&& -4294967296<=q.result as i64 as int<=4294967296
}

pub proof fn checked_component(t:text::Expected,k:int,q:Question,x:u64,y:u64,z:u64,c:bool)
    requires arithmetic(t,k,q),z<4,q.op==Operation::Add,
        (q.left,q.right)==component_inputs(x,y,z,c),
    ensures component_result(q,x,y,z,c),
{
    component_columns(x,y,z,c);
    wrapped_arithmetic(t,k,q);
}

pub open spec fn reconstructed(q:Question,x:u64,y:u64,z:u64)->bool {
    &&& crt_domain(x,y,z) && q.op==Operation::Sub
    &&& (q.left,q.right)==crt_inputs(x,y,z)
    &&& q.result as int==crt_sum(x,y,z)%60 && q.result<60
    &&& q.result%3==x && q.result%4==y && q.result%5==z
}

pub proof fn checked_crt(t:text::Expected,k:int,q:Question,x:u64,y:u64,z:u64)
    requires arithmetic(t,k,q),crt_domain(x,y,z),q.op==Operation::Sub,
        (q.left,q.right)==crt_inputs(x,y,z),
    ensures reconstructed(q,x,y,z),
{
    crt_columns(x,y,z);
    exact_arithmetic(t,k,q,crt_sum(x,y,z)%60);
}

pub open spec fn divided(q:Question,op:GraphOp,x:u64,y:u64)->bool {
    &&& divides(op,x,y) && q.op==division_kind(op)
    &&& (q.left,q.right)==division_inputs(op,x,y)
    &&& q.result as int==division_value(op,x,y) && q.result<=x
}

pub proof fn checked_division(t:text::Expected,k:int,q:Question,op:GraphOp,x:u64,y:u64)
    requires arithmetic(t,k,q),divides(op,x,y),q.op==division_kind(op),
        (q.left,q.right)==division_inputs(op,x,y),
    ensures divided(q,op,x,y),
{
    division_columns(op,x,y);
    exact_arithmetic(t,k,q,division_value(op,x,y));
}

pub open spec fn counted(q:Question,op:GraphOp,x:u64)->bool {
    &&& count_domain(op,x) && q.op==count_kind(op)
    &&& (q.left,q.right)==count_inputs(op,x)
    &&& q.result as int==count_value(op,x) && q.result<=64
}

pub proof fn checked_count(t:text::Expected,k:int,q:Question,op:GraphOp,x:u64)
    requires arithmetic(t,k,q),count_domain(op,x),q.op==count_kind(op),
        (q.left,q.right)==count_inputs(op,x),
    ensures counted(q,op,x),
{
    count_columns(op,x);
    exact_arithmetic(t,k,q,count_value(op,x));
}

proof fn exact_arithmetic(t:text::Expected,k:int,q:Question,n:int)
    requires arithmetic(t,k,q),!logical(q.op),0<=n<=u64::MAX,
        n==q.left+kernel::signed(q.op==Operation::Sub,q.right as int),
    ensures q.result as int==n,
{
    wrapped_arithmetic(t,k,q);
    assert(n%18446744073709551616int==n);
}

proof fn wrapped_arithmetic(t:text::Expected,k:int,q:Question)
    requires arithmetic(t,k,q),!logical(q.op),
    ensures q.result as int==(q.left+kernel::signed(q.op==Operation::Sub,q.right as int))%18446744073709551616int,
{
    let cs=choose |cs:Seq<Column>| {
        let r=word(cs,q.left,q.right,q.result,q.op);
        &&& #[trigger] actual(t,2*k+1,q,cs,false)
        &&& kernel::result(r)
        &&& kernel::request(t,2*k+1,q.left,q.right,q.op==Operation::Sub,r)
    };
    let r=word(cs,q.left,q.right,q.result,q.op);
    assert(kernel::result(r));
}

pub open spec fn field_result(q:Question,op:GraphOp,x:u64,y:u64)->bool {
    &&& field_domain(op,x,y) && q.op==field_kind(op)
    &&& (q.left,q.right)==field_inputs(op,x,y)
    &&& q.result==field_value(op,x,y)
}

pub proof fn checked_field(t:text::Expected,k:int,q:Question,op:GraphOp,x:u64,y:u64)
    requires arithmetic(t,k,q),field_domain(op,x,y),q.op==field_kind(op),
        (q.left,q.right)==field_inputs(op,x,y),
    ensures field_result(q,op,x,y),
{
    checked_logic(t,k,q);
    field_columns(op,x,y);
}

pub open spec fn row_wiring(r:Row,q:Question)->bool {
    &&& shift(r.original) ==> shifted(q,r.original==GraphOp::Shl,r.left,r.right)
    &&& r.original==GraphOp::Times ==> multiplied(q,r.left,r.right)
    &&& transition(r.original) ==> transition_result(q,r.original==GraphOp::Step,r.left,r.right,r.third)
    &&& component(r.original) ==> component_result(q,r.left,r.right,r.third,r.original!=GraphOp::Mulq)
    &&& r.original==GraphOp::Crt ==> reconstructed(q,r.left,r.right,r.third)
    &&& r.original==GraphOp::Tick ==> ticked(q,r.left,r.right)
    &&& division_op(r.original) ==> divided(q,r.original,r.left,r.right)
    &&& count_op(r.original) ==> counted(q,r.original,r.left)
    &&& field_op(r.original) ==> field_result(q,r.original,r.left,r.right)
    &&& matrix(r.original) ==> matrix_result(q,r.original,r.left)
    &&& board_op(r.original) ==> board_result(q,r.original==GraphOp::Plane,r.left,r.right)
}

pub open spec fn exact_parse(t:text::Expected,rs:Seq<Row>,n:usize)->bool {
    &&& rs.len()==n
    &&& exists |qs:Seq<Question>| {
        &&& qs.len()==n
        &&& forall |i:int| 0<=i<n ==> #[trigger] same_row(rs[i],qs[i]) && arithmetic(t,i,qs[i]) && row_wiring(rs[i],qs[i])
    }
}

pub open spec fn exact_rows(t:text::Expected,src:Seq<u8>,n:usize)->bool {
    forall |prior:Seq<u64>,rs:Seq<Row>| #[trigger] parsed(src,src.len() as int,prior,rs) ==> exact_parse(t,rs,n)
}

proof fn single_wiring(t:text::Expected,i:int,r:Row,q:Question,s:Seq<u8>,p:Seq<u64>)
    requires same_row(r,q),arithmetic(t,i,q),denotes(s,p,r),
    ensures row_wiring(r,q),
{
        if shift(r.original) || board_op(r.original) || matrix(r.original) || field_op(r.original) || count_op(r.original) || division_op(r.original)
            || transition(r.original) || component(r.original) || r.original==GraphOp::Crt || r.original==GraphOp::Tick || r.original==GraphOp::Times {
            if shift(r.original) {
                checked_shift(t,i,q,r.original==GraphOp::Shl,r.left,r.right);
            } else if r.original==GraphOp::Times {
                checked_product(t,i,q,r.left,r.right);
            } else if transition(r.original) {
                checked_transition(t,i,q,r.original==GraphOp::Step,r.left,r.right,r.third);
            } else if component(r.original) {
                checked_component(t,i,q,r.left,r.right,r.third,r.original!=GraphOp::Mulq);
            } else if r.original==GraphOp::Crt {
                checked_crt(t,i,q,r.left,r.right,r.third);
            } else if r.original==GraphOp::Tick {
                checked_tick(t,i,q,r.left,r.right);
            } else if division_op(r.original) {
                checked_division(t,i,q,r.original,r.left,r.right);
            } else if count_op(r.original) {
                checked_count(t,i,q,r.original,r.left);
            } else if field_op(r.original) {
                checked_field(t,i,q,r.original,r.left,r.right);
            } else if matrix(r.original) {
                checked_matrix(t,i,q,r.original,r.left);
            } else {
                checked_board(t,i,q,r.original==GraphOp::Plane,r.left,r.right);
            }
        }
}
proof fn certify_parse(t:text::Expected,src:Seq<u8>,mmb:Seq<u8>,n:usize,prior:Seq<u64>,rs:Seq<Row>)
    requires reference::established(omega64mm0_core::GENESIS@),text::canonical_text(t),
        0<n<=4096,t.rows@.len()==2*n,parsed(src,src.len() as int,prior,rs),restored(t,rs,n),
        omega64mm0_core::checked(t.source.0@,mmb,(2*n) as usize),
    ensures exact_parse(t,rs,n),
{
    let qs=choose |qs:Seq<Question>| {
        &&& qs.len()==n
        &&& forall |i:int| 0<=i<n ==> #[trigger] same_row(rs[i],qs[i]) && matched(t,i,qs[i])
    };
    assert forall |i:int| 0<=i<n implies #[trigger] same_row(rs[i],qs[i]) && arithmetic(t,i,qs[i]) && row_wiring(rs[i],qs[i]) by {
        assert(same_row(rs[i],qs[i]));
        checked_word(t,mmb,n,i,qs[i]);
        parsed_row(src,src.len() as int,prior,rs,i);
        let s=choose |s:Seq<u8>| #[trigger] denotes(s,prior.take(i),rs[i]);
        single_wiring(t,i,rs[i],qs[i],s,prior.take(i));
    }
    assert(rs.len()==n && qs.len()==n);
    assert(exists |questions:Seq<Question>| {
        &&& questions.len()==n
        &&& forall |j:int| 0<=j<n ==> #[trigger] same_row(rs[j],questions[j])
            && arithmetic(t,j,questions[j]) && row_wiring(rs[j],questions[j])
    }) by {
        let witness=qs;
        assert(witness.len()==n);
    }
}

proof fn exact_graph(t:text::Expected,src:Seq<u8>,target:Seq<u8>,mmb:Seq<u8>,n:usize)
    requires reference::established(omega64mm0_core::GENESIS@),received(t,src,target,mmb,n),
        0<n<=4096,omega64mm0_core::checked(target,mmb,(2*n) as usize),
    ensures exact_rows(t,src,n),
{
    assert forall |prior:Seq<u64>,rs:Seq<Row>| #[trigger] parsed(src,src.len() as int,prior,rs)
        implies exact_parse(t,rs,n) by {
        certify_parse(t,src,mmb,n,prior,rs);
    }
}

pub open spec fn certified(src:Seq<u8>,target:Seq<u8>,mmb:Seq<u8>,n:usize)->bool {
    exists |t:text::Expected| #[trigger] received(t,src,target,mmb,n) && exact_rows(t,src,n)
}

pub proof fn from_joined(g:Seq<u8>,src:Seq<u8>,target:Seq<u8>,mmb:Seq<u8>,n:usize)
    requires joined(g,src,target,mmb,n),reference::established(g),
    ensures certified(src,target,mmb,n),board_evidence(src),
{
    let t=choose |t:text::Expected| #[trigger] received(t,src,target,mmb,n);
    exact_graph(t,src,target,mmb,n);
    recover_boards(src,target,mmb,n);
}


proof fn resolved(src:Seq<u8>,ps:Seq<u64>,rs:Seq<Row>,i:int,a:Operand,value:u64)
    requires parsed(src,src.len() as int,ps,rs),0<=i<rs.len(),
        operand_value(a,ps.take(i))==Some(value),
    ensures claims::source_slot(rs,i,a,value),
{
    if let Operand::Prior(j)=a {
        assert(j<i);
        parsed_row(src,src.len() as int,ps,rs,j as int);
        assert(ps.take(i)[j as int]==ps[j as int]);
    }
}

// Use raw slots to recover the edges and the two checked rows for the result.
pub proof fn source_board(t:text::Expected,src:Seq<u8>,ps:Seq<u64>,rs:Seq<Row>,i:int,q:Question)
    requires parsed(src,src.len() as int,ps,rs),0<=i<rs.len(),
        same_row(rs[i],q),arithmetic(t,i,q),row_wiring(rs[i],q),
    ensures claims::board_row(rs,i),
{
    let r=rs[i];
    if board_op(r.original) || r.original==GraphOp::Meet || r.original==GraphOp::Or || r.original==GraphOp::Shr {
        parsed_row(src,src.len() as int,ps,rs,i);
        let s=choose |s:Seq<u8>| #[trigger] denotes(s,ps.take(i),r);
        assert(denotes(s,ps.take(i),r));
        assert(graph_value(r.original,r.x,r.y,r.z,ps.take(i))==Some((r.op,r.left,r.right,r.third)));
        resolved(src,ps,rs,i,r.x,r.left);
        resolved(src,ps,rs,i,r.y,r.right);
        if board_op(r.original) {
            assert(board_result(q,r.original==GraphOp::Plane,r.left,r.right));
            assert forall |w:u64| w<64 implies #[trigger] claims::at(rs,i,w)==
                member(r.original==GraphOp::Plane,r.left,r.right,w) by {
                assert(((q.result>>w)&1==1)==member(r.original==GraphOp::Plane,r.left,r.right,w));
            }
        } else if r.original==GraphOp::Shr {
            assert(shifted(q,false,r.left,r.right));
        } else {
            checked_logic(t,i,q);
        }
    }
}

pub open spec fn board_evidence(src:Seq<u8>)->bool {
    &&& exists |ps:Seq<u64>,rs:Seq<Row>| #[trigger] parsed(src,src.len() as int,ps,rs)
    &&& forall |ps:Seq<u64>,rs:Seq<Row>| #[trigger] parsed(src,src.len() as int,ps,rs) ==> claims::boards(rs)
}

proof fn recover_boards(src:Seq<u8>,target:Seq<u8>,mmb:Seq<u8>,n:usize)
    requires certified(src,target,mmb,n),bound_graph(omega64mm0_core::GENESIS@,src,target,n),
    ensures board_evidence(src),
{
    let t=choose |t:text::Expected| #[trigger] received(t,src,target,mmb,n) && exact_rows(t,src,n);
    let (values,rows,questions)=choose |values:Seq<u64>,rows:Seq<Row>,questions:Seq<Question>| {
        &&& rows.len()==n && questions.len()==n
        &&& #[trigger] parsed(src,src.len() as int,values,rows)
        &&& forall |i:int| 0<=i<n ==> #[trigger] same_row(rows[i],questions[i])
        &&& #[trigger] through(target,omega64mm0_core::GENESIS@,questions,n as int,target.len() as usize)
    };
    assert(parsed(src,src.len() as int,values,rows));
    assert forall |ps:Seq<u64>,rs:Seq<Row>| #[trigger] parsed(src,src.len() as int,ps,rs)
        implies claims::boards(rs) by {
        assert(exact_parse(t,rs,n));
        let qs=choose |qs:Seq<Question>| {
            &&& qs.len()==n
            &&& forall |i:int| 0<=i<n ==> #[trigger] same_row(rs[i],qs[i]) && arithmetic(t,i,qs[i]) && row_wiring(rs[i],qs[i])
        };
        assert forall |i:int| 0<=i<rs.len() implies #[trigger] claims::board_row(rs,i) by {
            assert(same_row(rs[i],qs[i]));
            source_board(t,src,ps,rs,i,qs[i]);
        }
    }
}

// Consumers supply the selected source graph, never an expected answer.
pub proof fn section_38_25(src:Seq<u8>,ps:Seq<u64>,rs:Seq<Row>,k:int,j:int,w:u64)
    requires board_evidence(src),parsed(src,src.len() as int,ps,rs),w<64,
    ensures claims::conclusions(rs,k,j,w),
{
    claims::section_38_25(rs,k,j,w);
}

pub open spec fn joined(genesis: Seq<u8>, source: Seq<u8>, target: Seq<u8>, mmb: Seq<u8>, rows: usize) -> bool {
    &&& genesis == omega64mm0_core::GENESIS@
    &&& omega64mmx_core::arithmetic_source::bound_graph(genesis, source, target, rows)
    &&& all_rows(genesis, source, target, rows)
    &&& exists |t:text::Expected| #[trigger] received(t,source,target,mmb,rows)
    &&& 0 < rows <= 4096
    &&& omega64mm0_core::checked(target, mmb, (2 * rows) as usize)
}

// An opcode and three raw slots retain distinctions erased by evaluation.
pub open spec fn raw(row:Row, node:RawNode) -> bool {
    &&& node.op == match row.original {
        GraphOp::Step=>7u64,
        GraphOp::Hit=>8u64,
        GraphOp::Dot=>9u64,
        GraphOp::Spin=>10u64,
        GraphOp::Mulq=>33u64,
        GraphOp::Crt=>13u64,
        GraphOp::Tick=>14u64,
        GraphOp::Times=>23u64,
        GraphOp::Quot=>11u64,
        GraphOp::Rem=>12u64,
        GraphOp::Div=>30u64,
        GraphOp::Mod=>31u64,
        GraphOp::Count=>4u64,
        GraphOp::Eyes=>6u64,
        GraphOp::Shell=>17u64,
        GraphOp::Zoom=>5u64,
        GraphOp::Cell=>16u64,
        GraphOp::Conj=>18u64,
        GraphOp::Shadow=>20u64,
        GraphOp::Pinch=>1u64,
        GraphOp::Coherence=>2u64,
        GraphOp::Transpose=>3u64,
        GraphOp::Plane=>15u64, GraphOp::No11=>19u64,
        GraphOp::Shl=>28u64, GraphOp::Shr=>29u64,
        GraphOp::Meet=>21u64, GraphOp::Plus=>22u64, GraphOp::Minus=>24u64,
        GraphOp::And=>25u64, GraphOp::Or=>26u64, GraphOp::Xor=>27u64, GraphOp::Neg=>32u64,
    }
    &&& node.refs == mask(row.x,row.y,row.z) as u64
    &&& node.x == ordinal(row.x) && node.y == ordinal(row.y) && node.z == ordinal(row.z)
}


// Relate Rust argument order to the arithmetic request. Negation's only
// value is argument x, but it is the right input of the subtraction.
pub open spec fn event(row:Row) -> graph::Observation {
    match row.original {
        GraphOp::Step => graph::io(7,row.left,row.right,row.third,row.result),
        GraphOp::Hit => graph::io(8,row.left,row.right,row.third,row.result),
        GraphOp::Dot => graph::io(9,row.left,row.right,row.third,row.result),
        GraphOp::Spin => graph::io(10,row.left,row.right,row.third,row.result),
        GraphOp::Mulq => graph::io(33,row.left,row.right,row.third,row.result),
        GraphOp::Crt => graph::io(13,row.left,row.right,row.third,row.result),
        GraphOp::Tick => graph::io(14,row.left,row.right,0,row.result),
        GraphOp::Times => graph::io(23,row.left,row.right,0,row.result),
        GraphOp::Quot => graph::io(11,row.left,row.right,0,row.result),
        GraphOp::Rem => graph::io(12,row.left,row.right,0,row.result),
        GraphOp::Div => graph::io(30,row.left,row.right,0,row.result),
        GraphOp::Mod => graph::io(31,row.left,row.right,0,row.result),
        GraphOp::Count => graph::io(4,row.left,0,0,row.result),
        GraphOp::Eyes => graph::io(6,row.left,0,0,row.result),
        GraphOp::Shell => graph::io(17,row.left,0,0,row.result),
        GraphOp::Zoom => graph::io(5,row.left,row.right,0,row.result),
        GraphOp::Cell => graph::io(16,row.left,row.right,0,row.result),
        GraphOp::Conj => graph::io(18,row.left,row.right,0,row.result),
        GraphOp::Shadow => graph::io(20,row.left,row.right,0,row.result),
        GraphOp::Pinch => graph::io(1,row.left,0,0,row.result),
        GraphOp::Coherence => graph::io(2,row.left,0,0,row.result),
        GraphOp::Transpose => graph::io(3,row.left,0,0,row.result),
        GraphOp::Plane => graph::io(15,row.left,row.right,0,row.result),
        GraphOp::No11 => graph::io(19,row.left,row.right,0,row.result),
        GraphOp::Shl => graph::io(28,row.left,row.right,0,row.result),
        GraphOp::Shr => graph::io(29,row.left,row.right,0,row.result),
        GraphOp::Meet => graph::io(21,row.left,row.right,0,row.result),
        GraphOp::And => graph::io(25,row.left,row.right,0,row.result),
        GraphOp::Or => graph::io(26,row.left,row.right,0,row.result),
        GraphOp::Xor => graph::io(27,row.left,row.right,0,row.result),
        GraphOp::Plus => graph::io(22,row.left,row.right,0,row.result),
        GraphOp::Minus => graph::io(24,row.left,row.right,0,row.result),
        GraphOp::Neg => graph::io(32,row.right,0,0,row.result),
    }
}

proof fn argument(a:Operand,prev:Seq<u64>,i:int,value:u64,refs:u64,slot:int)
    requires 0<=i<=prev.len(),
        operand_value(a,prev.take(i))==Some(value),
        graph::reference_at(refs,slot)==matches!(a,Operand::Prior(_)),
    ensures graph::resolves(graph::operand(refs,slot,ordinal(a)),prev,i,value),
{
    if let Operand::Prior(k)=a {
        assert(k<i);
        assert(prev.take(i)[k as int]==prev[k as int]);
    }
}

proof fn flags(x:Operand,y:Operand,z:Operand,refs:u64)
    requires refs==mask(x,y,z) as u64,
    ensures graph::reference_at(refs,0)==matches!(x,Operand::Prior(_)),
        graph::reference_at(refs,1)==matches!(y,Operand::Prior(_)),
        graph::reference_at(refs,2)==matches!(z,Operand::Prior(_)),
{
    assert(refs<8);
    assert((refs & 1 != 0) == (refs%2==1) && (refs & 2 != 0) == (refs%4>=2)
        && (refs & 4 != 0)==(refs>=4)) by(bit_vector) requires refs<8;
}

proof fn call_inputs(row:Row,prev:Seq<u64>,i:int,node:RawNode)
    requires 0<=i<prev.len(), raw(row,node),
        exists |s:Seq<u8>| #[trigger] denotes(s,prev.take(i),row),
    ensures graph::args_match(graph::statement(node,i),prev,i,event(row)),
{
    let s=choose |s:Seq<u8>| #[trigger] denotes(s,prev.take(i),row);
    assert(denotes(s,prev.take(i),row));
    let g=event(row);
    assert(graph_value(row.original,row.x,row.y,row.z,prev.take(i))==Some((row.op,row.left,row.right,row.third)));
    assert(operand_value(row.x,prev.take(i))==Some(g.x));
    assert(operand_value(row.y,prev.take(i))==Some(g.y));
    flags(row.x,row.y,row.z,node.refs);
    argument(row.x,prev,i,g.x,node.refs,0);
    argument(row.y,prev,i,g.y,node.refs,1);
    argument(row.z,prev,i,g.z,node.refs,2);
}

pub open spec fn emitted(program:Seq<u8>,reference:Seq<u8>,nodes:Seq<RawNode>) -> bool {
    exists |names:Seq<Seq<u8>>, split:int| {
        &&& instruction_names(names)
        &&& #[trigger] render::sole_entry(reference,split)
        &&& split+render::ENTRY@.len()==reference.len()
        &&& #[trigger] render::exact_entry(program.skip(split),nodes,names)
        &&& program==reference.take(split)+render::statement_body(render::canonical_statements(nodes),names)
        &&& rendered(nodes,render::canonical_statements(nodes))
        &&& render::well_formed(render::canonical_statements(nodes),names)
    }
}

pub open spec fn applies(rows:Seq<Row>,nodes:Seq<RawNode>,prior:Seq<u64>,i:int) -> bool {
    &&& prior[i]==rows[i].result
    &&& graph::args_match(render::canonical_statements(nodes)[i],prior,i,event(rows[i]))
}


// Derive the executable graph premises from the receiver's parsed rows.
// No returned trace, supplied result vector, or separate checker is assumed.
pub open spec fn events(rows:Seq<Row>) -> Seq<graph::Observation> {
    Seq::new(rows.len(), |i:int| event(rows[i]))
}

proof fn prior_slot(goals:Seq<graph::Observation>,prior:Seq<u64>,i:int,
    refs:u64,slot:int,word:u64,value:u64)
    requires 0<=i<prior.len(), prior.len()==goals.len(),
        graph::agrees(prior,goals,i),
        graph::resolves(graph::operand(refs,slot,word),prior,i,value),
    ensures graph::premise(goals,i,graph::reference_at(refs,slot),word,value),
{
    if graph::reference_at(refs,slot) {
        assert(word<i);
        assert(prior[word as int]==goals[word as int].out);
    }
}

proof fn component_call(g:graph::Observation)
    requires g.op==9 || g.op==10 || g.op==33, g.z<4,
        g.out as i64 as int==hamilton(g.x,g.y,g.z,g.op!=33),
    ensures graph::component_contribution(g,0)+graph::component_contribution(g,1)
        +graph::component_contribution(g,2)+graph::component_contribution(g,3)==g.out as i64 as int,
{
    assert forall |i:u64| i<4 implies #[trigger] graph::component_contribution(g,i)==
        component_term(g.x,g.y,g.z,g.op!=33,i) by {}
}

proof fn closed_call(nodes:Seq<RawNode>,rows:Seq<Row>,prior:Seq<u64>,i:int)
    requires nodes.len()==rows.len()==prior.len(), 0<=i<rows.len(),
        raw(rows[i],nodes[i]),applies(rows,nodes,prior,i),
        graph::agrees(prior,events(rows),i),
        exists |s:Seq<u8>| #[trigger] denotes(s,prior.take(i),rows[i]),
    ensures graph::closed_row(nodes,events(rows),i),
{
    let row=rows[i];
    let goals=events(rows);
    let g=goals[i];
    let node=nodes[i];
    let s=choose |s:Seq<u8>| #[trigger] denotes(s,prior.take(i),row);
    assert(denotes(s,prior.take(i),row));
    assert(graph_value(row.original,row.x,row.y,row.z,prior.take(i))==Some((row.op,row.left,row.right,row.third)));
    assert(graph::args_match(graph::statement(node,i),prior,i,g));
    prior_slot(goals,prior,i,node.refs,0,node.x,g.x);
    prior_slot(goals,prior,i,node.refs,1,node.y,g.y);
    prior_slot(goals,prior,i,node.refs,2,node.z,g.z);
    flags(row.x,row.y,row.z,node.refs);
    assert(node.refs<8);
    if g.op!=7 && g.op!=8 && g.op!=10 && g.op!=13 && g.op!=33 {assert(row.z==Operand::Literal(0) && node.refs<4);}
    if g.op==32 {
        assert(row.original==GraphOp::Neg);
        assert(row.y==Operand::Literal(0));
        assert(node.refs<2);
    }
    if g.op==7 || g.op==8 {
        lane_call(g);
        graph::transition_meaning(g);
    } else if g.op==9 || g.op==10 || g.op==33 {
        component_columns(g.x,g.y,g.z,g.op!=33);
        component_call(g);
        graph::component_meaning(g);
    } else if g.op==13 {
        graph::crt_meaning(g);
    } else if g.op==14 {
        same_ticks(g.x,g.y);
        graph::tick_meaning(g);
    } else if g.op==11 || g.op==12 || g.op==30 || g.op==31 {
        assert(divides(row.original,g.x,g.y));
        assert(g.out as int==division_value(row.original,g.x,g.y));
        graph::division_meaning(g);
    } else if g.op==4 || g.op==6 || g.op==17 {
        assert(row.y==Operand::Literal(0) && node.refs<2);
        assert(count_domain(row.original,g.x));
        assert(g.out as int==count_value(row.original,g.x));
        graph::count_meaning(g);
    } else if g.op==5 || g.op==16 || g.op==18 || g.op==20 {
        if g.op==18 || g.op==20 {
            assert(row.y==Operand::Literal(0) && node.refs<2);
        }
        assert(field_domain(row.original,g.x,g.y));
        assert(g.out==field_value(row.original,g.x,g.y));
        field_columns(row.original,g.x,g.y);
        graph::field_meaning(g);
    } else if 1<=g.op<=3 {
        assert(matrix(row.original));
        assert(row.y==Operand::Literal(0) && node.refs<2);
        assert(g.out==matrix_input(row.original,g.x) & matrix_mask(row.original));
        assert forall |j:u64| j<64 implies ((#[trigger] (g.out>>j))&1==1)==
            matrix_bit(row.original,g.x,j) by {
            matrix_at(row.original,g.x,j);
        }
        graph::matrix_meaning(g);
    } else if g.op==15 || g.op==19 {
        if g.op==19 { assert(node.refs==0); }
        assert(g.out==selected(g.op==15,g.x,g.y));
        assert forall |j:u64| j<64 implies ((#[trigger] (g.out>>j))&1==1)==member(g.op==15,g.x,g.y,j) by {
            selected_at(g.op==15,g.x,g.y,j);
        }
        graph::board_meaning(g);
    } else if g.op==21 || 25<=g.op<=27 {
        graph::bitwise_meaning(g);
    } else if g.op==28 || g.op==29 {
        graph::shift_meaning(g);
    } else {
        graph::arithmetic_meaning(g);
    }
}

pub open spec fn full_trace(stmts:Seq<graph::Statement>,trace:Seq<graph::Observation>,out:Seq<u64>) -> bool {
    &&& trace.len()==stmts.len() && out.len()==stmts.len()
    &&& graph::run_prefix(stmts,trace,out,stmts.len() as int)
}

pub open spec fn exact_execution(nodes:Seq<RawNode>,rows:Seq<Row>,prior:Seq<u64>) -> bool {
    let stmts=render::canonical_statements(nodes);
    let goals=events(rows);
    &&& graph::closed(nodes,goals)
    &&& forall |i:int| 0<=i<nodes.len() ==>
        #[trigger] graph::front_operands(goals[i],nodes[i].refs)
    &&& full_trace(stmts,goals,prior)
    &&& forall |i:int| 0<=i<rows.len() ==> {
        let g=#[trigger] goals[i];
        graph::row_domain(g.op,g.x,g.y,g.z)
    }
    &&& forall |trace:Seq<graph::Observation>,out:Seq<u64>|
        #[trigger] full_trace(stmts,trace,out) ==> trace==goals && out==prior
}

proof fn complete_observations(stmts:Seq<graph::Statement>,goals:Seq<graph::Observation>,prior:Seq<u64>)
    requires graph::observations(stmts,prior,goals),
    ensures full_trace(stmts,goals,prior),
{
    assert(graph::run_prefix(stmts,goals,prior,stmts.len() as int));
}

proof fn complete_calls(src:Seq<u8>,rows:Seq<Row>,prior:Seq<u64>,nodes:Seq<RawNode>)
    requires parsed(src,src.len() as int,prior,rows),0<rows.len()==nodes.len(),
        forall |i:int| 0<=i<rows.len() ==> #[trigger] raw(rows[i],nodes[i]),
        forall |i:int| 0<=i<rows.len() ==> #[trigger] applies(rows,nodes,prior,i),
    ensures exact_execution(nodes,rows,prior),
{
    let stmts=render::canonical_statements(nodes);
    let goals=events(rows);
    assert(rendered(nodes,stmts));
    assert forall |i:int| 0<=i<rows.len() implies #[trigger] prior[i]==goals[i].out by {
        assert(applies(rows,nodes,prior,i));
    }
    assert forall |i:int| 0<=i<nodes.len() implies #[trigger] graph::closed_row(nodes,goals,i) by {
        parsed_row(src,src.len() as int,prior,rows,i);
        assert(raw(rows[i],nodes[i]));
        assert(applies(rows,nodes,prior,i));
        assert(graph::agrees(prior,goals,i));
        closed_call(nodes,rows,prior,i);
    }
    graph::checked_trace(nodes,stmts,goals);
    assert(ext_equal(prior,Seq::new(goals.len(),|i:int| goals[i].out)));
    assert(graph::observations(stmts,prior,goals));
    complete_observations(stmts,goals,prior);
    assert forall |trace:Seq<graph::Observation>,out:Seq<u64>|
        #[trigger] full_trace(stmts,trace,out) implies trace==goals && out==prior by {
        graph::graph_equivalence(nodes,stmts,goals,trace,out);
        assert forall |i:int| 0<=i<out.len() implies #[trigger] out[i]==prior[i] by {
            assert(graph::args_match(stmts[i],out,i,goals[i]));
            assert(prior[i]==goals[i].out);
        }
        assert(ext_equal(out,prior));
    }
}

pub open spec fn typed(nodes:Seq<RawNode>) -> bool {
    exists |views:Seq<omega64lang_core::Layout>| views.len()==nodes.len()
        && #[trigger] graph::view_prefix(nodes,views)
}

pub open spec fn translation(program:Seq<u8>,reference:Seq<u8>,prior:Seq<u64>,rows:Seq<Row>,nodes:Seq<RawNode>) -> bool {
    &&& nodes.len()==rows.len()
    &&& forall |i:int| 0<=i<rows.len() ==> #[trigger] raw(rows[i],nodes[i])
    &&& forall |i:int| 0<=i<rows.len() ==> #[trigger] applies(rows,nodes,prior,i)
    &&& emitted(program,reference,nodes)
    &&& typed(nodes)
    &&& exact_execution(nodes,rows,prior)
}

pub open spec fn rust_bound(src:Seq<u8>,program:Seq<u8>,reference:Seq<u8>,n:usize) -> bool {
    &&& exists |prior:Seq<u64>,rows:Seq<Row>| #[trigger] parsed(src,src.len() as int,prior,rows)
    &&& exists |nodes:Seq<RawNode>| {
        &&& #[trigger] emitted(program,reference,nodes)
        &&& forall |prior:Seq<u64>,rows:Seq<Row>| #[trigger] parsed(src,src.len() as int,prior,rows)
            ==> rows.len()==n && translation(program,reference,prior,rows,nodes)
    }
}

// Pick one actual accepted layout for all runs, not a fresh target per row.
pub open spec fn confirms(t:text::Expected,i:int,row:Row,g:graph::Observation) -> bool {
    exists |q:Question| {
        &&& #[trigger] same_row(row,q)
        &&& arithmetic(t,i,q) && g.out==q.result && g.z==row.third
        &&& g.op!=7 && g.op!=8 && g.op!=10 && g.op!=13 && g.op!=33 ==> g.z==0
        &&& match g.op {
            7 | 8 => transition_result(q,g.op==7,g.x,g.y,g.z),
            9 | 10 | 33 => component_result(q,g.x,g.y,g.z,g.op!=33),
            13 => reconstructed(q,g.x,g.y,g.z),
            14 => ticked(q,g.x,g.y),
            23 => multiplied(q,g.x,g.y),
            11 => divided(q,GraphOp::Quot,g.x,g.y),
            12 => divided(q,GraphOp::Rem,g.x,g.y),
            30 => divided(q,GraphOp::Div,g.x,g.y),
            31 => divided(q,GraphOp::Mod,g.x,g.y),
            4 => g.y==0 && counted(q,GraphOp::Count,g.x),
            6 => g.y==0 && counted(q,GraphOp::Eyes,g.x),
            17 => g.y==0 && counted(q,GraphOp::Shell,g.x),
            5 => field_result(q,GraphOp::Zoom,g.x,g.y),
            16 => field_result(q,GraphOp::Cell,g.x,g.y),
            18 => field_result(q,GraphOp::Conj,g.x,g.y),
            20 => field_result(q,GraphOp::Shadow,g.x,g.y),
            1 => g.y==0 && matrix_result(q,GraphOp::Pinch,g.x),
            2 => g.y==0 && matrix_result(q,GraphOp::Coherence,g.x),
            3 => g.y==0 && matrix_result(q,GraphOp::Transpose,g.x),
            15 | 19 => board_result(q,g.op==15,g.x,g.y),
            28 | 29 => shifted(q,g.op==28,g.x,g.y),
            21 | 25 => q.op==Operation::And && q.left==g.x && q.right==g.y,
            26 => q.op==Operation::Or && q.left==g.x && q.right==g.y,
            27 => q.op==Operation::Xor && q.left==g.x && q.right==g.y,
            22 => q.op==Operation::Add && q.left==g.x && q.right==g.y,
            24 => q.op==Operation::Sub && q.left==g.x && q.right==g.y,
            32 => q.op==Operation::Sub && q.left==0 && q.right==g.x && g.y==0,
            _ => false,
        }
    }
}

pub open spec fn trace_rows(t:text::Expected,src:Seq<u8>,nodes:Seq<RawNode>) -> bool {
    forall |prior:Seq<u64>,rows:Seq<Row>,trace:Seq<graph::Observation>,out:Seq<u64>|
        #[trigger] parsed(src,src.len() as int,prior,rows)
        && #[trigger] full_trace(render::canonical_statements(nodes),trace,out) ==> {
            &&& out==prior && trace.len()==rows.len()
            &&& forall |i:int| 0<=i<rows.len() ==> #[trigger] confirms(t,i,rows[i],trace[i])
        }
}

pub open spec fn paired_execution(src:Seq<u8>,target:Seq<u8>,mmb:Seq<u8>,
    program:Seq<u8>,reference:Seq<u8>,n:usize) -> bool {
    exists |t:text::Expected,nodes:Seq<RawNode>| {
        &&& #[trigger] received(t,src,target,mmb,n)
        &&& #[trigger] emitted(program,reference,nodes)
        &&& trace_rows(t,src,nodes)
        &&& forall |prior:Seq<u64>,rows:Seq<Row>| #[trigger] parsed(src,src.len() as int,prior,rows)
            ==> rows.len()==n && translation(program,reference,prior,rows,nodes)
    }
}

proof fn event_operands(row:Row,s:Seq<u8>,prior:Seq<u64>)
    requires denotes(s,prior,row),
    ensures
        !transition(row.original) && row.original!=GraphOp::Crt &&
            row.original!=GraphOp::Spin && row.original!=GraphOp::Mulq ==> row.third==0,
        row.original==GraphOp::Neg ==> row.left==0 && row.op==Operation::Sub,
        row.original==GraphOp::Minus ==> row.op==Operation::Sub,
        row.original==GraphOp::Plus ==> row.op==Operation::Add,
        row.original==GraphOp::Xor ==> row.op==Operation::Xor,
        row.original==GraphOp::Or ==> row.op==Operation::Or,
        row.original==GraphOp::And || row.original==GraphOp::Meet ==> row.op==Operation::And,
{
    assert(graph_value(row.original,row.x,row.y,row.z,prior)==Some((row.op,row.left,row.right,row.third)));
}

proof fn confirm_fields(t:text::Expected,i:int,row:Row,q:Question)
    requires same_row(row,q),arithmetic(t,i,q),row_wiring(row,q),
        !transition(row.original) && row.original!=GraphOp::Crt &&
            row.original!=GraphOp::Spin && row.original!=GraphOp::Mulq ==> row.third==0,
        matches!(row.original,GraphOp::Zoom | GraphOp::Cell | GraphOp::Conj | GraphOp::Shadow |
        GraphOp::Plane | GraphOp::No11 | GraphOp::Shl | GraphOp::Shr),
    ensures confirms(t,i,row,event(row)),
{
    match row.original {
        GraphOp::Zoom | GraphOp::Cell | GraphOp::Conj | GraphOp::Shadow |
        GraphOp::Plane | GraphOp::No11 | GraphOp::Shl | GraphOp::Shr => {
            assert(confirms(t,i,row,event(row)));
        },
        _=>{},
    }
}

proof fn confirm_special(t:text::Expected,i:int,row:Row,q:Question)
    requires same_row(row,q),arithmetic(t,i,q),row_wiring(row,q),
        !transition(row.original) && row.original!=GraphOp::Crt &&
            row.original!=GraphOp::Spin && row.original!=GraphOp::Mulq ==> row.third==0,
        !matches!(row.original,GraphOp::Plus|GraphOp::Minus|GraphOp::Neg|GraphOp::Or|
            GraphOp::Xor|GraphOp::Meet|GraphOp::And),
    ensures confirms(t,i,row,event(row)),
{
    match row.original {
        GraphOp::Step | GraphOp::Hit | GraphOp::Dot | GraphOp::Spin | GraphOp::Mulq |
        GraphOp::Crt => { assert(confirms(t,i,row,event(row))); },
        GraphOp::Tick | GraphOp::Times | GraphOp::Quot | GraphOp::Rem | GraphOp::Div |
        GraphOp::Mod => { assert(confirms(t,i,row,event(row))); },
        GraphOp::Count | GraphOp::Eyes | GraphOp::Shell | GraphOp::Pinch |
        GraphOp::Coherence | GraphOp::Transpose => { assert(confirms(t,i,row,event(row))); },
        GraphOp::Zoom | GraphOp::Cell | GraphOp::Conj | GraphOp::Shadow |
        GraphOp::Plane | GraphOp::No11 | GraphOp::Shl | GraphOp::Shr => confirm_fields(t,i,row,q),
        _=>{},
    }
}

proof fn confirm_row(t:text::Expected,i:int,row:Row,q:Question,s:Seq<u8>,prior:Seq<u64>)
    requires denotes(s,prior,row),same_row(row,q),arithmetic(t,i,q),row_wiring(row,q),
    ensures confirms(t,i,row,event(row)),
{
    event_operands(row,s,prior);
    match row.original {
        GraphOp::Plus | GraphOp::Minus | GraphOp::Neg | GraphOp::Or |
        GraphOp::Xor | GraphOp::Meet | GraphOp::And => {
            assert(q.left==row.left && q.right==row.right);
            assert(confirms(t,i,row,event(row)));
        },
        _ => confirm_special(t,i,row,q),
    }
}

proof fn exact_question_at(t:text::Expected,rows:Seq<Row>,n:usize,i:int)
    requires exact_parse(t,rows,n), 0<=i<rows.len(),
    ensures exists |q:Question| #[trigger] same_row(rows[i],q) && arithmetic(t,i,q) && row_wiring(rows[i],q),
{
    let qs=choose |qs:Seq<Question>| {
        &&& qs.len()==n
        &&& forall |i:int| 0<=i<n ==> #[trigger] same_row(rows[i],qs[i]) && arithmetic(t,i,qs[i]) && row_wiring(rows[i],qs[i])
    };
    assert(0<=i<n);
    assert(same_row(rows[i],qs[i]));
    assert(arithmetic(t,i,qs[i]));
    assert(row_wiring(rows[i],qs[i]));
}

proof fn pair_trace(src:Seq<u8>,target:Seq<u8>,mmb:Seq<u8>,program:Seq<u8>,reference:Seq<u8>,n:usize)
    requires certified(src,target,mmb,n), rust_bound(src,program,reference,n),
    ensures paired_execution(src,target,mmb,program,reference,n),
{
    let t=choose |t:text::Expected| #[trigger] received(t,src,target,mmb,n) && exact_rows(t,src,n);
    let nodes=choose |nodes:Seq<RawNode>| {
        &&& #[trigger] emitted(program,reference,nodes)
        &&& forall |prior:Seq<u64>,rows:Seq<Row>| #[trigger] parsed(src,src.len() as int,prior,rows)
            ==> rows.len()==n && translation(program,reference,prior,rows,nodes)
    };
    assert forall |prior:Seq<u64>,rows:Seq<Row>,trace:Seq<graph::Observation>,out:Seq<u64>|
        #[trigger] parsed(src,src.len() as int,prior,rows)
        && #[trigger] full_trace(render::canonical_statements(nodes),trace,out) implies ({
            &&& out==prior && trace.len()==rows.len()
            &&& forall |i:int| 0<=i<rows.len() ==> #[trigger] confirms(t,i,rows[i],trace[i])
        }) by {
        assert(translation(program,reference,prior,rows,nodes));
        assert(trace==events(rows));
        assert(exact_parse(t,rows,n));
        assert(rows.len()==n);
        assert forall |i:int| 0<=i<rows.len() implies #[trigger] confirms(t,i,rows[i],trace[i]) by {
            parsed_row(src,src.len() as int,prior,rows,i);
            let s=choose |s:Seq<u8>| #[trigger] denotes(s,prior.take(i),rows[i]);
            assert(denotes(s,prior.take(i),rows[i]));
            exact_question_at(t,rows,n,i);
            let q=choose |q:Question| #[trigger] same_row(rows[i],q) && arithmetic(t,i,q) && row_wiring(rows[i],q);
            assert(trace[i]==event(rows[i]));
            confirm_row(t,i,rows[i],q,s,prior.take(i));
        }
    }
    assert(trace_rows(t,src,nodes));
}

proof fn bind_all(src:Seq<u8>,program:Seq<u8>,reference:Seq<u8>,rows:Seq<Row>,n:usize,nodes:Seq<RawNode>)
    requires 0<rows.len()==n,nodes.len()==rows.len(),emitted(program,reference,nodes),typed(nodes),
        forall |i:int| 0<=i<rows.len() ==> #[trigger] raw(rows[i],nodes[i]),
        exists |prior:Seq<u64>| #[trigger] parsed(src,src.len() as int,prior,rows),
    ensures rust_bound(src,program,reference,n),
{
    let ps=choose |prior:Seq<u64>| #[trigger] parsed(src,src.len() as int,prior,rows);
    assert forall |prior:Seq<u64>,rs:Seq<Row>| #[trigger] parsed(src,src.len() as int,prior,rs)
        implies rs.len()==n && translation(program,reference,prior,rs,nodes) by {
        parsed_unique(src,src.len() as int,ps,prior,rows,rs);
        assert forall |i:int| 0<=i<rs.len() implies #[trigger] raw(rs[i],nodes[i]) by {
            assert(equal_row(rows[i],rs[i]));
            assert(raw(rows[i],nodes[i]));
        }
        assert forall |i:int| 0<=i<rs.len() implies #[trigger] applies(rs,nodes,prior,i) by {
            parsed_row(src,src.len() as int,prior,rs,i);
            assert(raw(rs[i],nodes[i]));
            call_inputs(rs[i],prior,i,nodes[i]);
            assert(render::canonical_statements(nodes)[i]==graph::statement(nodes[i],i));
        }
        complete_calls(src,rs,prior,nodes);
        assert(translation(program,reference,prior,rs,nodes));
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires 0<rows.len()<=4096,
        exists |p:Seq<u64>| #[trigger] parsed(_source@,_source@.len() as int,p,rows@),
    ensures result.is_ok() ==> {
        &&& typed(result.unwrap()@)
        &&& forall |j:int| 0<=j<rows.len() ==> #[trigger] raw(rows@[j],result.unwrap()@[j])
        &&& rust.is_some() ==> rust_bound(_source@,rust.unwrap().0@,rust.unwrap().1@,rows.len())
    },
))]
pub fn render_rows(_source: &[u8], rows: &[omega64mmx_core::arithmetic_source::Row],
    rust: Option<(&[u8], &[u8])>) -> Result<Vec<RawNode>, Failure> {
    let mut nodes = Vec::<RawNode>::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=rows.len(), nodes.len()==i,
            forall |j:int| 0<=j<i ==> #[trigger] raw(rows@[j],nodes@[j]),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        let row = &rows[i];
        let op = match row.original {
            GraphOp::Step => 7,
            GraphOp::Hit => 8,
            GraphOp::Dot => 9,
            GraphOp::Spin => 10,
            GraphOp::Mulq => 33,
            GraphOp::Crt => 13,
            GraphOp::Tick => 14,
            GraphOp::Times => 23,
            GraphOp::Quot => 11,
            GraphOp::Rem => 12,
            GraphOp::Div => 30,
            GraphOp::Mod => 31,
            GraphOp::Count => 4,
            GraphOp::Eyes => 6,
            GraphOp::Shell => 17,
            GraphOp::Zoom => 5,
            GraphOp::Cell => 16,
            GraphOp::Conj => 18,
            GraphOp::Shadow => 20,
            GraphOp::Pinch => 1,
            GraphOp::Coherence => 2,
            GraphOp::Transpose => 3,
            GraphOp::Plane => 15,
            GraphOp::No11 => 19,
            GraphOp::Shl => 28,
            GraphOp::Shr => 29,
            GraphOp::Meet => 21,
            GraphOp::And => 25,
            GraphOp::Or => 26,
            GraphOp::Xor => 27,
            GraphOp::Plus => 22,
            GraphOp::Minus => 24,
            GraphOp::Neg => 32,
        };
        let (rx, x) = row.x.raw();
        let (ry, y) = row.y.raw();
        let (rz, z) = row.z.raw();
        let refs = rx as u64 + 2 * ry as u64 + 4 * rz as u64;
        nodes.push(RawNode { op, refs, x, y, z });
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(raw(rows@[i as int],nodes@[i as int]));
        }
        i += 1;
    }
    let _views = match omega64lang_core::business_graph::graph_views(&nodes) {
        Ok(views) => views,
        Err(error) => return Err(Failure::Layout(error)),
    };
    if let Some((program, reference)) = rust {
        let names = omega64mmx_core::arithmetic_source::rust_names();
        let head = match render::check_program(program, reference, &nodes, &names) {
            Ok(prefix) => prefix,
            Err(error) => return Err(Failure::Rust(error)),
        };
        if reference.len() - head.len() != render::ENTRY.len() {
            return Err(Failure::Rust(render::ProgramError::InvalidEntry));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let table=render::catalogue(names@);
            assert(ext_equal(table,name_bytes(names@)));
            assert(instruction_names(table));
            assert(render::sole_entry(reference@,head@.len() as int));
            assert(render::exact_entry(program@.skip(head@.len() as int),nodes@,table));
            assert(emitted(program@,reference@,nodes@));
            assert(graph::view_prefix(nodes@,_views@));
            assert(typed(nodes@));
            bind_all(_source@,program@,reference@,rows@,rows.len(),nodes@);
        }
    }
    Ok(nodes)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_ok() ==> {
        &&& joined(genesis@,source@,target@,mmb@,out.unwrap())
        &&& accounted(source@,target@,mmb@,out.unwrap())
        &&& 126+2*out.unwrap()<=file::proof_commands(mmb@)
        &&& file::proof_commands(mmb@)+252+130*out.unwrap()<=64*mmb.len()
        &&& 3*126 + 132*out.unwrap() <= 64*mmb.len()
        &&& reference::established(genesis@) ==> certified(source@,target@,mmb@,out.unwrap()) && board_evidence(source@)
        &&& rust.is_some() ==> rust_bound(source@,rust.unwrap().0@,rust.unwrap().1@,out.unwrap())
        &&& rust.is_some() && reference::established(genesis@) ==>
            paired_execution(source@,target@,mmb@,rust.unwrap().0@,rust.unwrap().1@,out.unwrap())
    },
))]
pub fn verify(
    genesis: &[u8], source: &[u8], target: &[u8], mmb: &[u8], rust: Option<(&[u8], &[u8])>,
) -> Result<usize, Failure> {
    let rows = match check_rows(genesis, source, target) {
        Err(e) => return Err(Failure::Question(e)),
        Ok(rows) => rows,
    };
    let _nodes = render_rows(source, &rows, rust)?;
    let theorems = verify_strict(genesis, target, mmb);
    let verdict = pair_results(Ok(rows.len()), theorems);
    match &verdict {
        Err(PairFailure::Proof(e)) => return Err(Failure::Proof(e)),
        Err(_) => return Err(Failure::Count),
        Ok(_) => {}
    }
    let out: Result<usize, Failure> = Ok(rows.len());
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(verdict.is_ok() && verdict.unwrap()==rows.len());
        every_row(genesis@,source@,target@,verdict.unwrap());
        restore_layout(source@,target@,mmb@,verdict.unwrap());
        assert(joined(genesis@,source@,target@,mmb@,verdict.unwrap()));
        if reference::established(genesis@) {
            from_joined(genesis@,source@,target@,mmb@,verdict.unwrap());
            if let Some((program,reference))=rust {
                pair_trace(source@,target@,mmb@,program@,reference@,rows.len());
            }
        }
        assert(out.is_ok() ==> {
            &&& typed(_nodes@)
            &&& forall |i:int| 0<=i<rows.len() ==> #[trigger] raw(rows@[i],_nodes@[i])
            &&& joined(genesis@,source@,target@,mmb@,out.unwrap())
            &&& reference::established(genesis@) ==> certified(source@,target@,mmb@,out.unwrap()) && board_evidence(source@)
            &&& rust.is_some() ==> rust_bound(source@,rust.unwrap().0@,rust.unwrap().1@,out.unwrap())
            &&& rust.is_some() && reference::established(genesis@) ==>
                paired_execution(source@,target@,mmb@,rust.unwrap().0@,rust.unwrap().1@,out.unwrap())
        });
    }
    out
}

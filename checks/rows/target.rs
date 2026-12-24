// Derive the canonical MM0 bytes from parsed operands. Only the first 129
// names are read from a layout. same_suffix proves independence of the layout.
use crate as receive;
use vstd::prelude::*;
use omega64mm0_core::{columns as k,conversion::Definition,text::Expected};
use k::{inline_product as mul, division as dv};
use dv::{construct as div,clock,crt,counts,hamilton as ham,lanes};
use omega64mmx_core::{arithmetic_source::{parsed,parsed_unique,equal_row,parsed_row,denotes,Row},
    arithmetic_question::{self as aq,GraphOp as Op,Operation,Operand,graph_value,computed}};
use receive::standard::ordinary as simple;
verus! {

pub open spec fn count_tag(op:Op)->u64 {
    if op==Op::Count {4} else if op==Op::Eyes {6} else {17}
}

pub open spec fn counting(op:Op,x:u64)->bool {
    let a=count_tag(op);
    let p=counts::build(a,x);
    &&& counts::domain(a,x)
    &&& counts::wiring(p,counts::table(p)) && dv::shape(counts::table(p))
    &&& counts::last(p).after.value==aq::count_value(op,x)
    &&& forall |j:int| 0<=j<counts::size(a) ==> k::result(#[trigger] p.words[j])
        && p.words[j].flags[64]==0
}

proof fn count_path(op:Op,x:u64)
    requires aq::count_domain(op,x),
    ensures counting(op,x),
{
    let a=count_tag(op);
    counts::construct_path(a,x);
    receive::tally::equality(op,x,a);
}

pub open spec fn quotient(op:Op,x:u64,y:u64)->bool {
    let p=div::build(x,y,aq::positive(op),aq::quotient_op(op));
    &&& dv::connected(p,div::table(p)) && dv::shape(div::table(p)) && dv::outcome(p)
    &&& dv::answer(p)==aq::division_value(op,x,y)
}

proof fn quotient_path(op:Op,x:u64,y:u64)
    requires aq::divides(op,x,y),
    ensures quotient(op,x,y),
{
    div::construct(x,y,aq::positive(op),aq::quotient_op(op));
}

pub open spec fn timing(x:u64,y:u64)->bool {
    let c=clock::build_clock(x,y);
    &&& dv::clock_links(c,clock::table(c)) && dv::shape(clock::table(c))
    &&& c.rounds.len()==aq::clock_ticks(x,y) && 1<=c.rounds.len()<=92
    &&& forall |i:int| 0<=i<c.rounds.len() ==> #[trigger] dv::transition(c,i)
}

proof fn same_ticks(x:u64,y:u64)
    ensures dv::ticks(x,y)==aq::clock_ticks(x,y),
    decreases y,
{
    if y>0 {same_ticks(y,(x%y) as u64);}
}

proof fn timer_path(x:u64,y:u64)
    requires y>0,
    ensures timing(x,y),
{
    clock::construct(x,y);
    same_ticks(x,y);
}

pub open spec fn residues(x:u64,y:u64,z:u64)->bool {
    let w=crt::build(x,y,z);
    let s=div::word_table(w);
    &&& crt::crt_wire(w,x,y,z,s) && dv::shape(s)
    &&& w.len()==14 && w[13].value==aq::crt_sum(x,y,z)%60
    &&& forall |j:int| 0<=j<14 ==> k::result(#[trigger] w[j])
}

proof fn crt_path(x:u64,y:u64,z:u64)
    requires aq::crt_domain(x,y,z),
    ensures residues(x,y,z),
{
    crt::construct_path(x,y,z);
    crt::crt_formula(x,y,z);
    crt::crt_unique(crt::build(x,y,z)[13].value as int,aq::crt_sum(x,y,z)%60,x,y,z);
}

pub open spec fn product(x:u64,y:u64)->bool {
    let w=mul::build(x,y);
    &&& mul::connected(w,mul::table(w)) && mul::shape(mul::table(w))
    &&& w.value==(x as int)*(y as int)%18446744073709551616int
}

pub open spec fn rotation(op:Op,x:u64,y:u64,z:u64)->bool {
    let c=op!=Op::Mulq;
    let p=ham::build(x,y,z,c);
    let s=div::word_table(p.words);
    &&& ham::wiring(p,s) && dv::shape(s) && p.words.len()==132
    &&& p.words[131].value==aq::hamilton(x,y,z,c) as u64
    &&& p.words[131].value as i64 as int==aq::hamilton(x,y,z,c)
    &&& forall |j:int| 0<=j<132 ==> k::result(#[trigger] p.words[j])
}
proof fn rotate(op:Op,x:u64,y:u64,z:u64)
    requires z<4,
    ensures rotation(op,x,y,z),
{
    let c=op!=Op::Mulq;
    let p=ham::build(x,y,z,c);
    ham::construct_path(x,y,z,c);
    aq::component_columns(x,y,z,c);
    assert(ham::term(p,0)==aq::component_term(x,y,z,c,0));
    assert(ham::term(p,1)==aq::component_term(x,y,z,c,1));
    assert(ham::term(p,2)==aq::component_term(x,y,z,c,2));
    assert(ham::term(p,3)==aq::component_term(x,y,z,c,3));
    assert(ham::component(p)==aq::hamilton(x,y,z,c));
    let a=p.words[131].value;
    let b=aq::hamilton(x,y,z,c) as u64;
    assert(a==b) by(bit_vector) requires a as i64==b as i64;
}

pub open spec fn resources(op:Op,x:u64,y:u64,z:u64)->bool {
    let p=lanes::build(x,y,z,op==Op::Hit);
    let v=lanes::last(p).after.value;
    &&& lanes::domain(x,y,z)
    &&& dv::shape(lanes::table(p)) && lanes::wiring(p,lanes::table(p))
    &&& lanes::outcome(p,v) && v==aq::transition_value(op==Op::Step,x,y,z)
    &&& forall |j:int| 0<=j<p.words.len() ==> k::result(#[trigger] p.words[j])
}

proof fn lane_path(op:Op,x:u64,y:u64,z:u64)
    requires aq::transition(op),aq::transition_domain(x,y,z),
    ensures resources(op,x,y,z),
{
    let p=lanes::build(x,y,z,op==Op::Hit);
    receive::lnequal1::domain(p);
    assert forall |i:int| 0<=i<6 implies
        (#[trigger] lanes::lane(x,i))<512 && lanes::lane(y,i)<512 && lanes::lane(z,i)<512 by {
        assert(lanes::format_ok(p,i));
    }
    if lanes::ready(x,z,6) {
        assert forall |i:int| 0<=i<6 implies #[trigger] lanes::enough(p,i) by {
            assert(lanes::lane(x,i)>=lanes::lane(z,i));
        }
        assert forall |i:int| 0<=i<6 implies
            (#[trigger] lanes::lane(x,i))-lanes::lane(z,i)+lanes::lane(y,i)<512 by {
            assert(lanes::overflow_free(p,i));
        }
    }
    lanes::construct_path(x,y,z,op==Op::Hit);
    receive::lnequal1::agree(p,lanes::last(p).after.value);
}

proof fn arithmetic_bit(x:u64,i:usize)
    requires i<64,
    ensures (aq::bit_at(x,i) as int)==k::digit(x as int,i as int),
{
    receive::hj::shift_high(x,i);
    assert((x>>i)&1<=1) by(bit_vector);
}

proof fn direct_column(op:Operation,a:u64,b:u64,j:int)
    requires 0<=j<64,
    ensures aq::connected(simple::chain(op,a,b),a,b,simple::answer(op,a,b),op,j),
{
    let i=j as usize;
    let cs=simple::chain(op,a,b);
    let v=simple::answer(op,a,b);
    let x=aq::bit_at(a,i);
    let y=aq::bit_at(b,i);
    let z=aq::bit_at(v,i);
    if aq::logical(op) {
        assert(aq::bit_at(a&b,i)==(x && y)) by(bit_vector)
            requires x==((a>>i)&1==1),y==((b>>i)&1==1);
        assert(aq::bit_at(a|b,i)==(x || y)) by(bit_vector)
            requires x==((a>>i)&1==1),y==((b>>i)&1==1);
        assert(aq::bit_at(a^b,i)==(x!=y)) by(bit_vector)
            requires x==((a>>i)&1==1),y==((b>>i)&1==1);
    } else {
        let sub=op==Operation::Sub;
        let w=k::canonical(a,b,sub);
        k::all_inputs(a,b,sub);
        arithmetic_bit(a,i);
        arithmetic_bit(b,i);
        arithmetic_bit(v,i);
        assert(k::encoded(w,j));
        assert(0<=w.flags[j]<2 && 0<=w.flags[j+1]<2);
        k::column_identity(x as int,y as int,w.flags[j],sub);
        assert(k::equation(w,j));
        assert(cs[j].incoming as int==w.flags[j]);
        assert(cs[j].outgoing as int==w.flags[j+1]);
    }
}

pub open spec fn plain(op:Op,x:u64,y:u64,v:int)->bool {
    let (kind,a,b)=simple::route(op,x,y);
    let cs=simple::chain(kind,a,b);
    &&& simple::direct(op) && cs.len()==64
    &&& simple::answer(kind,a,b)==v
    &&& forall |i:int| 0<=i<64 ==> #[trigger] aq::connected(cs,a,b,v as u64,kind,i)
}

// The domain test uses the original operand tags and prior results only.
pub open spec fn raw(op:Op,x:Operand,y:Operand,z:Operand,p:Seq<u64>,kind:Operation,a:u64,b:u64,c:u64)->bool {
    graph_value(op,x,y,z,p)==Some((kind,a,b,c))
}

proof fn regular(op:Op,x:Operand,y:Operand,z:Operand,p:Seq<u64>,kind:Operation,a:u64,b:u64,c:u64)
    requires raw(op,x,y,z,p,kind,a,b,c),simple::direct(op),
    ensures plain(op,a,b,computed(op,kind,a,b,c)),
{
    let (k1,u,v)=simple::route(op,a,b);
    if aq::shift(op) {
        aq::shift_result(op==Op::Shl,a,b as u32);
    } else if aq::field_op(op) {
        aq::field_columns(op,a,b);
    } else if simple::additive(op) {
        k::all_inputs(u,v,k1==Operation::Sub);
    }
    assert(simple::answer(k1,u,v)==computed(op,kind,a,b,c));
    let cs=simple::chain(k1,u,v);
    assert forall |i:int| 0<=i<64 implies
        #[trigger] aq::connected(cs,u,v,simple::answer(k1,u,v),k1,i) by {
        direct_column(k1,u,v,i);
    }
}

pub open spec fn path(op:Op,kind:Operation,a:u64,b:u64,c:u64)->bool {
    match op {
        Op::Count|Op::Eyes|Op::Shell=>counting(op,a),
        Op::Div|Op::Mod|Op::Quot|Op::Rem=>quotient(op,a,b),
        Op::Tick=>timing(a,b),
        Op::Crt=>residues(a,b,c),
        Op::Times=>product(a,b),
        Op::Dot|Op::Spin|Op::Mulq=>rotation(op,a,b,c),
        Op::Hit|Op::Step=>resources(op,a,b,c),
        _=>plain(op,a,b,computed(op,kind,a,b,c)),
    }
}

pub proof fn resolve(op:Op,x:Operand,y:Operand,z:Operand,p:Seq<u64>,kind:Operation,a:u64,b:u64,c:u64)
    requires raw(op,x,y,z,p,kind,a,b,c),
    ensures path(op,kind,a,b,c),
{
    match op {
        Op::Count|Op::Eyes|Op::Shell=>count_path(op,a),
        Op::Div|Op::Mod|Op::Quot|Op::Rem=>quotient_path(op,a,b),
        Op::Tick=>timer_path(a,b),
        Op::Crt=>crt_path(a,b,c),
        Op::Times=>mul::construct_path(a,b),
        Op::Dot|Op::Spin|Op::Mulq=>rotate(op,a,b,c),
        Op::Hit|Op::Step=>lane_path(op,a,b,c),
        _=>regular(op,x,y,z,p,kind,a,b,c),
    }
}

pub open spec fn expected_line(p:Seq<u64>,r:Row)->bool {
    &&& raw(r.original,r.x,r.y,r.z,p,r.op,r.left,r.right,r.third)
    &&& path(r.original,r.op,r.left,r.right,r.third)
    &&& r.name@==aq::identity(p.len() as u64,r.original,r.x,r.y,r.z) && r.name@.len()<=78
    &&& r.result==computed(r.original,r.op,r.left,r.right,r.third)
}

// Compare the inputs of the two columns separately. Equal intersections
// do not imply equal operand words.
proof fn bit_prefix(a:u64,b:u64,i:u64)
    requires i<64,forall |j:u64| j<64 ==> (((#[trigger] (a>>j))&1==1)==((b>>j)&1==1)),
    ensures a>>i==b>>i,
    decreases 64-i,
{
    assert(((a>>i)&1==1)==((b>>i)&1==1));
    if i==63 {
        assert(a>>i==b>>i) by(bit_vector)
            requires i==63,((a>>i)&1==1)==((b>>i)&1==1);
    } else {
        let j=(i+1) as u64;
        bit_prefix(a,b,j);
        assert(a>>i==b>>i) by(bit_vector)
            requires j==i+1,i<63,a>>j==b>>j,((a>>i)&1==1)==((b>>i)&1==1);
    }
}

proof fn transpose_columns(t:Expected,d:Seq<Definition>,x:u64)
    requires k::fixed_library(t,d),
    ensures k::boards::transpose(x)==aq::matrix_input(Op::Transpose,x),
{
    let a=k::boards::transpose(x);
    let b=aq::matrix_input(Op::Transpose,x);
    assert forall |i:u64| i<64 implies ((#[trigger] (a>>i))&1==1)==((b>>i)&1==1) by {
        k::boards::transposed(t,d,x,i);
        aq::matrix_at(Op::Transpose,x,i);
        assert(aq::matrix_mask(Op::Transpose)==u64::MAX);
        assert(b&u64::MAX==b) by(bit_vector);
        assert(omega64mm0_core::reference::transpose_index(i as int)==8*(i%8)+i/8);
    }
    bit_prefix(a,b,0);
    assert(a==b) by(bit_vector) requires a>>0u64==b>>0u64;
}

proof fn check_half(plane:bool,x:u64,y:u64,low:bool)
    requires plane ==> x<64 && y<64 && x&y==y,
    ensures aq::part(plane,x,y,low,64)==if plane {k::boards::plane_half(x,y,!low)}
        else {k::boards::separated(!low)},
{
    let a=aq::part(plane,x,y,low,64);
    let b=if plane {k::boards::plane_half(x,y,!low)} else {k::boards::separated(!low)};
    assert forall |i:u64| i<64 implies ((#[trigger] (a>>i))&1==1)==((b>>i)&1==1) by {
        aq::part_at(plane,x,y,low,64,i);
        if plane {
            let j=if low {0u64} else {3u64};
            let v=k::boards::clause(x,y,j);
            let w=k::boards::clause(x,y,(j+1) as u64);
            let z=k::boards::clause(x,y,(j+2) as u64);
            assert(b==v&w&z);
            let u=k::boards::axis(j);
            let s=k::boards::axis((j+1) as u64);
            let t=k::boards::axis((j+2) as u64);
            k::boards::axis_bit(i,j);
            k::boards::axis_bit(i,(j+1) as u64);
            k::boards::axis_bit(i,(j+2) as u64);
            let mask=if low {7u64} else {56u64};
            assert(((b>>i)&1==1)==(i&x&mask==y&mask)) by(bit_vector)
                requires i<64,x&y==y,b==v&w&z,(j==0 && mask==7)||(j==3 && mask==56),
                    (u>>i)&1==(i>>j)&1,(s>>i)&1==(i>>((j+1) as u64))&1,
                    (t>>i)&1==(i>>((j+2) as u64))&1,
                    v==if (x>>j)&1==0 {u64::MAX} else if (y>>j)&1==0 {!u} else {u},
                    w==if (x>>((j+1) as u64))&1==0 {u64::MAX}
                        else if (y>>((j+1) as u64))&1==0 {!s} else {s},
                    z==if (x>>((j+2) as u64))&1==0 {u64::MAX}
                        else if (y>>((j+2) as u64))&1==0 {!t} else {t};
        } else {
            let m=if low {14u64} else {48u64};
            let v=k::boards::axis(0); let w=k::boards::axis(1); let z=k::boards::axis(2);
            let u=k::boards::axis(3); let s=k::boards::axis(4); let t=k::boards::axis(5);
            k::boards::axis_bit(i,0); k::boards::axis_bit(i,1); k::boards::axis_bit(i,2);
            k::boards::axis_bit(i,3); k::boards::axis_bit(i,4); k::boards::axis_bit(i,5);
            assert(((b>>i)&1==1)==(i&(i<<1u32)&m==0)) by(bit_vector)
                requires i<64,(m==14 && b==!((v&w)|(w&z)|(z&u)))||(m==48 && b==!((u&s)|(s&t))),
                    (v>>i)&1==(i>>0u64)&1,(w>>i)&1==(i>>1u64)&1,(z>>i)&1==(i>>2u64)&1,
                    (u>>i)&1==(i>>3u64)&1,(s>>i)&1==(i>>4u64)&1,(t>>i)&1==(i>>5u64)&1;
        }
    }
    bit_prefix(a,b,0);
    assert(a==b) by(bit_vector) requires a>>0u64==b>>0u64;
}

pub open spec fn logic_tag(op:Op)->u64 {
    match op {
        Op::Pinch=>1u64,Op::Coherence=>2u64,Op::Transpose=>3u64,Op::Zoom=>5u64,
        Op::Plane=>15u64,Op::Cell=>16u64,Op::Conj=>18u64,Op::No11=>19u64,
        Op::Shadow=>20u64,Op::Meet=>21u64,Op::And=>25u64,Op::Or=>26u64,
        Op::Xor=>27u64,Op::Shl=>28u64,Op::Shr=>29u64,_=>0u64,
    }
}

pub fn tag_for(op:&Op)->(tag:u64)
    ensures tag==logic_tag(*op),
{
    match op {
        Op::Pinch=>1u64,Op::Coherence=>2u64,Op::Transpose=>3u64,Op::Zoom=>5u64,
        Op::Plane=>15u64,Op::Cell=>16u64,Op::Conj=>18u64,Op::No11=>19u64,
        Op::Shadow=>20u64,Op::Meet=>21u64,Op::And=>25u64,Op::Or=>26u64,
        Op::Xor=>27u64,Op::Shl=>28u64,Op::Shr=>29u64,_=>0u64,
    }
}

pub open spec fn logic_domain(op:Op)->bool {
    simple::routed_op(op) || aq::matrix(op)
}

pub proof fn logic_route(t:Expected,d:Seq<Definition>,r:Row,prior:Seq<u64>)
    requires receive::row_inputs(r,prior),logic_domain(r.original),k::fixed_library(t,d),
    ensures ({
        let tag=logic_tag(r.original);
        let refs=aq::mask(r.x,r.y,r.z) as u64;
        let (h,a,b)=k::logic_inputs(tag,r.left,r.right);
        let v=computed(r.original,r.op,r.left,r.right,r.third);
        let w=simple::routed_word(r.original,r.left,r.right,v as u64);
        &&& r.z==Operand::Literal(0) && r.third==0
        &&& aq::operand_value(r.x,prior)==Some(r.left) && aq::operand_value(r.y,prior)==Some(r.right)
        &&& k::logic_slots(tag,refs,r.left,r.right,0)
        &&& (h,a,b)==(w.base,w.x,w.y)
        &&& k::logic_value(h,a,b)==v
    }),
{
    let op=r.original;
    let x=r.left;
    let y=r.right;
    let refs=aq::mask(r.x,r.y,r.z) as u64;
    assert(r.z==Operand::Literal(0) && refs<4);
    if op==Op::Transpose {
        transpose_columns(t,d,x);
    } else if aq::board_op(op) {
        let plane=op==Op::Plane;
        if plane {
            assert(x&y==y);
            assert(y&(!x)==0) by(bit_vector) requires x&y==y;
        }
        check_half(plane,x,y,true);
        check_half(plane,x,y,false);
    }
    regular(op,r.x,r.y,r.z,prior,r.op,x,y,r.third);
    let (kind,a,b)=simple::route(op,x,y);
    let h=if kind==Operation::And {5int} else if kind==Operation::Or {9int} else {13int};
    assert(k::logic_inputs(logic_tag(op),x,y)==(h,a,b));
    assert(k::logic_value(h,a,b)==simple::answer(kind,a,b));
}

pub proof fn from_parse(src:Seq<u8>,p:Seq<u64>,rows:Seq<Row>,i:int)
    requires parsed(src,src.len() as int,p,rows),0<=i<rows.len(),
    ensures expected_line(p.take(i),rows[i]),p[i]==rows[i].result,
        receive::row_inputs(rows[i],p.take(i)),
{
    parsed_row(src,src.len() as int,p,rows,i);
    let r=rows[i];
    let q=p.take(i);
    let line=choose |line:Seq<u8>| #[trigger] denotes(line,q,r);
    aq::identity_bound(q.len() as u64,r.original,r.x,r.y,r.z);
    resolve(r.original,r.x,r.y,r.z,q,r.op,r.left,r.right,r.third);
}

use omega64mm0_core::text;

// Only the term-name table in t is used to print an expected expression.
pub open spec fn board(t:Expected,v:dv::Request,z:u64,s:Seq<int>,wit:bool)->Seq<u8> {
    k::call_text(t,2,if wit {dv::bits(t,v,z,0)} else {dv::entries(t,s,0)})
}

pub open spec fn render(t:Expected,op:Op,x:u64,y:u64,z:u64,wit:bool)->Seq<u8> {
    match op {
        Op::Count|Op::Eyes|Op::Shell=>{
            let a=count_tag(op);
            let p=counts::build(a,x);
            board(t,counts::last(p),counts::last(p).after.value,counts::table(p),wit)
        },
        Op::Quot|Op::Rem|Op::Div|Op::Mod=>{
            let p=div::build(x,y,aq::positive(op),aq::quotient_op(op));
            board(t,p,dv::answer(p),div::table(p),wit)
        },
        Op::Tick=>{
            let p=clock::build_clock(x,y);
            board(t,dv::counter(p),p.rounds.len() as u64,clock::table(p),wit)
        },
        Op::Crt=>{
            let w=crt::build(x,y,z);
            board(t,crt::crt_last(w),w[13].value,div::word_table(w),wit)
        },
        Op::Times=>{
            let p=mul::build(x,y);
            k::call_text(t,2,if wit {mul::bits(t,p,p.value,0)} else {mul::entries(t,mul::table(p),0)})
        },
        Op::Dot|Op::Spin|Op::Mulq=>{
            let p=ham::build(x,y,z,op!=Op::Mulq);
            board(t,ham::last(p),p.words[131].value,div::word_table(p.words),wit)
        },
        Op::Hit|Op::Step=>{
            let p=lanes::build(x,y,z,op==Op::Hit);
            board(t,lanes::last(p),lanes::last(p).after.value,lanes::table(p),wit)
        },
        _=>{
            let (kind,a,b)=simple::route(op,x,y);
            seq![40u8,32u8]+receive::standard::formula(simple::chain(kind,a,b),kind,wit)+seq![32u8,41u8]
        }
    }
}
pub open spec fn name(i:int,r:Row,wit:bool)->Seq<u8> {
    aq::identity(i as u64,r.original,r.x,r.y,r.z)+
        (if wit {seq![95u8,119u8,105u8,116u8,110u8,101u8,115u8,115u8]}
         else {seq![95u8,115u8,111u8,117u8,110u8,100u8]})
}

// The kernel needs 64 witness selectors and the exact set of used
// definitions. Produce these from the question, never from the target.
pub open spec fn tabulated(op:Op)->bool {
    !simple::direct(op) && op!=Op::Times
}

pub open spec fn choices(d:Seq<Definition>,r:Row,v:dv::Request,s:Seq<int>,
    ids:[usize;64],used:[bool;20])->bool {
    &&& dv::routed(d,v,s,ids,used)
    &&& dv::answer(v)==computed(r.original,r.op,r.left,r.right,r.third)
    &&& forall |u:Expected| #[trigger] div::row_matches(u,0,v,s) ==>
        u.rows@[0].0@==render(u,r.original,r.left,r.right,r.third,true)
        && u.rows@[1].0@==render(u,r.original,r.left,r.right,r.third,false)
}

proof fn choose_basic(t:Expected,d:Seq<Definition>,r:Row,p:Seq<u64>)
    ->(plan:(dv::Request,Seq<int>,[usize;64],[bool;20]))
    requires k::fixed_library(t,d),receive::row_inputs(r,p),tabulated(r.original),
        matches!(r.original,Op::Count|Op::Eyes|Op::Shell|Op::Quot|Op::Rem|Op::Div|Op::Mod|Op::Tick),
    ensures choices(d,r,plan.0,plan.1,plan.2,plan.3),
        path(r.original,r.op,r.left,r.right,r.third),
{
    let op=r.original;
    let (x,y,z)=(r.left,r.right,r.third);
    let refs=aq::mask(r.x,r.y,r.z) as u64;
    assert(refs<8);
    resolve(op,r.x,r.y,r.z,p,r.op,x,y,z);
    match op {
        Op::Count|Op::Eyes|Op::Shell=>{
            let a=count_tag(op);
            let c=counts::build(a,x);
            let (ids,used)=counts::count_routes(t,d,a,refs,x,y,z);
            (counts::last(c),counts::table(c),ids,used)
        },
        Op::Quot|Op::Rem|Op::Div|Op::Mod=>{
            let a=match op {Op::Quot=>11u64,Op::Rem=>12u64,Op::Div=>30u64,_=>31u64};
            let q=div::build(x,y,aq::positive(op),aq::quotient_op(op));
            let (ids,used)=div::division_routes(t,d,a,refs,x,y,z);
            (q,div::table(q),ids,used)
        },
        Op::Tick=>{
            let c=clock::build_clock(x,y);
            let (ids,used)=clock::clock_routes(t,d,refs,x,y,z);
            same_ticks(x,y);
            assert(dv::answer(dv::counter(c))==c.rounds.len());
            (dv::counter(c),clock::table(c),ids,used)
        },
        _=>{assert(false); arbitrary()}
    }
}

proof fn choose_components(t:Expected,d:Seq<Definition>,r:Row,p:Seq<u64>)
    ->(plan:(dv::Request,Seq<int>,[usize;64],[bool;20]))
    requires k::fixed_library(t,d),receive::row_inputs(r,p),tabulated(r.original),
        !matches!(r.original,Op::Count|Op::Eyes|Op::Shell|Op::Quot|Op::Rem|Op::Div|Op::Mod|Op::Tick),
    ensures choices(d,r,plan.0,plan.1,plan.2,plan.3),
        path(r.original,r.op,r.left,r.right,r.third),
{
    let op=r.original;
    let (x,y,z)=(r.left,r.right,r.third);
    let refs=aq::mask(r.x,r.y,r.z) as u64;
    assert(refs<8);
    resolve(op,r.x,r.y,r.z,p,r.op,x,y,z);
    match op {
        Op::Crt=>{
            let w=crt::build(x,y,z);
            let (ids,used)=crt::crt_routes(t,d,refs,x,y,z);
            (crt::crt_last(w),div::word_table(w),ids,used)
        },
        Op::Dot|Op::Spin|Op::Mulq=>{
            let a=match op {Op::Dot=>9u64,Op::Spin=>10u64,_=>33u64};
            let w=ham::build(x,y,z,op!=Op::Mulq);
            let v=ham::last(w);
            let s=div::word_table(w.words);
            let (ids,used)=ham::component_routes(t,d,a,refs,x,y,z);
            assert(w==ham::replay(d,x,y,z,a!=33));
            assert(s==ham::replay_table(d,w));
            assert(dv::answer(v)==w.words[131].value);
            (v,s,ids,used)
        },
        _=>{
            assert(op==Op::Step || op==Op::Hit);
            let a=if op==Op::Step {7u64} else {8u64};
            let w=lanes::build(x,y,z,op==Op::Hit);
            let (ids,used)=lanes::lane_routes(t,d,a,refs,x,y,z);
            (lanes::last(w),lanes::table(w),ids,used)
        },
    }
}

pub proof fn choose_table(t:Expected,d:Seq<Definition>,r:Row,p:Seq<u64>)
    ->(plan:(dv::Request,Seq<int>,[usize;64],[bool;20]))
    requires k::fixed_library(t,d),receive::row_inputs(r,p),tabulated(r.original),
    ensures choices(d,r,plan.0,plan.1,plan.2,plan.3),
        path(r.original,r.op,r.left,r.right,r.third),
{
    if matches!(r.original,Op::Count|Op::Eyes|Op::Shell|Op::Quot|Op::Rem|Op::Div|Op::Mod|Op::Tick) {
        choose_basic(t,d,r,p)
    } else {
        choose_components(t,d,r,p)
    }
}

pub proof fn choose_product(t:Expected,d:Seq<Definition>,r:Row,p:Seq<u64>)
    ->(plan:([usize;64],[bool;16]))
    requires k::fixed_library(t,d),receive::row_inputs(r,p),r.original==Op::Times,
    ensures mul::routed(mul::replay(d,r.left,r.right),plan.0,plan.1),
        mul::replay(d,r.left,r.right)==mul::build(r.left,r.right),
        mul::replay_table(d,mul::replay(d,r.left,r.right))==mul::table(mul::build(r.left,r.right)),
        mul::replay(d,r.left,r.right).value==computed(r.original,r.op,r.left,r.right,r.third),
        product(r.left,r.right),
{
    mul::construct_path(r.left,r.right);
    mul::product_routes(t,d,aq::mask(r.x,r.y,r.z) as u64,r.left,r.right,r.third)
}

pub open spec fn paired(t:Expected,r:Row,n:int)->bool {
    &&& t.labels@.len()==2 && t.rows@.len()==2
    &&& t.labels@[0].0@==name(n,r,true) && t.labels@[1].0@==name(n,r,false)
    &&& t.rows@[0].0@==render(t,r.original,r.left,r.right,r.third,true)
    &&& t.rows@[1].0@==render(t,r.original,r.left,r.right,r.third,false)
}

pub proof fn column_bytes(t:Expected,r:Row,p:Seq<u64>)
    requires receive::row_inputs(r,p),receive::named(t,0,r),
        text::canonical_text(t),t.labels@.len()==2,t.rows@.len()==2,
        omega64mm0_core::reference::established(omega64mm0_core::GENESIS@),
        simple::direct(r.original),({
            let (kind,a,b)=simple::route(r.original,r.left,r.right);
            let v=simple::answer(kind,a,b);
            if aq::logical(kind) {
                let h=if kind==Operation::And {5int} else if kind==Operation::Or {9int} else {13int};
                k::logic_pair(t,0,h,a,b,v)
            } else {
                let w=k::canonical(a,b,kind==Operation::Sub);
                &&& k::request(t,1,a,b,w.sub,w)
                &&& t.rows@[0].0@==k::call_text(t,2,dv::bits(t,dv::sum_witness(w),v,0))
            }
        }),
    ensures paired(t,r,p.len() as int),
{
    let op=r.original;
    let (kind,a,b)=simple::route(op,r.left,r.right);
    regular(op,r.x,r.y,r.z,p,r.op,r.left,r.right,r.third);
    let q=aq::Question{name:t.labels@[0].0,op:kind,left:a,right:b,result:simple::answer(kind,a,b)};
    simple::from_columns(t,op,r.left,r.right,q);
}

pub open spec fn matches(t:Expected,i:int,r:Row,wit:bool)->bool {
    let j=2*i+(if wit {0int} else {1int});
    &&& t.labels@[j].0@==name(i,r,wit)
    &&& t.rows@[j].0@==render(t,r.original,r.left,r.right,r.third,wit)
}
proof fn match_one(t:Expected,i:int,p:Seq<u64>,rs:Seq<Row>,wit:bool)
    requires 0<=i<rs.len(),i<=4096,t.labels.len()==t.rows.len()==2*rs.len(),t.names.len()==129,
        expected_line(p.take(i),rs[i]),i<p.len(),receive::proved(t,p,rs,i),
    ensures matches(t,i,rs[i],wit),
{
    let r=rs[i];
    let op=r.original;
    let x=r.left;
    let y=r.right;
    let z=r.third;
    assert(receive::named(t,i,r));
    assert(p.take(i).len()==i);
    match op {
        Op::Count|Op::Eyes|Op::Shell=>{
            let b=choose |b:receive::hj::Input| #[trigger] receive::tally::ok_row(t,i,r,p.take(i),&b);
            assert(b.op==count_tag(op));
            assert(counts::bodies(t,i,count_tag(op),x));
            counts::construct_path(count_tag(op),x);
        },
        Op::Quot|Op::Rem|Op::Div|Op::Mod=>{
            let b=choose |b:receive::div::Input| #[trigger] receive::div::ok_row(t,i,r,p.take(i),&b);
            assert(div::bodies(t,i,x,y,aq::positive(op),aq::quotient_op(op)));
        },
        Op::Tick=>{
            let b=choose |b:receive::clock::Input| #[trigger] receive::clock::ok_row(t,i,r,p.take(i),&b);
            assert(clock::bodies(t,i,x,y));
        },
        Op::Crt=>{
            let b=choose |b:receive::crt::Input| #[trigger] receive::crt::ok_row(t,i,r,p.take(i),&b);
            assert(crt::bodies(t,i,x,y,z));
        },
        Op::Times=>{
            let b=choose |b:receive::prod::Input| #[trigger] receive::prod::ok_row(t,i,r,p.take(i),&b);
            assert(mul::bodies(t,i,x,y));
        },
        Op::Dot|Op::Spin|Op::Mulq=>{
            let b=choose |b:receive::hj::Input| #[trigger] receive::hj::ok_row(t,i,r,p.take(i),&b);
            assert(ham::bodies(t,i,x,y,z,op!=Op::Mulq));
        },
        Op::Hit|Op::Step=>{
            let b=choose |b:receive::lanejoin::Input| #[trigger] receive::lanejoin::ok_row(t,i,r,p.take(i),&b);
            assert(lanes::bodies(t,i,x,y,z,op==Op::Hit));
        },
        _=>{assert(simple::bodies(t,i,op,x,y));}
    }
}

// Equal spelling of all symbols that the board printers can select.
pub open spec fn dictionary(t:Expected,u:Expected)->bool {
    &&& t.names@.len()>=129 && u.names@.len()>=129
    &&& forall |i:int| 0<=i<129 ==> (#[trigger] t.names@[i]).0@==u.names@[i].0@
}

proof fn same_args(t:Expected,u:Expected,r:k::Word,i:int,k:int,b:Seq<u8>)
    requires dictionary(t,u),0<=k<=4,
    ensures k::args_text(t,r,i,k,b)==k::args_text(u,r,i,k,b),
    decreases 4-k,
{
    if k<4 {
        same_args(t,u,r,i,k+1,b);
        let id=if k==k::outputs(r,i){0int}else{1int};
        assert(t.names@[id].0@==u.names@[id].0@);
    }
}

proof fn dv_list(t:Expected,u:Expected,s:Seq<int>,j:int)
    requires dictionary(t,u),dv::shape(s),0<=j<=64,
    ensures dv::entries(t,s,j)==dv::entries(u,s,j),
    decreases 64-j,
{
    if j<64 {
        dv_list(t,u,s,j+1);
        if j>=20 || s[j]<0 {
            assert(t.names@[0].0@==u.names@[0].0@);
        } else if j<16 {
            same_args(t,u,dv::local(j,s[j]),1,0,dv::entries(u,s,j+1));
            assert(t.names@[113+j].0@==u.names@[113+j].0@);
        } else {
            assert(t.names@[9+j-16].0@==u.names@[9+j-16].0@);
            assert(t.names@[s[j]].0@==u.names@[s[j]].0@);
            assert(t.names@[1-s[j]].0@==u.names@[1-s[j]].0@);
        }
    }
}

proof fn dv_bits(t:Expected,u:Expected,v:dv::Request,z:u64,k:int)
    requires dictionary(t,u),readable(v),0<=k<=64,
    ensures dv::bits(t,v,z,k)==dv::bits(u,v,z,k),
    decreases 64-k,
{
    if k<64 {
        dv_bits(t,u,v,z,k+1);
        if v.quotient {assert(dv::step(v.work,k));}
        let h=dv::bit_id(v,k);
        let p=dv::choice(v,z,k);
        assert(0<=dv::triple(v,k)<8);
        assert(t.names@[h].0@==u.names@[h].0@);
        assert(t.names@[p].0@==u.names@[p].0@);
        assert(t.names@[1-p].0@==u.names@[1-p].0@);
    }
}

proof fn mul_list(t:Expected,u:Expected,s:Seq<int>,j:int)
    requires dictionary(t,u),mul::shape(s),0<=j<=64,
    ensures mul::entries(t,s,j)==mul::entries(u,s,j),
    decreases 64-j,
{
    if j<64 {
        mul_list(t,u,s,j+1);
        if j<16 && s[j]>=0 {
            let end=seq![41u8,32u8]+mul::entries(u,s,j+1);
            same_args(t,u,mul::local(j,1,s[j]),1,0,end);
            assert(t.names@[113+4*(j/2%2)+2+j%2].0@==u.names@[113+4*(j/2%2)+2+j%2].0@);
            assert(mul::add(t,j,1,s[j],end)==mul::add(u,j,1,s[j],end));
            same_args(t,u,mul::local(j,0,s[j]),1,0,mul::add(u,j,1,s[j],end));
            assert(t.names@[113+4*(j/2%2)+j%2].0@==u.names@[113+4*(j/2%2)+j%2].0@);
            assert(t.names@[5+j/4].0@==u.names@[5+j/4].0@);
        } else {
            assert(t.names@[0].0@==u.names@[0].0@);
        }
    }
}

proof fn mul_bits(t:Expected,u:Expected,w:mul::Wiring,z:u64,k:int)
    requires dictionary(t,u),w.subtotal.len()==65,0<=k<=64,
    ensures mul::bits(t,w,z,k)==mul::bits(u,w,z,k),
    decreases 64-k,
{
    if k<64 {
        mul_bits(t,u,w,z,k+1);
        let h=89+mul::summand(w,k);
        let p=k::digit(z as int,k);
        assert(t.names@[h].0@==u.names@[h].0@);
        assert(t.names@[p].0@==u.names@[p].0@);
        assert(t.names@[1-p].0@==u.names@[1-p].0@);
    }
}

pub open spec fn readable(v:dv::Request)->bool {
    &&& v.quotient ==> (forall |j:int| 0<=j<64 ==> #[trigger] dv::step(v.work,j))
    &&& !v.quotient ==> k::links(v.after)
}

proof fn same_board(t:Expected,u:Expected,v:dv::Request,z:u64,s:Seq<int>,wit:bool)
    requires dictionary(t,u),dv::shape(s),readable(v),
    ensures board(t,v,z,s,wit)==board(u,v,z,s,wit),
{
    assert(t.names@[2].0@==u.names@[2].0@);
    if wit {dv_bits(t,u,v,z,0);} else {dv_list(t,u,s,0);}
}

proof fn same_print(t:Expected,u:Expected,op:Op,kind:Operation,x:u64,y:u64,z:u64,wit:bool)
    requires dictionary(t,u),path(op,kind,x,y,z),
    ensures render(t,op,x,y,z,wit)==render(u,op,x,y,z,wit),
{
    match op {
        Op::Count|Op::Eyes|Op::Shell=>{
            let p=counts::build(count_tag(op),x);
            assert(counts::wire(p,counts::table(p),counts::size(p.op)-1));
            same_board(t,u,counts::last(p),counts::last(p).after.value,counts::table(p),wit);
        },
        Op::Quot|Op::Rem|Op::Div|Op::Mod=>{
            let p=div::build(x,y,aq::positive(op),aq::quotient_op(op));
            same_board(t,u,p,dv::answer(p),div::table(p),wit);
        },
        Op::Tick=>{
            let p=clock::build_clock(x,y);
            assert(dv::clock_step(p,clock::table(p),p.rounds.len()-1));
            same_board(t,u,dv::counter(p),p.rounds.len() as u64,clock::table(p),wit);
        },
        Op::Crt=>{
            let w=crt::build(x,y,z);
            assert(dv::uses(w[13],div::word_table(w)));
            same_board(t,u,crt::crt_last(w),w[13].value,div::word_table(w),wit);
        },
        Op::Times=>{
            let p=mul::build(x,y);
            assert(t.names@[2].0@==u.names@[2].0@);
            if wit {mul_bits(t,u,p,p.value,0);} else {mul_list(t,u,mul::table(p),0);}
        },
        Op::Dot|Op::Spin|Op::Mulq=>{
            let p=ham::build(x,y,z,op!=Op::Mulq);
            assert(dv::uses(p.words[131],div::word_table(p.words)));
            same_board(t,u,ham::last(p),p.words[131].value,div::word_table(p.words),wit);
        },
        Op::Hit|Op::Step=>{
            let p=lanes::build(x,y,z,op==Op::Hit);
            assert(dv::uses(p.words[lanes::size(p)-1],lanes::table(p)));
            same_board(t,u,lanes::last(p),lanes::last(p).after.value,lanes::table(p),wit);
        },
        _=>{},
    }
}

pub open spec fn expected_theorem(t:Expected,i:int,r:Row,wit:bool)->Seq<u8> {
    let body=render(t,r.original,r.left,r.right,r.third,wit);
    text::statement(name(i,r,wit),text::literal_board(64),text::interior(body))
}
pub open spec fn suffix(t:Expected,rs:Seq<Row>,i:int)->Seq<u8>
    decreases rs.len()-i,
{
    if i<0 || i>=rs.len() {seq![]} else {
        expected_theorem(t,i,rs[i],true)+(expected_theorem(t,i,rs[i],false)+suffix(t,rs,i+1))
    }
}
pub open spec fn exactly(t:Expected,rs:Seq<Row>,i:int)->bool {
    matches(t,i,rs[i],true) && matches(t,i,rs[i],false)
}
proof fn reconstruct(t:Expected,rs:Seq<Row>,i:int)
    requires 0<=i<=rs.len(),t.rows.len()==t.labels.len()==2*rs.len(),t.names.len()==129,
        forall |j:int| 0<=j<rs.len() ==> #[trigger] exactly(t,rs,j),
    ensures text::theorems(t,2*i)==suffix(t,rs,i),
    decreases rs.len()-i,
{
    if i<rs.len() {
        assert(exactly(t,rs,i));
        reconstruct(t,rs,i+1);
        reveal_with_fuel(text::theorems,2);
    }
}
pub open spec fn whole(src:Seq<u8>,t:Expected,rs:Seq<Row>,p:Seq<u64>)->bool {
    &&& parsed(src,src.len() as int,p,rs)
    &&& t.source.0@==omega64mm0_core::GENESIS@+suffix(t,rs,0)
    &&& 1<=rs.len()<=4096
    &&& forall |i:int| 0<=i<rs.len() ==> #[trigger] exactly(t,rs,i)
         && expected_line(p.take(i),rs[i]) && p[i]==rs[i].result
}
// A target composed from correctly rendered single-row declarations
// agrees byte for byte with the independently specified full target.
pub proof fn assembled_bytes(src:Seq<u8>,p:Seq<u64>,rs:Seq<Row>,t:Expected,u:Expected,
    d:Seq<Definition>,original:Seq<Expected>,parts:Seq<Expected>,rows:Seq<Seq<u8>>)
    requires parsed(src,src.len() as int,p,rs),0<rs.len()==parts.len()==rows.len(),
        omega64mm0_core::reference::established(omega64mm0_core::GENESIS@),
        text::canonical_text(t),k::fixed_library(t,d),t.bodies@.len()==126,
        original.len()==rs.len(),u.names@==t.names@,u.bodies@==t.bodies@,u.hyp.0@==t.hyp.0@,
        u.rows@.len()==u.labels@.len()==2*rs.len(),u.source.0@==k::join_rows(rows),
        forall |i:int| #![trigger parts[i]] 0<=i<rs.len() ==> ({
            let part=parts[i];
            &&& k::row_template(t,original[i],d,rs[i].name@)
            &&& k::constructed(original[i],part,d,rows[i]) && paired(part,rs[i],i) && k::sized_pair(rows[i])
            &&& u.rows@[2*i].0@==part.rows@[0].0@ && u.rows@[2*i+1].0@==part.rows@[1].0@
            &&& u.labels@[2*i].0@==part.labels@[0].0@ && u.labels@[2*i+1].0@==part.labels@[1].0@
        }),
    ensures whole(src,u,rs,p),text::canonical_text(u),k::fixed_library(u,d),
        omega64mm0_core::file::expanded(u),omega64mm0_core::pairing(u.labels@)==Some(None),
        u.source.0@.len()<=16777216,
{
    assert forall |i:int| 0<=i<rs.len() implies
        receive::copied(u,i,original[i],#[trigger] parts[i],d,rows[i],rs[i]) by {
        assert(k::constructed(original[i],parts[i],d,rows[i]));
        assert(k::row_template(t,original[i],d,rs[i].name@));
    }
    receive::assemble_rows(src,p,rs,t,u,d,original,parts,rows);
    assert forall |i:int| 0<=i<rs.len() implies #[trigger] exactly(u,rs,i)
         && expected_line(p.take(i),rs[i]) && p[i]==rs[i].result by {
        let r=rs[i];
        let w=parts[i];
        from_parse(src,p,rs,i);
        assert(paired(w,r,i));
        assert(dictionary(w,u));
        same_print(w,u,r.original,r.op,r.left,r.right,r.third,true);
        same_print(w,u,r.original,r.op,r.left,r.right,r.third,false);
    }
    reconstruct(u,rs,0);
}

proof fn assemble(src:Seq<u8>,t:Expected,rs:Seq<Row>,p:Seq<u64>)
    requires receive::represents(src,t,p,rs),rs.len()>0,t.bodies.len()==126,t.names.len()==129,
    ensures whole(src,t,rs,p),
{
    text::fixed_theorems(t);
    assert forall |i:int| 0<=i<rs.len() implies #[trigger] exactly(t,rs,i)
         && expected_line(p.take(i),rs[i]) && p[i]==rs[i].result by {
        from_parse(src,p,rs,i);
        match_one(t,i,p,rs,true);
        match_one(t,i,p,rs,false);
    }
    reconstruct(t,rs,0);
}

proof fn combine(src:Seq<u8>,t:Expected,rs:Seq<Row>,p:Seq<u64>)
    requires parsed(src,src.len() as int,p,rs),
        t.source.0@==omega64mm0_core::GENESIS@+suffix(t,rs,0),
        1<=rs.len()<=4096,
        forall |i:int| 0<=i<rs.len() ==> #[trigger] exactly(t,rs,i)
            && expected_line(p.take(i),rs[i]) && p[i]==rs[i].result,
    ensures whole(src,t,rs,p),
{}

proof fn every_parse(src:Seq<u8>,t:Expected,rs:Seq<Row>,p:Seq<u64>,ss:Seq<Row>,q:Seq<u64>)
    requires whole(src,t,rs,p),parsed(src,src.len() as int,q,ss),
        t.rows.len()==t.labels.len()==2*rs.len(),t.names.len()==129,
    ensures q==p,whole(src,t,ss,q),
{
    parsed_unique(src,src.len() as int,p,q,rs,ss);
    assert forall |i:int| 0<=i<ss.len() implies #[trigger] exactly(t,ss,i)
         && expected_line(q.take(i),ss[i]) && q[i]==ss[i].result by {
        assert(equal_row(rs[i],ss[i]));
        assert(exactly(t,rs,i));
        from_parse(src,q,ss,i);
    }
    reconstruct(t,rs,0);
    reconstruct(t,ss,0);
    assert(1<=ss.len()<=4096);
    assert(suffix(t,ss,0)==suffix(t,rs,0));
    assert(t.source.0@==omega64mm0_core::GENESIS@+suffix(t,ss,0));
    combine(src,t,ss,q);
}

proof fn same_suffix(t:Expected,u:Expected,rs:Seq<Row>,p:Seq<u64>,i:int)
    requires dictionary(t,u), 0<=i<=rs.len(),
        forall |j:int| 0<=j<rs.len() ==> #[trigger] expected_line(p.take(j),rs[j]),
    ensures suffix(t,rs,i)==suffix(u,rs,i),
    decreases rs.len()-i,
{
    if i<rs.len() {
        let r=rs[i];
        assert(expected_line(p.take(i),r));
        same_print(t,u,r.original,r.op,r.left,r.right,r.third,true);
        same_print(t,u,r.original,r.op,r.left,r.right,r.third,false);
        same_suffix(t,u,rs,p,i+1);
    }
}

pub open spec fn determined(src:Seq<u8>,t:Expected)->bool {
    &&& text::canonical_text(t)
    &&& exists |p:Seq<u64>,rs:Seq<Row>| #[trigger] whole(src,t,rs,p)
    &&& forall |q:Seq<u64>,ss:Seq<Row>| #[trigger] parsed(src,src.len() as int,q,ss)
        ==> whole(src,t,ss,q)
    &&& forall |q:Seq<u64>,ss:Seq<Row>,u:Expected|
        #[trigger] parsed(src,src.len() as int,q,ss) && #[trigger] text::canonical_text(u)
        ==> t.source.0@==omega64mm0_core::GENESIS@+suffix(u,ss,0)
}

proof fn determine(src:Seq<u8>,t:Expected,rs:Seq<Row>,p:Seq<u64>)
    requires text::canonical_text(t),whole(src,t,rs,p),
        t.rows.len()==t.labels.len()==2*rs.len(),t.names.len()==129,
    ensures determined(src,t),
{
    assert forall |q:Seq<u64>,ss:Seq<Row>| #[trigger] parsed(src,src.len() as int,q,ss)
        implies whole(src,t,ss,q) by {
        every_parse(src,t,rs,p,ss,q);
    }
    assert forall |q:Seq<u64>,ss:Seq<Row>,u:Expected|
        #[trigger] parsed(src,src.len() as int,q,ss) && #[trigger] text::canonical_text(u)
        implies t.source.0@==omega64mm0_core::GENESIS@+suffix(u,ss,0) by {
        text::same_genesis(t,u);
        assert(whole(src,t,ss,q));
        assert forall |j:int| 0<=j<ss.len() implies #[trigger] expected_line(q.take(j),ss[j]) by {
            assert(exactly(t,ss,j));
        }
        same_suffix(t,u,ss,q,0);
    }
}

pub proof fn unique_file(src:Seq<u8>,t:Expected,u:Expected)
    requires determined(src,t),determined(src,u),
    ensures t.source.0@==u.source.0@,
{
    let (p,rs)=choose |p:Seq<u64>,rs:Seq<Row>| #[trigger] whole(src,u,rs,p);
    assert(parsed(src,src.len() as int,p,rs));
    assert(t.source.0@==omega64mm0_core::GENESIS@+suffix(u,rs,0));
}

pub proof fn bind(src:Seq<u8>,t:Expected,rs:Seq<Row>,p:Seq<u64>)
    requires receive::represents(src,t,p,rs),rs.len()>0,t.bodies.len()==126,t.names.len()==129,
    ensures determined(src,t),
{
    assemble(src,t,rs,p);
    text::fixed_theorems(t);
    determine(src,t,rs,p);
}
}

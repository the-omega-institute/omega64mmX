#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[path="../../crates/omega64mmx-cli/src/joint.rs"] pub mod standard;
#[path="counts.rs"] pub mod tally;
use omega64mmx_core::{claims,arithmetic_source::same_row,arithmetic_question::Question};
#[path="hamilton.rs"] pub mod hj;
#[path="transition.rs"] pub mod lnequal1;
#[path="lanes.rs"] pub mod lanejoin;
#[path="product.rs"] pub mod prod;
#[path="division.rs"] pub mod div;
pub mod clock;
pub mod crt;
#[cfg(verus_keep_ghost)]
pub mod target;
use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;
use omega64mm0_core::{GENESIS,reference,file,text::{Expected,canonical_text,same_text}};
use omega64mmx_core::arithmetic_question::{GraphOp,Operand,unique_identity,operand_value};
use omega64mmx_core::arithmetic_source::{Row,parse,parsed,parsed_row,denotes,equal_row,admissible};
#[cfg(verus_keep_ghost)]
use omega64mm0_core::{columns as kernel,conversion::Definition};
#[cfg(verus_keep_ghost)]
use omega64mm0_core::columns::division::{self as dv,construct::entry};
#[cfg(verus_keep_ghost)]
use omega64mmx_core::arithmetic_question::matrix;
verus! {
pub const PREFIX: &[u8;16372] = include_bytes!("runtime.prefix");
pub open spec fn named(t:Expected,i:int,r:Row)->bool {
    &&& 0<=i && 2*i+1<t.labels@.len()
    &&& t.labels@[2*i].0@==r.name@+seq![95u8,119u8,105u8,116u8,110u8,101u8,115u8,115u8]
    &&& t.labels@[2*i+1].0@==r.name@+seq![95u8,115u8,111u8,117u8,110u8,100u8]
}

proof fn same_stem(r:Row,p:Seq<u64>,a:Seq<u8>,s:Row,q:Seq<u64>,b:Seq<u8>,tail:Seq<u8>)
    requires denotes(a,p,r),denotes(b,q,s),r.name@+tail==s.name@+tail,
    ensures r.x==s.x,r.y==s.y,r.z==s.z,r.original==s.original,p.len()==q.len(),
{
    assert((r.name@+tail).len()==r.name@.len()+tail.len());
    assert((s.name@+tail).len()==s.name@.len()+tail.len());
    assert((r.name@+tail).len()==(s.name@+tail).len());
    assert(r.name@.len()==s.name@.len());
    assert(ext_equal((r.name@+tail).take(r.name@.len() as int),r.name@));
    assert(ext_equal((s.name@+tail).take(s.name@.len() as int),s.name@));
    assert(ext_equal(r.name@,s.name@));
    unique_identity(p.len() as u64,q.len() as u64,r.original,s.original,r.x,r.y,r.z,s.x,s.y,s.z);
}

// Derive the disjoint labels needed by the kernel before assuming a
// canonical target or an accepted binary proof.
proof fn distinct_labels(src:Seq<u8>,t:Expected,p:Seq<u64>,rs:Seq<Row>)
    requires parsed(src,src.len() as int,p,rs),t.labels@.len()==2*rs.len(),
        forall |i:int| 0<=i<rs.len() ==> named(t,i,#[trigger] rs[i]),
    ensures omega64mm0_core::text::unique_names(t.labels@),
{
    let labels=t.labels@;
    let w=seq![95u8,119u8,105u8,116u8,110u8,101u8,115u8,115u8];
    let s=seq![95u8,115u8,111u8,117u8,110u8,100u8];
    assert forall |i:int,j:int| 0<=i<j<labels.len() implies
        #[trigger] labels[i].0@!=#[trigger] labels[j].0@ by {
        let a=rs[i/2];
        let b=rs[j/2];
        assert(named(t,i/2,a) && named(t,j/2,b));
        let x=if i%2==0 {w} else {s};
        let y=if j%2==0 {w} else {s};
        assert(labels[i].0@==a.name@+x && labels[j].0@==b.name@+y);
        if labels[i].0@==labels[j].0@ {
            if i%2!=j%2 {
                assert((a.name@+x).last()==x.last());
                assert((b.name@+y).last()==y.last());
                assert(w.last()!=s.last());
            } else {
                parsed_row(src,src.len() as int,p,rs,i/2);
                parsed_row(src,src.len() as int,p,rs,j/2);
                let l=choose |l:Seq<u8>| #[trigger] denotes(l,p.take(i/2),a);
                let r=choose |r:Seq<u8>| #[trigger] denotes(r,p.take(j/2),b);
                same_stem(a,p.take(i/2),l,b,p.take(j/2),r,x);
                assert(i/2==j/2);
            }
        }
    }
}

// These inputs exclude the claimed answer. Resolve references against
// earlier results and use the original operand tags in the declaration.
pub open spec fn row_inputs(r:Row,prior:Seq<u64>)->bool {
    &&& prior.len()<4096
    &&& omega64mmx_core::arithmetic_question::graph_value(r.original,r.x,r.y,r.z,prior)
        ==Some((r.op,r.left,r.right,r.third))
    &&& r.name@==omega64mmx_core::arithmetic_question::identity(prior.len() as u64,r.original,r.x,r.y,r.z)
}

#[cfg(verus_keep_ghost)]
pub fn prepare_row(t:Expected,r:&Row,Ghost(d):Ghost<Seq<Definition>>,
    Ghost(prior):Ghost<Seq<u64>>)->(bytes:kernel::RowBytes)
    requires canonical_text(t),t.bodies@.len()==126,kernel::fixed_library(t,d),row_inputs(*r,prior),
    ensures kernel::template_bytes(t,r.name@,bytes),omega64mm0_core::text::row_stem(r.name@),
        t.rows@.len()>0,
{
    proof {
        omega64mm0_core::text::fixed_theorems(t);
        omega64mmx_core::arithmetic_question::identity_spelling(prior.len() as u64,
            r.original,r.x,r.y,r.z);
    }
    kernel::row_reference(t,r.name.as_slice(),Ghost(d))
}

#[cfg(verus_keep_ghost)]
pub fn construct_logic(t:Expected,p:&Vec<usize>,r:&Row,
    Ghost(d):Ghost<Seq<Definition>>,Ghost(prior):Ghost<Seq<u64>>)->(src:Vec<u8>)
    requires canonical_text(t),t.bodies@.len()==126,kernel::fixed_library(t,d),
        reference::established(GENESIS@),omega64mm0_core::text::short_names(t),
        kernel::projections(d,p@),row_inputs(*r,prior),target::logic_domain(r.original),
    ensures ({
        let tag=target::logic_tag(r.original);
        let (h,a,b)=kernel::logic_inputs(tag,r.left,r.right);
        let refs=omega64mmx_core::arithmetic_question::mask(r.x,r.y,r.z) as u64;
        let answer=kernel::logic_value(h,a,b);
        let w=standard::ordinary::routed_word(r.original,r.left,r.right,answer);
        &&& operand_value(r.x,prior)==Some(r.left) && operand_value(r.y,prior)==Some(r.right)
        &&& r.z==Operand::Literal(0) && r.third==0
        &&& kernel::logic_slots(tag,refs,r.left,r.right,0)
        &&& (h,a,b)==(w.base,w.x,w.y)
        &&& kernel::logic_pack(d,h,a,b,0)==answer
        &&& answer==omega64mmx_core::arithmetic_question::computed(r.original,r.op,r.left,r.right,r.third)
        &&& kernel::sized_pair(src@)
        &&& exists |u:Expected,v:Expected| #[trigger] kernel::row_template(t,u,d,r.name@)
            && #[trigger] kernel::constructed(u,v,d,src@) && named(v,0,*r)
            && target::paired(v,*r,prior.len() as int)
            && kernel::logic_pair(v,0,h,a,b,answer)
            && (simple_logic(r.original) ==> kernel::logic_row(v,0,tag,refs,r.left,r.right,0,answer))
    }),
{
    let bytes=prepare_row(t,r,Ghost(d),Ghost(prior));
    let labels=[omega64mm0_core::reader::Cursor(bytes.witness.as_slice()),
        omega64mm0_core::reader::Cursor(bytes.sound.as_slice())];
    let rows=[t.rows[0],t.rows[0]];
    let u=kernel::open_row(t,&bytes,&labels,&rows,Ghost(d),Ghost(r.name@));
    let op=target::tag_for(&r.original);
    let ghost refs=omega64mmx_core::arithmetic_question::mask(r.x,r.y,r.z) as u64;
    proof {
        target::logic_route(u,d,*r,prior);
        assert(named(u,0,*r));
    }
    let src=kernel::logic_source(u,p,op,r.left,r.right,Ghost(d),Ghost(refs),Ghost(0u64));
    proof {
        let (h,a,b)=kernel::logic_inputs(op,r.left,r.right);
        let answer=kernel::logic_value(h,a,b);
        let v=choose |v:Expected| #[trigger] kernel::constructed(u,v,d,src@) && (
            if kernel::boards::supported(op) {kernel::boards::pair(v,0,op,refs,r.left,r.right,0,answer)}
            else if op==21 || 25<=op<=27 {kernel::logic_row(v,0,op,refs,r.left,r.right,0,answer)}
            else {kernel::boards::address_pair(v,0,op,refs,r.left,r.right,0,answer)});
        assert(named(v,0,*r));
        assert(kernel::logic_pair(v,0,h,a,b,answer));
        target::column_bytes(v,*r,prior);
    }
    src
}

pub open spec fn additive_tag(op:GraphOp)->u64 {
    match op {GraphOp::Plus=>22u64,GraphOp::Minus=>24u64,_=>32u64}
}

#[cfg(verus_keep_ghost)]
pub fn construct_additive(t:Expected,p:&Vec<usize>,r:&Row,
    Ghost(d):Ghost<Seq<Definition>>,Ghost(prior):Ghost<Seq<u64>>)->(src:Vec<u8>)
    requires canonical_text(t),t.bodies@.len()==126,kernel::fixed_library(t,d),
        reference::established(GENESIS@),omega64mm0_core::text::short_names(t),
        kernel::projections(d,p@),row_inputs(*r,prior),standard::ordinary::additive(r.original),
    ensures ({
        let tag=additive_tag(r.original);
        let x=if tag==32 {r.right} else {r.left};
        let y=if tag==32 {0u64} else {r.right};
        let refs=omega64mmx_core::arithmetic_question::mask(r.x,r.y,r.z) as u64;
        let w=kernel::canonical(r.left,r.right,tag!=22);
        &&& operand_value(r.x,prior)==Some(x) && operand_value(r.y,prior)==Some(y)
        &&& r.z==Operand::Literal(0) && r.third==0
        &&& (tag==32 ==> r.left==0 && r.y==Operand::Literal(0))
        &&& kernel::result(w) && w==standard::ordinary::additive_word(*r)
        &&& w.value==omega64mmx_core::arithmetic_question::computed(r.original,r.op,r.left,r.right,r.third)
        &&& kernel::sized_pair(src@)
        &&& exists |u:Expected,v:Expected| #[trigger] kernel::row_template(t,u,d,r.name@)
            && #[trigger] kernel::constructed(u,v,d,src@) && named(v,0,*r)
            && target::paired(v,*r,prior.len() as int)
            && kernel::arithmetic_pair(v,0,tag,refs,x,y,0,w,w.value)
    }),
{
    let bytes=prepare_row(t,r,Ghost(d),Ghost(prior));
    let labels=[omega64mm0_core::reader::Cursor(bytes.witness.as_slice()),
        omega64mm0_core::reader::Cursor(bytes.sound.as_slice())];
    let rows=[t.rows[0],t.rows[0]];
    let u=kernel::open_row(t,&bytes,&labels,&rows,Ghost(d),Ghost(r.name@));
    let op=match r.original {
        GraphOp::Plus=>22u64,GraphOp::Minus=>24u64,_=>32u64,
    };
    // Negation has one source operand but is proved as subtraction from zero.
    let x=if op==32 {r.right} else {r.left};
    let y=if op==32 {0u64} else {r.right};
    let ghost refs=omega64mmx_core::arithmetic_question::mask(r.x,r.y,r.z) as u64;
    proof {
        assert(r.z==Operand::Literal(0) && refs<4);
        assert(op==32 ==> r.left==0 && r.y==Operand::Literal(0) && refs<2);
        assert(kernel::direct_slots(op,refs,y,0));
        assert(named(u,0,*r));
    }
    let src=kernel::arithmetic_source(u,p,op,x,y,Ghost(d),Ghost(refs),Ghost(0u64));
    proof {
        let w=kernel::canonical(r.left,r.right,op!=22);
        assert(kernel::result(w));
        let v=choose |v:Expected| #[trigger] kernel::constructed(u,v,d,src@)
            && kernel::arithmetic_pair(v,0,op,refs,x,y,0,w,w.value);
        assert(named(v,0,*r));
        target::column_bytes(v,*r,prior);
    }
    src
}

#[cfg(verus_keep_ghost)]
pub fn construct_table(t:Expected,p:&Vec<usize>,r:&Row,
    ids:&[usize;64],used:&[bool;20],Ghost(req):Ghost<dv::Request>,Ghost(s):Ghost<Seq<int>>,
    Ghost(d):Ghost<Seq<Definition>>,Ghost(prior):Ghost<Seq<u64>>)->(src:Vec<u8>)
    requires canonical_text(t),t.bodies@.len()==126,kernel::fixed_library(t,d),
        reference::established(GENESIS@),omega64mm0_core::text::short_names(t),
        kernel::projections(d,p@),row_inputs(*r,prior),target::tabulated(r.original),
        target::choices(d,*r,req,s,*ids,*used),
    ensures kernel::sized_pair(src@),
        target::path(r.original,r.op,r.left,r.right,r.third),
        exists |u:Expected,v:Expected| #[trigger] kernel::row_template(t,u,d,r.name@)
            && #[trigger] kernel::constructed(u,v,d,src@) && named(v,0,*r)
            && target::paired(v,*r,prior.len() as int),
{
    let bytes=prepare_row(t,r,Ghost(d),Ghost(prior));
    let labels=[omega64mm0_core::reader::Cursor(bytes.witness.as_slice()),
        omega64mm0_core::reader::Cursor(bytes.sound.as_slice())];
    let rows=[t.rows[0],t.rows[0]];
    let u=kernel::open_row(t,&bytes,&labels,&rows,Ghost(d),Ghost(r.name@));
    proof {target::resolve(r.original,r.x,r.y,r.z,prior,r.op,r.left,r.right,r.third);}
    let src=dv::table_source(u,p,ids,used,Ghost(d),Ghost(req),Ghost(s));
    proof {
        let v=choose |v:Expected| #[trigger] kernel::constructed(u,v,d,src@)
            && dv::construct::row_matches(v,0,req,s);
        assert(named(v,0,*r));
        assert(target::paired(v,*r,prior.len() as int));
    }
    src
}

#[cfg(verus_keep_ghost)]
pub fn construct_product(t:Expected,p:&Vec<usize>,r:&Row,
    ids:&[usize;64],used:&[bool;16],Ghost(d):Ghost<Seq<Definition>>,Ghost(prior):Ghost<Seq<u64>>)->(src:Vec<u8>)
    requires canonical_text(t),t.bodies@.len()==126,kernel::fixed_library(t,d),
        reference::established(GENESIS@),omega64mm0_core::text::short_names(t),
        kernel::projections(d,p@),row_inputs(*r,prior),r.original==GraphOp::Times,
        kernel::inline_product::routed(kernel::inline_product::replay(d,r.left,r.right),*ids,*used),
    ensures kernel::sized_pair(src@),
        target::path(r.original,r.op,r.left,r.right,r.third),
        exists |u:Expected,v:Expected| #[trigger] kernel::row_template(t,u,d,r.name@)
            && #[trigger] kernel::constructed(u,v,d,src@) && named(v,0,*r)
            && target::paired(v,*r,prior.len() as int),
{
    let bytes=prepare_row(t,r,Ghost(d),Ghost(prior));
    let labels=[omega64mm0_core::reader::Cursor(bytes.witness.as_slice()),
        omega64mm0_core::reader::Cursor(bytes.sound.as_slice())];
    let rows=[t.rows[0],t.rows[0]];
    let u=kernel::open_row(t,&bytes,&labels,&rows,Ghost(d),Ghost(r.name@));
    proof {kernel::inline_product::construct_path(r.left,r.right);}
    let ghost refs=omega64mmx_core::arithmetic_question::mask(r.x,r.y,r.z) as u64;
    let src=kernel::inline_product::product_source(u,p,ids,used,Ghost(d),Ghost(refs),
        Ghost(r.left),Ghost(r.right),Ghost(r.third));
    proof {
        let w=kernel::inline_product::replay(d,r.left,r.right);
        let v=choose |v:Expected| #[trigger] kernel::constructed(u,v,d,src@)
            && kernel::inline_product::bodies(v,0,r.left,r.right)
            && kernel::inline_product::pair(v,0,kernel::inline_product::replay_table(d,w),w,w.value);
        assert(named(v,0,*r));
        assert(target::paired(v,*r,prior.len() as int));
    }
    src
}

// The original names belong to the reference passed to each constructor.
// The assembled view copies the resulting statements, in order.
pub open spec fn copied(u:Expected,i:int,original:Expected,part:Expected,
    d:Seq<Definition>,b:Seq<u8>,r:Row)->bool {
    &&& named(original,0,r)
    &&& omega64mm0_core::pairing(original.labels@)==Some(None)
    &&& kernel::constructed(original,part,d,b)
    &&& (kernel::sized_reference(original) ==> kernel::sized_pair(b))
    &&& u.rows@[2*i].0@==part.rows@[0].0@ && u.rows@[2*i+1].0@==part.rows@[1].0@
    &&& u.labels@[2*i].0@==part.labels@[0].0@ && u.labels@[2*i+1].0@==part.labels@[1].0@
}

proof fn copied_row(src:Seq<u8>,p:Seq<u64>,rs:Seq<Row>,u:Expected,i:int,
    original:Expected,part:Expected,d:Seq<Definition>,b:Seq<u8>)
    requires parsed(src,src.len() as int,p,rs),0<=i<rs.len(),
        u.rows@.len()==u.labels@.len()==2*rs.len(),reference::established(GENESIS@),
        d.len()==126,copied(u,i,original,part,d,b,rs[i]),
    ensures named(u,i,rs[i]),omega64mm0_core::text::at_pair(u,part,i),
        kernel::fixed_library(part,d),omega64mm0_core::pairing(part.labels@)==Some(None),
        part.source.0@==b,kernel::sized_pair(b),
{
    parsed_row(src,src.len() as int,p,rs,i);
    let r=rs[i];
    let line=choose |line:Seq<u8>| #[trigger] denotes(line,p.take(i),r);
    omega64mmx_core::arithmetic_question::identity_bound(i as u64,r.original,r.x,r.y,r.z);
    assert(r.name@.len()<=78);
    assert(kernel::sized_reference(original));
    assert(part.bodies@.len()==d.len());
}

pub proof fn assemble_rows(src:Seq<u8>,p:Seq<u64>,rs:Seq<Row>,t:Expected,u:Expected,
    d:Seq<Definition>,original:Seq<Expected>,parts:Seq<Expected>,rows:Seq<Seq<u8>>)
    requires parsed(src,src.len() as int,p,rs),0<rs.len()==parts.len()==rows.len(),
        reference::established(GENESIS@),original.len()==parts.len(),
        canonical_text(t),kernel::fixed_library(t,d),t.bodies@.len()==126,
        u.names@==t.names@,u.bodies@==t.bodies@,u.hyp.0@==t.hyp.0@,
        u.rows@.len()==u.labels@.len()==2*rs.len(),u.source.0@==kernel::join_rows(rows),
        forall |i:int| 0<=i<rs.len() ==> copied(u,i,original[i],#[trigger] parts[i],d,rows[i],rs[i]),
    ensures canonical_text(u),kernel::fixed_library(u,d),file::expanded(u),
        omega64mm0_core::pairing(u.labels@)==Some(None),u.source.0@.len()<=16777216,
        u.source.0@==GENESIS@+omega64mm0_core::text::theorems(u,0),
        forall |i:int| 0<=i<rs.len() ==> named(u,i,#[trigger] rs[i]),
{
    assert(d.len()==t.bodies@.len());
    assert forall |i:int| 0<=i<parts.len() implies
        omega64mm0_core::text::at_pair(u,#[trigger] parts[i],i) && named(u,i,rs[i])
        && kernel::fixed_library(parts[i],d) && omega64mm0_core::pairing(parts[i].labels@)==Some(None)
        && parts[i].source.0@==rows[i] && kernel::sized_pair(rows[i]) by {
        copied_row(src,p,rs,u,i,original[i],parts[i],d,rows[i]);
    }
    assert forall |i:int| 0<=i<rs.len() implies named(u,i,#[trigger] rs[i]) by {
        assert(omega64mm0_core::text::at_pair(u,parts[i],i));
    }
    distinct_labels(src,u,p,rs);
    kernel::assemble(t,u,d,parts,rows);
}

pub proof fn no_rewire(t:Expected,u:Expected,i:int,r:Row,p:Seq<u64>,a:Seq<u8>,
    s:Row,q:Seq<u64>,b:Seq<u8>)
    requires canonical_text(t),canonical_text(u),t.source.0@==u.source.0@,
        denotes(a,p,r),denotes(b,q,s),named(t,i,r),named(u,i,s),
    ensures r.x==s.x,r.y==s.y,r.z==s.z,r.original==s.original,p.len()==q.len(),
{
    same_text(t,u);
    assert(t.labels@[2*i].0@==u.labels@[2*i].0@);
    let tail=seq![95u8,119u8,105u8,116u8,110u8,101u8,115u8,115u8];
    same_stem(r,p,a,s,q,b,tail);
}

fn compare(label:&[u8],name:&[u8],tail:&[u8])->(b:bool)
    ensures b <==> label@==name@+tail@,
{
    if name.len()>label.len() {return false;}
    let n=name.len();
    let p=&label[..n];
    let q=&label[n..];
    let b=omega64mmx_core::mismatch(p,name).is_none()
        && omega64mmx_core::mismatch(q,tail).is_none();
    proof {
        assert(ext_equal(p@+q@,label@));
        if b {
            assert(ext_equal(p@,name@));
            assert(ext_equal(q@,tail@));
        }
        if label@==name@+tail@ {
            assert(ext_equal(p@,name@));
            assert(ext_equal(q@,tail@));
        }
    }
    b
}

pub open spec fn proved(t:Expected,p:Seq<u64>,rs:Seq<Row>,i:int)->bool {
    let r=rs[i];
    &&& named(t,i,r)
    &&& r.result==p[i]
    &&& match r.original {
        GraphOp::Count|GraphOp::Eyes|GraphOp::Shell=>exists |b:hj::Input| #[trigger] tally::ok_row(t,i,r,p.take(i),&b),
        GraphOp::Dot|GraphOp::Spin|GraphOp::Mulq=>exists |b:hj::Input| #[trigger] hj::ok_row(t,i,r,p.take(i),&b),
        GraphOp::Times=>exists |b:prod::Input| #[trigger] prod::ok_row(t,i,r,p.take(i),&b),
        GraphOp::Div|GraphOp::Mod|GraphOp::Quot|GraphOp::Rem=>exists |b:div::Input| #[trigger] div::ok_row(t,i,r,p.take(i),&b),
        GraphOp::Step|GraphOp::Hit=>exists |b:lanejoin::Input| #[trigger] lanejoin::ok_row(t,i,r,p.take(i),&b),
        GraphOp::Crt=>exists |b:crt::Input| #[trigger] crt::ok_row(t,i,r,p.take(i),&b),
        GraphOp::Tick=>clock::decoded(t,i,r,p.take(i)),
        _=>standard::ordinary::ordinary(t,i,r),
    }
}
// The same target can come from different spellings of a program.
// Its theorem names must still identify exactly one ordered graph.
pub open spec fn represents(src:Seq<u8>,t:Expected,p:Seq<u64>,rs:Seq<Row>)->bool {
    &&& canonical_text(t)
    &&& parsed(src,src.len() as int,p,rs)
    &&& 2*rs.len()==t.rows@.len()
    &&& forall |i:int| 0<=i<rs.len() ==> #[trigger] proved(t,p,rs,i)
}

// Charge each byte twice for the two nibbles in mm0-c. Discount only a
// prefix present in both labels, even if earlier rows share more bytes.
pub open spec fn pair_slots(w:Seq<u8>,s:Seq<u8>)->int {
    let n=w.len()-8;
    let reused=if 0<=n<=s.len() && w.take(n)==s.take(n) { n } else { 0 };
    2*(w.len()+s.len()-reused)
}

// The theorem trie starts with a sentinel and a root.
pub open spec fn label_slots(t:Expected,n:nat)->int
    recommends 2*n<=t.labels@.len(),
    decreases n,
{
    if n==0 { 2 } else {
        label_slots(t,(n-1) as nat)+pair_slots(t.labels@[2*n-2].0@,t.labels@[2*n-1].0@)
    }
}

proof fn label_budget(src:Seq<u8>,t:Expected,p:Seq<u64>,rs:Seq<Row>,n:nat)
    requires represents(src,t,p,rs),n<=rs.len(),2*n<=t.labels@.len(),
    ensures label_slots(t,n)<=2+184*n,
    decreases n,
{
    if n>0 {
        let i=n-1;
        label_budget(src,t,p,rs,i as nat);
        parsed_row(src,src.len() as int,p,rs,i);
        let r=rs[i];
        let s=choose |s:Seq<u8>| #[trigger] denotes(s,p.take(i),r);
        omega64mmx_core::arithmetic_question::identity_bound(
            p.take(i).len() as u64,r.original,r.x,r.y,r.z);
        assert(proved(t,p,rs,i));
        assert(r.name@.len()<=78);
        let w=t.labels@[2*i].0@;
        let s=t.labels@[2*i+1].0@;
        let k=r.name@.len() as int;
        assert(ext_equal(w.take(k),r.name@));
        assert(ext_equal(s.take(k),r.name@));
        assert(pair_slots(w,s)<=184);
    }
}

// The witness reads the sum of the last word. Every earlier word
// selects its own add/sub entry in the shared sound table.
pub open spec fn expanded_words(t:Expected,d:Seq<Definition>,i:int,w:Seq<kernel::Word>,
    s:Seq<int>,z:u64)->bool {
    let last=w[w.len()-1];
    &&& file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1)
    &&& w.len()>0 && last.value==z
    &&& div::expanded_slots(t,d,s)
    &&& forall |k:int| 0<=k<w.len() ==> kernel::result(#[trigger] w[k]) && dv::uses(w[k],s)
        && (forall |b:int| 0<=b<64 ==> #[trigger] kernel::encoded(w[k],b))
    &&& forall |b:int| 0<=b<64 ==>
        #[trigger] kernel::head(d,89+kernel::inputs(last,b))==Some(kernel::digit(z as int,b) as usize)
        && file::definition_at(t,d,86+kernel::inputs(last,b))
}

proof fn read_words(t:Expected,m:Seq<u8>,d:Seq<Definition>,i:int,w:Seq<kernel::Word>,
    s:Seq<int>,z:u64)
    requires file::accepted(m,t),kernel::fixed_library(t,d),0<=i,2*i+1<t.rows.len(),
        w.len()>0,w[w.len()-1].value==z,dv::shape(s),
        forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 ==> s[j]==entry(j),
        forall |k:int| 0<=k<w.len() ==> kernel::result(#[trigger] w[k]) && dv::uses(w[k],s),
    ensures expanded_words(t,d,i,w,s,z),
{
    assert(file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1));
    div::expand_slots(t,d,s);
    assert forall |k:int| 0<=k<w.len() implies kernel::result(#[trigger] w[k]) && dv::uses(w[k],s)
        && (forall |b:int| 0<=b<64 ==> #[trigger] kernel::encoded(w[k],b)) by {
        let a=w[k];
        assert(dv::uses(a,s));
        assert forall |b:int| 0<=b<64 implies #[trigger] kernel::encoded(a,b) by {
            let j=dv::index(a,b);
            assert(0<=a.flags[b]<2 && 0<=a.flags[b+1]<2);
            assert(0<=j<16 && j%8==kernel::inputs(a,b) && (j>=8)==a.sub);
            assert(s[j]==kernel::outputs(a,b));
            assert(s[j]==entry(j));
        }
    }
    let last=w[w.len()-1];
    assert(kernel::result(last));
    assert forall |b:int| 0<=b<64 implies
        #[trigger] kernel::head(d,89+kernel::inputs(last,b))==Some(kernel::digit(z as int,b) as usize)
        && file::definition_at(t,d,86+kernel::inputs(last,b)) by {
        assert(kernel::encoded(last,b));
        assert(file::definition_at(t,d,86+kernel::inputs(last,b)));
    }
}

pub proof fn crt_row(src:Seq<u8>,t:Expected,m:Seq<u8>,d:Seq<Definition>,
    p:Seq<u64>,rs:Seq<Row>,i:int)
    requires represents(src,t,p,rs),0<=i<rs.len(),rs[i].original==GraphOp::Crt,
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        file::accepted(m,t),kernel::fixed_library(t,d),
    ensures ({
        let r=rs[i];
        &&& named(t,i,r) && r.result==p[i]
        &&& exists |b:crt::Input| #[trigger] crt::ok_row(t,i,r,p.take(i),&b)
            && expanded_words(t,d,i,crt::path(&b),crt::slots(&b),r.result)
    }),
{
    let r=rs[i];
    assert(proved(t,p,rs,i));
    let b=choose |b:crt::Input| #[trigger] crt::ok_row(t,i,r,p.take(i),&b);
    let w=crt::path(&b);
    let s=crt::slots(&b);
    dv::from_crt(t.source.0@,m,t.rows.len(),t,i,s,w,r.left,r.right,r.third,r.result);
    assert forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 implies s[j]==entry(j) by {
        assert(s[j]==dv::construct::word_table(w)[j]);
    }
    read_words(t,m,d,i,w,s,r.result);
}

pub proof fn hamilton_row(src:Seq<u8>,t:Expected,m:Seq<u8>,d:Seq<Definition>,
    p:Seq<u64>,rs:Seq<Row>,i:int)
    requires represents(src,t,p,rs),0<=i<rs.len(),
        rs[i].original==GraphOp::Dot || rs[i].original==GraphOp::Spin || rs[i].original==GraphOp::Mulq,
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        file::accepted(m,t),kernel::fixed_library(t,d),
    ensures ({
        let r=rs[i];
        &&& named(t,i,r) && r.result==p[i]
        &&& exists |b:hj::Input| #[trigger] hj::ok_row(t,i,r,p.take(i),&b)
            && expanded_words(t,d,i,hj::path(&b,r.left,r.right,r.third).words,hj::slots(&b),r.result)
    }),
{
    let r=rs[i];
    assert(proved(t,p,rs,i));
    let b=choose |b:hj::Input| #[trigger] hj::ok_row(t,i,r,p.take(i),&b);
    let v=hj::path(&b,r.left,r.right,r.third);
    let s=hj::slots(&b);
    dv::hamilton::from_pair(t.source.0@,m,t.rows.len(),t,i,s,v,r.result);
    assert forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 implies s[j]==entry(j) by {
        assert(s[j]==dv::construct::word_table(v.words)[j]);
    }
    read_words(t,m,d,i,v.words,s,r.result);
}

pub proof fn lanes_row(src:Seq<u8>,t:Expected,m:Seq<u8>,d:Seq<Definition>,
    p:Seq<u64>,rs:Seq<Row>,i:int)
    requires represents(src,t,p,rs),0<=i<rs.len(),
        rs[i].original==GraphOp::Step || rs[i].original==GraphOp::Hit,
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        file::accepted(m,t),kernel::fixed_library(t,d),
    ensures ({
        let r=rs[i];
        &&& named(t,i,r) && r.result==p[i]
        &&& exists |b:lanejoin::Input| #[trigger] lanejoin::ok_row(t,i,r,p.take(i),&b)
            && ({
                let v=lanejoin::path(&b,r.left,r.right,r.third);
                &&& expanded_words(t,d,i,v.words,lanejoin::slots(&b),r.result)
                &&& forall |j:int| 0<=j<6 ==> #[trigger] kernel::head(d,
                    tally::sound_id(dv::lanes::flag_slot(v,j)))==Some(v.miss[j+1] as usize)
            })
    }),
{
    let r=rs[i];
    assert(proved(t,p,rs,i));
    let b=choose |b:lanejoin::Input| #[trigger] lanejoin::ok_row(t,i,r,p.take(i),&b);
    let v=lanejoin::path(&b,r.left,r.right,r.third);
    let s=lanejoin::slots(&b);
    dv::lanes::from_pair(t.source.0@,m,t.rows.len(),t,i,s,v,r.result);
    assert forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 implies s[j]==entry(j) by {
        assert(s[j]==dv::lanes::table(v)[j]);
    }
    read_words(t,m,d,i,v.words,s,r.result);
    assert forall |j:int| 0<=j<6 implies #[trigger] kernel::head(d,
        tally::sound_id(dv::lanes::flag_slot(v,j)))==Some(v.miss[j+1] as usize) by {
        assert(dv::lanes::stage(v,s,j));
        assert(dv::uses(v.words[5+4*j],s));
        assert(0<=v.words[5+4*j].flags[64]<2);
        assert(0<=v.miss[j]<2 && 0<=v.miss[j+1]<2);
        assert(16<=dv::lanes::flag_slot(v,j)<20);
    }
}

pub proof fn count_row(src:Seq<u8>,t:Expected,m:Seq<u8>,d:Seq<Definition>,
    p:Seq<u64>,rs:Seq<Row>,i:int)
    requires represents(src,t,p,rs),0<=i<rs.len(),
        omega64mmx_core::arithmetic_question::count_op(rs[i].original),
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        file::accepted(m,t),kernel::fixed_library(t,d),
    ensures ({
        let r=rs[i];
        &&& named(t,i,r) && r.result==p[i]
        &&& r.y==Operand::Literal(0) && r.z==Operand::Literal(0)
        &&& operand_value(r.x,p.take(i))==Some(r.left)
        &&& exists |b:hj::Input| #[trigger] tally::ok_row(t,i,r,p.take(i),&b)
            && tally::expanded_count(t,d,i,tally::path(&b,r.left),hj::slots(&b),r.result)
    }),
{
    let r=rs[i];
    assert(proved(t,p,rs,i));
    let b=choose |b:hj::Input| #[trigger] tally::ok_row(t,i,r,p.take(i),&b);
    tally::count_from_checked(t,m,d,i,tally::path(&b,r.left),hj::slots(&b),b.value);
}

pub open spec fn division_row(t:Expected,d:Seq<Definition>,p:Seq<u64>,rs:Seq<Row>,i:int)->bool {
    let r=rs[i];
    &&& named(t,i,r) && r.result==p[i]
    &&& r.z==Operand::Literal(0)
    &&& operand_value(r.x,p.take(i))==Some(r.left) && operand_value(r.y,p.take(i))==Some(r.right)
    &&& exists |b:div::Input| #[trigger] div::ok_row(t,i,r,p.take(i),&b)
        && div::expanded_division(t,d,i,div::path(&b,r.left,r.right),div::slots(&b),r.result)
}

pub proof fn division_from_source(src:Seq<u8>,t:Expected,m:Seq<u8>,d:Seq<Definition>,
    p:Seq<u64>,rs:Seq<Row>,i:int)
    requires represents(src,t,p,rs),0<=i<rs.len(),
        omega64mmx_core::arithmetic_question::division_op(rs[i].original),
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        kernel::fixed_library(t,d),
    ensures division_row(t,d,p,rs,i),
{
    let r=rs[i];
    assert(proved(t,p,rs,i));
    let b=choose |b:div::Input| #[trigger] div::ok_row(t,i,r,p.take(i),&b);
    div::division_from_checked(t,m,d,i,div::path(&b,r.left,r.right),div::slots(&b),b.value);
}

pub open spec fn tick_row(t:Expected,d:Seq<Definition>,p:Seq<u64>,rs:Seq<Row>,i:int)->bool {
    let r=rs[i];
    &&& named(t,i,r) && r.result==p[i]
    &&& r.z==Operand::Literal(0)
    &&& operand_value(r.x,p.take(i))==Some(r.left) && operand_value(r.y,p.take(i))==Some(r.right)
    &&& exists |b:clock::Input| #[trigger] clock::ok_row(t,i,r,p.take(i),&b)
        && clock::expanded_clock(t,d,i,clock::path(&b,r.left,r.right),clock::slots(&b),r.result)
}

pub proof fn tick_from_source(src:Seq<u8>,t:Expected,m:Seq<u8>,d:Seq<Definition>,
    p:Seq<u64>,rs:Seq<Row>,i:int)
    requires represents(src,t,p,rs),0<=i<rs.len(),rs[i].original==GraphOp::Tick,
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        kernel::fixed_library(t,d),
    ensures tick_row(t,d,p,rs,i),
{
    let r=rs[i];
    assert(proved(t,p,rs,i));
    let b=choose |b:clock::Input| #[trigger] clock::ok_row(t,i,r,p.take(i),&b);
    clock::clock_from_checked(t,m,d,i,clock::path(&b,r.left,r.right),clock::slots(&b),b.value);
}

pub proof fn routed_row(src:Seq<u8>,t:Expected,m:Seq<u8>,d:Seq<Definition>,
    p:Seq<u64>,rs:Seq<Row>,i:int)
    requires represents(src,t,p,rs),0<=i<rs.len(),standard::ordinary::routed_op(rs[i].original),
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        file::accepted(m,t),kernel::fixed_library(t,d),
    ensures ({
        let r=rs[i];
        &&& named(t,i,r) && r.result==p[i]
        &&& standard::ordinary::routed_domain(r.original,r.left,r.right)
        &&& operand_value(r.x,p.take(i))==Some(r.left)
        &&& operand_value(r.y,p.take(i))==Some(r.right)
        &&& r.z==Operand::Literal(0)
        &&& r.original==GraphOp::No11 ==> r.x==Operand::Literal(0) && r.y==Operand::Literal(0)
        &&& (r.original==GraphOp::Conj || r.original==GraphOp::Shadow) ==> r.y==Operand::Literal(0)
        &&& standard::ordinary::routed_pair(t,d,i,r.original,r.left,r.right,r.result)
    }),
{
    parsed_row(src,src.len() as int,p,rs,i);
    let r=rs[i];
    let line=choose |line:Seq<u8>| #[trigger] denotes(line,p.take(i),r);
    assert(standard::ordinary::routed_domain(r.original,r.left,r.right));
    assert(proved(t,p,rs,i));
    standard::ordinary::derive_routed(t,m,d,i,r,p.take(i));
}

// Apply this to any matrix row and the one expanded library returned for
// the whole file. The raw operand remains available even for masked bits.
pub proof fn matrix_row(src:Seq<u8>,t:Expected,m:Seq<u8>,d:Seq<Definition>,
    p:Seq<u64>,rs:Seq<Row>,i:int)
    requires represents(src,t,p,rs),0<=i<rs.len(),matrix(rs[i].original),
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        file::accepted(m,t),kernel::fixed_library(t,d),
    ensures ({
        let r=rs[i];
        &&& named(t,i,r) && r.result==p[i]
        &&& r.y==Operand::Literal(0) && r.z==Operand::Literal(0)
        &&& operand_value(r.x,p.take(i))==Some(r.left)
        &&& match r.x {
            Operand::Literal(x)=>r.left==x,
            Operand::Prior(k)=>k<i && r.left==p[k as int],
        }
        &&& standard::ordinary::matrix_pair(t,d,i,r)
    }),
{
    parsed_row(src,src.len() as int,p,rs,i);
    let r=rs[i];
    let line=choose |line:Seq<u8>| #[trigger] denotes(line,p.take(i),r);
    assert(omega64mmx_core::arithmetic_source::form(line,r.original,r.x,r.y,r.z));
    if let Operand::Prior(k)=r.x {
        assert(p.take(i)[k as int]==p[k as int]);
    }
    assert(proved(t,p,rs,i));
    standard::ordinary::derive_matrix(t,m,d,i,r);
}

// Preserve both source tags. Neg resolves its first source slot to the
// right operand of subtraction, with literal zero on the left.
pub open spec fn additive_row(t:Expected,d:Seq<Definition>,p:Seq<u64>,rs:Seq<Row>,i:int)->bool {
    let r=rs[i];
    let v=operand_value(r.x,p.take(i));
    &&& named(t,i,r) && r.result==p[i] && r.z==Operand::Literal(0)
    &&& if r.original==GraphOp::Neg {
        r.left==0 && v==Some(r.right) && r.y==Operand::Literal(0)
    } else {
        v==Some(r.left) && operand_value(r.y,p.take(i))==Some(r.right)
    }
    &&& standard::ordinary::additive_pair(t,d,i,r)
}

pub proof fn additive_from_source(src:Seq<u8>,t:Expected,m:Seq<u8>,d:Seq<Definition>,
    p:Seq<u64>,rs:Seq<Row>,i:int)
    requires represents(src,t,p,rs),0<=i<rs.len(),standard::ordinary::additive(rs[i].original),
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        kernel::fixed_library(t,d),
    ensures additive_row(t,d,p,rs,i),
{
    parsed_row(src,src.len() as int,p,rs,i);
    let r=rs[i];
    let line=choose |line:Seq<u8>| #[trigger] denotes(line,p.take(i),r);
    assert(proved(t,p,rs,i));
    standard::ordinary::derive_additive(t,m,d,i,r,p.take(i));
}

pub open spec fn times_row(t:Expected,d:Seq<Definition>,p:Seq<u64>,rs:Seq<Row>,i:int)->bool {
    let r=rs[i];
    &&& named(t,i,r) && r.result==p[i] && r.z==Operand::Literal(0)
    &&& operand_value(r.x,p.take(i))==Some(r.left) && operand_value(r.y,p.take(i))==Some(r.right)
    &&& exists |b:prod::Input| #[trigger] prod::ok_row(t,i,r,p.take(i),&b)
        && prod::expanded_product(t,d,i,prod::path(&b,r.left,r.right),prod::slots(&b),r.result)
}

pub proof fn times_from_source(src:Seq<u8>,t:Expected,m:Seq<u8>,d:Seq<Definition>,
    p:Seq<u64>,rs:Seq<Row>,i:int)
    requires represents(src,t,p,rs),0<=i<rs.len(),rs[i].original==GraphOp::Times,
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        kernel::fixed_library(t,d),
    ensures times_row(t,d,p,rs,i),
{
    let r=rs[i];
    assert(proved(t,p,rs,i));
    let b=choose |b:prod::Input| #[trigger] prod::ok_row(t,i,r,p.take(i),&b);
    prod::product_from_checked(t,m,d,i,prod::path(&b,r.left,r.right),prod::slots(&b),b.value);
}

// All rows of the parsed graph use one definition sequence. An added
// opcode must supply its evidence in both exhaustive matches.
pub open spec fn expanded_row(t:Expected,d:Seq<Definition>,rs:Seq<Row>,p:Seq<u64>,i:int)->bool {
    let r=rs[i];
    &&& named(t,i,r) && r.result==p[i]
    &&& file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1)
    &&& match r.original {
        GraphOp::Crt => exists |b:crt::Input| #[trigger] crt::ok_row(t,i,r,p.take(i),&b)
            && expanded_words(t,d,i,crt::path(&b),crt::slots(&b),r.result)
            && crt::path(&b).len()==14 && r.result<60,
        GraphOp::Dot|GraphOp::Spin|GraphOp::Mulq => exists |b:hj::Input| #[trigger] hj::ok_row(t,i,r,p.take(i),&b)
            && expanded_words(t,d,i,hj::path(&b,r.left,r.right,r.third).words,hj::slots(&b),r.result)
            && hj::path(&b,r.left,r.right,r.third).words.len()==132,
        GraphOp::Step|GraphOp::Hit => exists |b:lanejoin::Input| #[trigger] lanejoin::ok_row(t,i,r,p.take(i),&b)
            && ({
                let v=lanejoin::path(&b,r.left,r.right,r.third);
                &&& expanded_words(t,d,i,v.words,lanejoin::slots(&b),r.result)
                &&& v.words.len()==if v.miss[6]==1 {27int} else {39int}
                &&& forall |j:int| 0<=j<6 ==> #[trigger] kernel::head(d,
                    tally::sound_id(dv::lanes::flag_slot(v,j)))==Some(v.miss[j+1] as usize)
            }),
        GraphOp::Plus|GraphOp::Minus|GraphOp::Neg=>additive_row(t,d,p,rs,i),
        GraphOp::Tick => tick_row(t,d,p,rs,i),
        GraphOp::Div|GraphOp::Mod|GraphOp::Quot|GraphOp::Rem=>division_row(t,d,p,rs,i),
        GraphOp::Count|GraphOp::Shell|GraphOp::Eyes=>exists |b:hj::Input|
            #[trigger] tally::ok_row(t,i,r,p.take(i),&b)
            && tally::expanded_count(t,d,i,tally::path(&b,r.left),hj::slots(&b),r.result),
        GraphOp::Pinch|GraphOp::Coherence|GraphOp::Transpose=>standard::ordinary::matrix_pair(t,d,i,r),
        GraphOp::Shl|GraphOp::Shr|GraphOp::No11|GraphOp::Plane|GraphOp::Meet|GraphOp::And|
        GraphOp::Or|GraphOp::Xor|GraphOp::Cell|GraphOp::Zoom|GraphOp::Shadow|GraphOp::Conj=>
            standard::ordinary::routed_pair(t,d,i,r.original,r.left,r.right,r.result),
        GraphOp::Times=>times_row(t,d,p,rs,i),
    }
}

pub open spec fn expanded_file(t:Expected,p:Seq<u64>,rows:Seq<Row>)->bool {
    exists |d:Seq<Definition>| #[trigger] kernel::fixed_library(t,d)
        && (forall |i:int| 0<=i<rows.len() ==> #[trigger] expanded_row(t,d,rows,p,i))
}

proof fn expand_file(bytes:Seq<u8>,t:Expected,m:Seq<u8>,p:Seq<u64>,rows:Seq<Row>)
    requires represents(bytes,t,p,rows),reference::established(GENESIS@),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),reference::verified_prefix(t,m),
    ensures expanded_file(t,p,rows),
{
    let d=choose |d:Seq<Definition>| #[trigger] kernel::fixed_library(t,d);
    assert forall |i:int| 0<=i<rows.len() implies #[trigger] expanded_row(t,d,rows,p,i) by {
        match rows[i].original {
            GraphOp::Crt=>crt_row(bytes,t,m,d,p,rows,i),
            GraphOp::Dot|GraphOp::Spin|GraphOp::Mulq=>hamilton_row(bytes,t,m,d,p,rows,i),
            GraphOp::Step|GraphOp::Hit=>lanes_row(bytes,t,m,d,p,rows,i),
            GraphOp::Plus|GraphOp::Minus|GraphOp::Neg=>additive_from_source(bytes,t,m,d,p,rows,i),
            GraphOp::Tick=>tick_from_source(bytes,t,m,d,p,rows,i),
            GraphOp::Div|GraphOp::Mod|GraphOp::Quot|GraphOp::Rem=>division_from_source(bytes,t,m,d,p,rows,i),
            GraphOp::Count|GraphOp::Shell|GraphOp::Eyes=>count_row(bytes,t,m,d,p,rows,i),
            GraphOp::Pinch|GraphOp::Coherence|GraphOp::Transpose=>matrix_row(bytes,t,m,d,p,rows,i),
            GraphOp::Shl|GraphOp::Shr|GraphOp::No11|GraphOp::Plane|GraphOp::Meet|GraphOp::And|
            GraphOp::Or|GraphOp::Xor|GraphOp::Cell|GraphOp::Zoom|GraphOp::Shadow|GraphOp::Conj=>
                routed_row(bytes,t,m,d,p,rows,i),
            GraphOp::Times=>times_from_source(bytes,t,m,d,p,rows,i),
        }
    }
}

// Equal resolved inputs fix the bodies. Equal labels also require
// the same position and raw operands, even across different targets.
pub proof fn compare_ticks(src:Seq<u8>,t:Expected,m:Seq<u8>,p:Seq<u64>,rs:Seq<Row>,i:int,
    other:Seq<u8>,u:Expected,n:Seq<u8>,q:Seq<u64>,ss:Seq<Row>,j:int)
    requires reference::established(GENESIS@),
        represents(src,t,p,rs),omega64mm0_core::checked(t.source.0@,m,t.rows.len()),
        represents(other,u,q,ss),omega64mm0_core::checked(u.source.0@,n,u.rows.len()),
        0<=i<rs.len(),0<=j<ss.len(),
        rs[i].original==GraphOp::Tick,ss[j].original==GraphOp::Tick,
        rs[i].left==ss[j].left,rs[i].right==ss[j].right,
    ensures p[i]==q[j],t.rows@[2*i].0@==u.rows@[2*j].0@,
        t.rows@[2*i+1].0@==u.rows@[2*j+1].0@,
        (t.labels@[2*i].0@==u.labels@[2*j].0@) <==> (i==j && equal_row(rs[i],ss[j])),
        (t.labels@[2*i+1].0@==u.labels@[2*j+1].0@) <==> (i==j && equal_row(rs[i],ss[j])),
{
    let a=rs[i];
    let b=ss[j];
    assert(proved(t,p,rs,i));
    assert(proved(u,q,ss,j));
    let h=choose |h:clock::Input| #[trigger] clock::ok_row(t,i,a,p.take(i),&h);
    let k=choose |k:clock::Input| #[trigger] clock::ok_row(u,j,b,q.take(j),&k);
    omega64mm0_core::columns::division::clock::identical(
        t,m,t.rows.len(),i,clock::slots(&h),clock::path(&h,a.left,a.right),h.value,
        u,n,u.rows.len(),j,clock::slots(&k),clock::path(&k,b.left,b.right),k.value);
    parsed_row(src,src.len() as int,p,rs,i);
    parsed_row(other,other.len() as int,q,ss,j);
    let x=choose |x:Seq<u8>| #[trigger] denotes(x,p.take(i),a);
    let y=choose |y:Seq<u8>| #[trigger] denotes(y,q.take(j),b);
    if t.labels@[2*i].0@==u.labels@[2*j].0@ {
        same_stem(a,p.take(i),x,b,q.take(j),y,seq![95u8,119u8,105u8,116u8,110u8,101u8,115u8,115u8]);
    }
    if t.labels@[2*i+1].0@==u.labels@[2*j+1].0@ {
        same_stem(a,p.take(i),x,b,q.take(j),y,seq![95u8,115u8,111u8,117u8,110u8,100u8]);
    }
}

proof fn same_input(r:Row,s:Row,p:Seq<u64>,a:Seq<u8>,b:Seq<u8>)
    requires denotes(a,p,r),denotes(b,p,s),r.original==s.original,r.x==s.x,r.y==s.y,r.z==s.z,
    ensures equal_row(r,s),
{}

proof fn same_prefix(src:Seq<u8>,t:Expected,p:Seq<u64>,rs:Seq<Row>,
    other:Seq<u8>,u:Expected,q:Seq<u64>,ss:Seq<Row>,n:int)
    requires represents(src,t,p,rs),represents(other,u,q,ss),t.source.0@==u.source.0@,
        0<=n<=rs.len(),rs.len()==ss.len(),
    ensures p.take(n)==q.take(n),
        forall |i:int| 0<=i<n ==> #[trigger] equal_row(rs[i],ss[i]),
    decreases n,
{
    if n==0 {
        assert(ext_equal(p.take(0),q.take(0)));
    } else {
        let i=n-1;
        same_prefix(src,t,p,rs,other,u,q,ss,i);
        parsed_row(src,src.len() as int,p,rs,i);
        parsed_row(other,other.len() as int,q,ss,i);
        let a=choose |a:Seq<u8>| #[trigger] denotes(a,p.take(i),rs[i]);
        let b=choose |b:Seq<u8>| #[trigger] denotes(b,q.take(i),ss[i]);
        assert(proved(t,p,rs,i));
        assert(proved(u,q,ss,i));
        no_rewire(t,u,i,rs[i],p.take(i),a,ss[i],q.take(i),b);
        same_input(rs[i],ss[i],p.take(i),a,b);
        assert(ext_equal(p.take(n),p.take(i).push(p[i])));
        assert(ext_equal(q.take(n),q.take(i).push(q[i])));
        assert forall |j:int| 0<=j<n implies #[trigger] equal_row(rs[j],ss[j]) by {
            if j<i {assert(equal_row(rs[j],ss[j]));}
        }
    }
}

pub proof fn same_target(src:Seq<u8>,t:Expected,p:Seq<u64>,rs:Seq<Row>,
    other:Seq<u8>,u:Expected,q:Seq<u64>,ss:Seq<Row>)
    requires represents(src,t,p,rs),represents(other,u,q,ss),t.source.0@==u.source.0@,
    ensures p==q,rs.len()==ss.len(),standard::events(rs)==standard::events(ss),
        forall |i:int| 0<=i<rs.len() ==> #[trigger] equal_row(rs[i],ss[i]),
{
    same_text(t,u);
    same_prefix(src,t,p,rs,other,u,q,ss,rs.len() as int);
    assert(ext_equal(p.take(rs.len() as int),p));
    assert(ext_equal(q.take(ss.len() as int),q));
    let a=standard::events(rs);
    let b=standard::events(ss);
    assert forall |i:int| 0<=i<rs.len() implies #[trigger] a[i]==b[i] by {
        assert(equal_row(rs[i],ss[i]));
    }
    assert(ext_equal(a,b));
}

#[derive(Debug)]
pub enum Rejection {
    Source,
    Shape,
    Proof(&'static str),
    Name(usize),
    Slots(usize),
    Wiring(usize),
    Program(standard::Failure),
}

// Charge the declarations of the very layout accepted by the kernel.
pub open spec fn archive_cost(t:Expected,mmb:Seq<u8>)->bool {
    &&& file::accepted(mmb,t)
    &&& canonical_text(t)
    &&& t.hyp.0@.len()==201
    &&& omega64mm0_core::text::payload(t,0)+21*t.bodies.len()+216*t.rows.len()<=t.source.0.len()
    &&& standard::billed(t,mmb)
}

pub open spec fn simple_logic(op:GraphOp)->bool {
    matches!(op,GraphOp::Meet|GraphOp::And|GraphOp::Or|GraphOp::Xor)
}

pub open spec fn checked_logic_row(t:Expected,m:Seq<u8>,p:Seq<u64>,rs:Seq<Row>,i:int)->bool {
    let r=rs[i];
    let op=match r.original {
        GraphOp::Meet=>21u64,GraphOp::And=>25u64,GraphOp::Or=>26u64,_=>27u64,
    };
    let refs=omega64mmx_core::arithmetic_question::mask(r.x,r.y,r.z) as u64;
    &&& named(t,i,r)
    &&& operand_value(r.x,p.take(i))==Some(r.left)
    &&& operand_value(r.y,p.take(i))==Some(r.right)
    &&& r.z==Operand::Literal(0)
    &&& kernel::logic_row(t,i,op,refs,r.left,r.right,0,p[i])
    &&& p[i]==dv::checked_output(t.source.0@,m,t.rows.len(),i)
    &&& p[i]==if op==26 {r.left|r.right} else if op==27 {r.left^r.right} else {r.left&r.right}
}

proof fn read_logic(src:Seq<u8>,t:Expected,m:Seq<u8>,p:Seq<u64>,rs:Seq<Row>)
    requires represents(src,t,p,rs),reference::established(GENESIS@),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),reference::verified_prefix(t,m),
    ensures forall |i:int| 0<=i<rs.len() && simple_logic(rs[i].original)
        ==> #[trigger] checked_logic_row(t,m,p,rs,i),
{
    assert forall |i:int| 0<=i<rs.len() && simple_logic(rs[i].original)
        implies #[trigger] checked_logic_row(t,m,p,rs,i) by {
        let r=rs[i];
        let op=match r.original {
            GraphOp::Meet=>21u64,GraphOp::And=>25u64,GraphOp::Or=>26u64,_=>27u64,
        };
        let refs=omega64mmx_core::arithmetic_question::mask(r.x,r.y,r.z) as u64;
        let d=kernel::direct_logic(t,m,i,op,refs,r.left,r.right,0);
        routed_row(src,t,m,d,p,rs,i);
        assert(refs<4);
        assert(kernel::logic_row(t,i,op,refs,r.left,r.right,0,p[i]));
    }
}

proof fn read_columns(src:Seq<u8>,t:Expected,m:Seq<u8>,p:Seq<u64>,rs:Seq<Row>,i:int)
    requires represents(src,t,p,rs),reference::established(GENESIS@),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),reference::verified_prefix(t,m),
        0<=i<rs.len(),standard::ordinary::direct(rs[i].original),
    ensures p[i]==dv::checked_output(t.source.0@,m,t.rows.len(),i),
{
    assert(proved(t,p,rs,i));
    let r=rs[i];
    let d=choose |d:Seq<Definition>| #[trigger] kernel::fixed_library(t,d);
    match r.original {
        GraphOp::Pinch|GraphOp::Coherence|GraphOp::Transpose=>{
            matrix_row(src,t,m,d,p,rs,i);
            kernel::logic_from_checked(t.source.0@,m,t.rows.len(),t,2*i,
                standard::ordinary::matrix_word(r.original,r.left,r.result));
        }
        GraphOp::Shl|GraphOp::Shr|GraphOp::No11|GraphOp::Plane|GraphOp::Meet|GraphOp::And|
        GraphOp::Or|GraphOp::Xor|GraphOp::Cell|GraphOp::Zoom|GraphOp::Shadow|GraphOp::Conj=>{
            routed_row(src,t,m,d,p,rs,i);
            kernel::logic_from_checked(t.source.0@,m,t.rows.len(),t,2*i,
                standard::ordinary::routed_word(r.original,r.left,r.right,r.result));
        }
        GraphOp::Plus|GraphOp::Minus|GraphOp::Neg=>{
            additive_from_source(src,t,m,d,p,rs,i);
            parsed_row(src,src.len() as int,p,rs,i);
            let line=choose |line:Seq<u8>| #[trigger] denotes(line,p.take(i),r);
            standard::ordinary::read_additive(t,m,i,r,p.take(i));
        }
        _=>{assert(false);}
    }
}

proof fn read_table(src:Seq<u8>,t:Expected,m:Seq<u8>,p:Seq<u64>,rs:Seq<Row>,i:int)
    requires represents(src,t,p,rs),reference::established(GENESIS@),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),reference::verified_prefix(t,m),
        0<=i<rs.len(),!standard::ordinary::direct(rs[i].original),
    ensures p[i]==dv::checked_output(t.source.0@,m,t.rows.len(),i),
{
    assert(proved(t,p,rs,i));
    let r=rs[i];
    match r.original {
        GraphOp::Crt=>{
            let b=choose |b:crt::Input| #[trigger] crt::ok_row(t,i,r,p.take(i),&b);
            dv::from_crt(t.source.0@,m,t.rows.len(),t,i,
                crt::slots(&b),crt::path(&b),r.left,r.right,r.third,r.result);
        }
        GraphOp::Dot|GraphOp::Spin|GraphOp::Mulq=>{
            let b=choose |b:hj::Input| #[trigger] hj::ok_row(t,i,r,p.take(i),&b);
            dv::hamilton::from_pair(t.source.0@,m,t.rows.len(),t,i,
                hj::slots(&b),hj::path(&b,r.left,r.right,r.third),r.result);
        }
        GraphOp::Step|GraphOp::Hit=>{
            let b=choose |b:lanejoin::Input| #[trigger] lanejoin::ok_row(t,i,r,p.take(i),&b);
            dv::lanes::from_pair(t.source.0@,m,t.rows.len(),t,i,
                lanejoin::slots(&b),lanejoin::path(&b,r.left,r.right,r.third),r.result);
        }
        GraphOp::Tick=>{
            let b=choose |b:clock::Input| #[trigger] clock::ok_row(t,i,r,p.take(i),&b);
            dv::from_clock(t.source.0@,m,t.rows.len(),t,i,
                clock::slots(&b),clock::path(&b,r.left,r.right),r.result);
        }
        GraphOp::Div|GraphOp::Mod|GraphOp::Quot|GraphOp::Rem=>{
            let b=choose |b:div::Input| #[trigger] div::ok_row(t,i,r,p.take(i),&b);
            dv::from_pair(t.source.0@,m,t.rows.len(),t,i,
                div::slots(&b),div::path(&b,r.left,r.right),r.result);
        }
        GraphOp::Count|GraphOp::Shell|GraphOp::Eyes=>{
            let b=choose |b:hj::Input| #[trigger] tally::ok_row(t,i,r,p.take(i),&b);
            dv::counts::from_pair(t.source.0@,m,t.rows.len(),t,i,
                hj::slots(&b),tally::path(&b,r.left),r.result);
        }
        GraphOp::Times=>{
            let b=choose |b:prod::Input| #[trigger] prod::ok_row(t,i,r,p.take(i),&b);
            kernel::inline_product::from_pair(t.source.0@,m,t.rows.len(),t,i,
                prod::slots(&b),prod::path(&b,r.left,r.right),r.result);
        }
        _=>{assert(false);}
    }
}

proof fn read_rows(src:Seq<u8>,t:Expected,m:Seq<u8>,p:Seq<u64>,rs:Seq<Row>)
    requires represents(src,t,p,rs),reference::established(GENESIS@),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),reference::verified_prefix(t,m),
    ensures forall |i:int| 0<=i<rs.len()
        ==> p[i]== #[trigger] dv::checked_output(t.source.0@,m,t.rows.len(),i),
{
    assert forall |i:int| 0<=i<rs.len()
        implies p[i]== #[trigger] dv::checked_output(t.source.0@,m,t.rows.len(),i) by {
        if standard::ordinary::direct(rs[i].original) {
            read_columns(src,t,m,p,rs,i);
        } else {
            read_table(src,t,m,p,rs,i);
        }
    }
}

pub fn consume(source:&str,t:Expected,mmb:&[u8],program:&[u8])->(out:Result<(),Rejection>)
    ensures
        matches!(out,Err(Rejection::Source)) <==> !admissible(source.spec_bytes()),
        out.is_ok() ==> vstd::utf8::valid_utf8(source.spec_bytes()) &&
        source.spec_bytes().len()<=524288 && t.bodies.len()==126 && t.names.len()==129 &&
        canonical_text(t) && standard::fixed_target(t) && 0<(t.rows.len()/2)<=4096 && t.rows.len()==2*(t.rows.len()/2) &&
        reference::established(GENESIS@) && omega64mm0_core::checked(t.source.0@,mmb@,t.rows.len()) &&
        reference::verified_prefix(t,mmb@) && omega64mm0_core::pairing(t.labels@)==Some(None) &&
        t.source.0.len()<=16777216 && 48<=mmb.len()<=33554432 &&
        label_slots(t,(t.rows.len()/2) as nat)<=753666 &&
        target::determined(source.spec_bytes(),t) &&
        archive_cost(t,mmb@) && t.bodies.len()+t.rows.len()<=file::proof_commands(mmb@) &&
        file::proof_commands(mmb@)+2*t.bodies.len()+65*t.rows.len()<=64*mmb.len() &&
        3*126 + 132*(t.rows.len()/2) <= 64*mmb.len() &&
        standard::rust_bound(source.spec_bytes(),program@,PREFIX@,(t.rows.len()/2)) &&
        (exists |p:Seq<u64>,rs:Seq<Row>| #[trigger] parsed(source.spec_bytes(),source.spec_bytes().len() as int,p,rs)
        && represents(source.spec_bytes(),t,p,rs) && rs.len()==(t.rows.len()/2) && claims::boards(rs)
        && expanded_file(t,p,rs)
        && (forall |i:int| 0<=i<rs.len()
            ==> p[i]== #[trigger] dv::checked_output(t.source.0@,mmb@,t.rows.len(),i))
        && (forall |i:int| 0<=i<rs.len() && simple_logic(rs[i].original)
            ==> #[trigger] checked_logic_row(t,mmb@,p,rs,i))
        && (forall |k:int,j:int,w:u64| w<64 ==> #[trigger] claims::conclusions(rs,k,j,w))
        && (forall |extended:bool,w:u64| w<64 && claims::selected_source(source.spec_bytes(),extended)
            ==> #[trigger] claims::book_words(rs,extended,w))
        && (forall |h:int| 0<=h<rs.len() ==> #[trigger] proved(t,p,rs,h))),
{
    let src=source.as_bytes();
    proof { vstd::utf8::encode_utf8_valid_utf8(source@); }
    let rs=match parse(src) { Ok(rs)=>rs, Err(_)=>return Err(Rejection::Source) };
    if t.labels.len()!=2*rs.len() || t.rows.len()!=t.labels.len()
        || t.names.len()!=129 || t.bodies.len()!=126 {return Err(Rejection::Shape);}
    if let Err(e)=reference::check(t,mmb) {return Err(Rejection::Proof(e));}
    let n=t.rows.len();
    proof {
        standard::recover_target(t);
        standard::recover_cost(t,mmb@);
        file::accepted_source(mmb@,t);
        omega64mm0_core::text::source_bytes(t);
        file::sound(mmb@,t);
    }
    let ghost p=choose |p:Seq<u64>| #[trigger] parsed(src@,src@.len() as int,p,rs@);
    let mut i=0usize;
    while i<rs.len()
        invariant i<=rs.len(),rs.len()==(t.rows.len()/2),0<(t.rows.len()/2)<=4096,
            t.labels.len()==2*rs.len(),t.rows.len()==t.labels.len(),n==t.rows.len(),t.names.len()>=129,
            canonical_text(t),standard::fixed_target(t),reference::established(GENESIS@),
            omega64mm0_core::checked(t.source.0@,mmb@,n),
            reference::verified_prefix(t,mmb@),
            parsed(src@,src@.len() as int,p,rs@),admissible(source.spec_bytes()),
            forall |h:int| 0<=h<i ==> #[trigger] proved(t,p,rs@,h),
        decreases rs.len()-i,
    {
        let r=&rs[i];
        let wit=[b'_',b'w',b'i',b't',b'n',b'e',b's',b's'];
        let snd=[b'_',b's',b'o',b'u',b'n',b'd'];
        let first=2*i;
        if !compare(t.labels[first].0,&r.name,&wit)
            || !compare(t.labels[first+1].0,&r.name,&snd) {return Err(Rejection::Name(i));}
        proof {
            assert(ext_equal(wit@,seq![95u8,119u8,105u8,116u8,110u8,101u8,115u8,115u8]));
            assert(ext_equal(snd@,seq![95u8,115u8,111u8,117u8,110u8,100u8]));
            assert(named(t,i as int,*r));
        }
        proof { parsed_row(src@,src@.len() as int,p,rs@,i as int); }
        let prior=Ghost(p.take(i as int));
        let ok=match r.original {
            GraphOp::Count|GraphOp::Eyes|GraphOp::Shell=>{
                let b=match tally::decode(t,i,r) {Some(b)=>b,None=>return Err(Rejection::Slots(i))};
                let ok=tally::check(t,i,r,&b,mmb,n,prior);
                if ok {assert(tally::ok_row(t,i as int,*r,p.take(i as int),&b));}
                ok
            },
            GraphOp::Dot|GraphOp::Spin|GraphOp::Mulq=>{
                let b=match hj::decode(t,i,r) {Some(b)=>b,None=>return Err(Rejection::Slots(i))};
                let ok=hj::check(t,i,r,&b,mmb,n,prior);
                if ok {assert(hj::ok_row(t,i as int,*r,p.take(i as int),&b));}
                ok
            },
            GraphOp::Times=>{
                let b=match prod::decode(t,i,r) {Some(b)=>b,None=>return Err(Rejection::Slots(i))};
                let ok=prod::check(t,i,r,&b,mmb,n,prior);
                if ok {assert(prod::ok_row(t,i as int,*r,p.take(i as int),&b));}
                ok
            },
            GraphOp::Div|GraphOp::Mod|GraphOp::Quot|GraphOp::Rem=>{
                let b=match div::decode(t,i,r) {Some(b)=>b,None=>return Err(Rejection::Slots(i))};
                let ok=div::check(t,i,r,&b,mmb,n,prior);
                if ok {assert(div::ok_row(t,i as int,*r,p.take(i as int),&b));}
                ok
            },
            GraphOp::Step|GraphOp::Hit=>{
                let b=match lanejoin::decode(t,i,r) {Some(b)=>b,None=>return Err(Rejection::Slots(i))};
                let ok=lanejoin::check(t,i,r,&b,mmb,n,prior);
                if ok {assert(lanejoin::ok_row(t,i as int,*r,p.take(i as int),&b));}
                ok
            },
            GraphOp::Crt=>{
                let b=match crt::decode(t,i,r) {Some(b)=>b,None=>return Err(Rejection::Slots(i))};
                let ok=crt::check(t,i,r,&b,mmb,n,prior);
                if ok {assert(crt::ok_row(t,i as int,*r,p.take(i as int),&b));}
                ok
            },
            GraphOp::Tick=>clock::check_local(t,i,r,mmb,n,prior),
            _=>standard::ordinary::plain(t,i,r,mmb,n,prior),
        };
        if !ok {return Err(Rejection::Wiring(i));}
        assert(proved(t,p,rs@,i as int));
        i+=1;
    }
    proof {
        assert forall |h:int| 0<=h<rs.len() implies #[trigger] claims::board_row(rs@,h) by {
            let row=rs@[h];
            assert(proved(t,p,rs@,h));
            match row.original {
                GraphOp::Count|GraphOp::Eyes|GraphOp::Shell|GraphOp::Dot|GraphOp::Spin|GraphOp::Mulq|GraphOp::Times|GraphOp::Div|GraphOp::Mod|GraphOp::Quot|GraphOp::Rem|GraphOp::Step|GraphOp::Hit|GraphOp::Crt|GraphOp::Tick=>{},
                _=>{
                    let q=choose |q:Question| #[trigger] same_row(row,q) && standard::arithmetic(t,h,q) && standard::row_wiring(row,q);
                    standard::source_board(t,src@,p,rs@,h,q);
                },
            }
        }
        assert forall |k:int,j:int,w:u64| w<64 implies #[trigger] claims::conclusions(rs@,k,j,w)
            by {claims::section_38_25(rs@,k,j,w);}
        assert forall |extended:bool,w:u64| w<64 && claims::selected_source(src@,extended)
            implies #[trigger] claims::book_words(rs@,extended,w) by {
            claims::book_from_boards(src@,p,rs@,extended,w);
        }
    }
    assert(represents(src@,t,p,rs@));
    proof {
        label_budget(src@,t,p,rs@,rs@.len());
        expand_file(src@,t,mmb@,p,rs@);
        read_logic(src@,t,mmb@,p,rs@);
        read_rows(src@,t,mmb@,p,rs@);
        target::bind(src@,t,rs@,p);
    }
    match standard::render_rows(src,&rs,Some((program,PREFIX))) {
        Ok(_) => Ok(()),
        Err(e) => Err(Rejection::Program(e)),
    }
}
}

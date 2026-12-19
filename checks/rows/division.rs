use vstd::prelude::*;
use omega64mm0_core::{verify_strict,GENESIS,reference,text::{Expected,canonical_text,same_text}};
use omega64mm0_core::columns::division::{Request,Run,connected,uses,step,index,guard,guard_id,visited,visits,visits_guard,shape,local,entries,bits,bit_id,choice,pair,construct};
use omega64mmx_core::arithmetic_question::{GraphOp,Operand,unique_identity,operand_value};
use omega64mmx_core::arithmetic_source::{Row,parse,parsed,parsed_row,denotes};
verus! {

use omega64mm0_core::columns::{high,digit,call_text,logic_args,args_text,Word,inputs,outputs};
use omega64mmx_core::arithmetic_question::{division_value,positive,quotient_op,division_op};
use crate::clock::Line;
use omega64mm0_core::{columns as kernel,conversion::Definition,file};
use omega64mm0_core::columns::division::{answer,guard_step,outcome,trial as trial_step,trials};
use crate::tally::sound_id;
pub struct Input {
    pub positive:bool,pub quotient:bool,
    pub slots:Vec<u8>,pub gx:Vec<u8>,pub gy:Vec<u8>,
    pub before:Line,pub after:Line,pub sub:Vec<Line>,
    pub n:u64,pub q:u64,pub r:Vec<u64>,pub value:u64,
}
pub open spec fn flags(c:&Vec<u8>)->Seq<int> {
    Seq::new(c@.len(),|j:int| c@[j] as int)
}
pub open spec fn line(b:&Line,sub:bool)->Word {
    Word{left:b.x,right:b.y,sub,value:b.z,flags:flags(&b.c)}
}
pub open spec fn slots(b:&Input)->Seq<int> {
    Seq::new(b.slots@.len(),|j:int| if b.slots@[j]==4 {-1int} else {b.slots@[j] as int})
}
pub open spec fn path(b:&Input,x:u64,y:u64)->Request {
    let w=Run{n:b.n,y,q:b.q,r:b.r@,
        sub:Seq::new(b.sub@.len(),|k:int|line(&b.sub@[k],true))};
    Request{x,positive:b.positive,quotient:b.quotient,gx:flags(&b.gx),gy:flags(&b.gy),
        before:line(&b.before,true),after:line(&b.after,!b.positive),work:w}
}
fn bit(x:u64,i:usize)->(z:usize)
    requires i<64,
    ensures z==digit(x as int,i as int),z<2,
{
    let mut a=x;
    let mut k=0usize;
    while k<i
        invariant k<=i,a==high(x as int,k as int),
        decreases i-k,
    { a=a/2; k+=1; }
    (a%2) as usize
}


fn check_line(l:&Line,sub:bool,b:&Input,seen:&mut [bool;20])->(ok:bool)
    requires shape(slots(b)),
    ensures ok ==> uses(line(l,sub),slots(b)),
        ok ==> forall |j:int| 0<=j<20 && #[trigger] final(seen)@[j] ==>
            old(seen)@[j] || visits(line(l,sub),j),
{
    if l.c.len()!=65 || l.c[0]!=0 {return false;}
    let ghost t=line(l,sub);
    let mut i=0;
    while i<64
        invariant i<=64,shape(slots(b)),t==line(l,sub),l.c.len()==65,l.c[0]==0,
            forall |h:int| 0<=h<=i ==> 0<= #[trigger] t.flags[h]<2,
            forall |h:int| 0<=h<i ==> slots(b)[#[trigger] index(t,h)]==outputs(t,h),
            forall |j:int| 0<=j<20 && #[trigger] seen@[j] ==> old(seen)@[j] || visits(t,j),
        decreases 64-i,
    {
        if l.c[i]>1 || l.c[i+1]>1 {return false;}
        let j=4*bit(l.x,i)+2*bit(l.y,i)+l.c[i] as usize+if sub {8usize}else{0usize};
        let p=b.slots[j];
        if p as usize!=2*bit(l.z,i)+l.c[i+1] as usize {return false;}
        assert(index(t,i as int)==j);
        assert(visits(t,j as int));
        assert(slots(b)[j as int]==outputs(t,i as int));
        seen[j]=true;
        i+=1;
    }
    true
}

fn check_guard(x:u64,g:&Vec<u8>,b:&Input,seen:&mut [bool;20])->(ok:bool)
    requires shape(slots(b)),
    ensures ok ==> guard(x,flags(g),slots(b)),
        ok ==> forall |j:int| 0<=j<20 && #[trigger] final(seen)@[j] ==>
            old(seen)@[j] || visits_guard(x,flags(g),j),
{
    if g.len()!=65 || g[0]!=0 || g[64]!=1 {return false;}
    let ghost f=flags(g);
    let mut i=0;
    while i<64
        invariant i<=64,shape(slots(b)),f==flags(g),g.len()==65,g[0]==0,g[64]==1,
            forall |h:int| 0<=h<=i ==> 0<= #[trigger] f[h]<2,
            forall |h:int| 0<=h<i ==> slots(b)[#[trigger] guard_id(x,f,h)]==f[h+1],
            forall |j:int| 0<=j<20 && #[trigger] seen@[j] ==> old(seen)@[j] || visits_guard(x,f,j),
        decreases 64-i,
    {
        if g[i]>1 || g[i+1]>1 {return false;}
        let j=16+2*g[i] as usize+bit(x,i);
        if b.slots[j]!=g[i+1] {return false;}
        assert(guard_id(x,f,i as int)==j);
        assert(visits_guard(x,f,j as int));
        assert(slots(b)[j as int]==f[i+1]);
        seen[j]=true;
        i+=1;
    }
    true
}

fn wire(b:&Input,x:u64,y:u64)->(ok:bool)
    requires shape(slots(b)),
    ensures ok ==> connected(path(b,x,y),slots(b)),
{
    if b.r.len()!=65 || b.r[64]!=0 || b.sub.len()!=64 {return false;}
    let ghost v=path(b,x,y);
    let ghost w=v.work;
    let ghost s=slots(b);
    let mut seen=[false;20];
    if !check_guard(y,&b.gy,b,&mut seen) {return false;}
    if b.positive {
        if !check_guard(x,&b.gx,b,&mut seen) || !check_line(&b.before,true,b,&mut seen)
            || b.before.x!=x || b.before.y!=1 || b.before.z!=b.n {return false;}
    } else if b.n!=x {return false;}
    if !b.quotient {
        if !check_line(&b.after,!b.positive,b,&mut seen) {return false;}
        if b.positive {
            if b.after.x!=b.r[0] || b.after.y!=1 {return false;}
        } else {
            if b.sub[0].c.len()!=65 || b.after.x!=b.sub[0].x ||
                b.after.y!=(if b.sub[0].c[64]==1 {0u64}else{y}) {return false;}
        }
    }
    assert(!v.quotient ==> omega64mm0_core::columns::division::final_word(v,s));
    assert forall |j:int| 0<=j<20 && #[trigger] seen@[j] implies visited(v,j) by {}
    let mut k=0usize;
    while k<64
        invariant k<=64,b.r.len()==65,b.sub.len()==64,shape(s),
            v==path(b,x,y),w==v.work,s==slots(b),
            forall |i:int| 0<=i<k ==> #[trigger] step(w,i) && uses(w.sub[i],s),
            forall |j:int| 0<=j<20 && #[trigger] seen@[j] ==> visited(v,j),
        decreases 64-k,
    {
        let l=&b.sub[k];
        if !check_line(l,true,b,&mut seen) || l.y!=y {return false;}
        let a=b.r[k+1];
        if a>=9223372036854775808u64 || l.x!=2*a+bit(b.n,k) as u64 {return false;}
        let borrow=l.c[64];
        if bit(b.q,k)+borrow as usize!=1 || b.r[k]!=(if borrow==1 {l.x}else{l.z}) {return false;}
        assert(w.sub[k as int]==line(l,true));
        assert(step(w,k as int));
        assert(uses(w.sub[k as int],s));
        assert forall |h:int| 0<=h<k+1 implies #[trigger] step(w,h) && uses(w.sub[h],s) by {
            if h<k {assert(step(w,h));} else {assert(h==k);}
        }
        assert forall |j:int| 0<=j<20 && #[trigger] seen@[j] implies visited(v,j) by {
            if visits(line(l,true),j) {assert(visits(w.sub[k as int],j));}
        }
        k+=1;
    }
    let mut j=0;
    while j<20
        invariant j<=20,shape(s),s==slots(b),
            forall |p:int| 0<=p<j && #[trigger] s[p]>=0 ==> seen@[p],
        decreases 20-j,
    {
        if b.slots[j]!=4 && !seen[j] {return false;}
        j+=1;
    }
    true
}
fn take<'a>(b:&'a [u8],want:&[u8])->(o:Option<&'a [u8]>)
    ensures o.is_some() ==> b@==want@+o.unwrap()@,
{
    if want.len()>b.len() {return None;}
    let p=&b[..want.len()];
    if omega64mmx_core::mismatch(p,want).is_some(){return None;}
    let tail=&b[want.len()..];
    assert(ext_equal(p@,want@));
    assert(ext_equal(b@,want@+tail@));
    Some(tail)
}

fn start<'a>(b:&'a [u8],t:Expected,h:usize)->(o:Option<&'a [u8]>)
    requires h<t.names.len(),
    ensures o.is_some() ==> b@==call_text(t,h as int,o.unwrap()@),
{
    let l=[40u8,32u8];
    let m=[32u8];
    let rest=take(b,&l)?;
    let after=take(rest,t.names[h].0)?;
    let end=take(after,&m)?;
    assert(ext_equal(l@,seq![40u8,32u8]));
    assert(ext_equal(m@,seq![32u8]));
    assert(ext_equal(b@,call_text(t,h as int,end@)));
    Some(end)
}

fn atom<'a>(b:&'a [u8],t:Expected,h:usize)->(o:Option<&'a [u8]>)
    requires h<t.names.len(),
    ensures o.is_some() ==> b@==t.names@[h as int].0@+seq![32u8]+o.unwrap()@,
{
    let m=[32u8];
    let rest=take(b,t.names[h].0)?;
    let end=take(rest,&m)?;
    assert(ext_equal(m@,seq![32u8]));
    assert(ext_equal(b@,t.names@[h as int].0@+seq![32u8]+end@));
    Some(end)
}

fn finish<'a>(b:&'a [u8])->(o:Option<&'a [u8]>)
    ensures o.is_some() ==> b@==seq![41u8,32u8]+o.unwrap()@,
{
    let m=[41u8,32u8];
    assert(ext_equal(m@,seq![41u8,32u8]));
    take(b,&m)
}

fn four<'a>(b:&'a [u8],t:Expected,j:usize,p:u8,k:usize)->(o:Option<&'a [u8]>)
    requires k<=4,j<16,p<4,t.names.len()>=129,
    ensures o.is_some() ==> b@==args_text(t,local(j as int,p as int),1,k as int,o.unwrap()@),
    decreases 4-k,
{
    let ghost w=local(j as int,p as int);
    proof {
        reveal_with_fuel(high,2);
        assert(omega64mm0_core::columns::outputs(w,1)==p);
    }
    if k==4 {finish(b)} else {
        let tail=atom(b,t,if k==p as usize {0}else{1})?;
        let end=four(tail,t,j,p,k+1)?;
        Some(end)
    }
}


fn two<'a>(b:&'a [u8],t:Expected,p:usize)->(o:Option<&'a [u8]>)
    requires p<2,t.names.len()>=129,
    ensures o.is_some() ==> b@==logic_args(t,p as int,o.unwrap()@),
{
    let q=atom(b,t,p)?;
    let end=atom(q,t,1-p)?;
    finish(end)
}

fn sound_scan(b:&[u8],t:Expected,s:&Input,j:usize)->(ok:Option<()>)
    requires j<=64,t.names.len()>=129,shape(slots(s)),
    ensures ok.is_some() ==> b@==entries(t,slots(s),j as int),
    decreases 64-j,
{
    if j==64 {
        if b.len()!=1 || b[0]!=41 {return None;}
        assert(ext_equal(b@,seq![41u8]));
        return Some(());
    }
    let end=if j<20 && s.slots[j]!=4 {
        let p=s.slots[j];
        assert(slots(s)[j as int]==p);
        if j<16 {
            let a=start(b,t,113+j)?;
            four(a,t,j,p,0)?
        } else {
            let a=start(b,t,9+j-16)?;
            two(a,t,p as usize)?
        }
    } else {atom(b,t,0)?};
    sound_scan(end,t,s,j+1)?;
    Some(())
}

fn triple(l:&Line,k:usize)->(j:usize)
    requires k<64,l.c.len()==65,l.c@[k as int]<2,
    ensures j==inputs(line(l,true),k as int),j==inputs(line(l,false),k as int),j<8,
{
    4*bit(l.x,k)+2*bit(l.y,k)+l.c[k] as usize
}

fn witness(b:&[u8],t:Expected,s:&Input,k:usize,x:u64,y:u64)->(ok:Option<()>)
    requires k<=64,t.names.len()>=129,connected(path(s,x,y),slots(s)),
    ensures ok.is_some() ==> b@==bits(t,path(s,x,y),s.value,k as int),
    decreases 64-k,
{
    if k==64 {
        if b.len()!=1 || b[0]!=41 {return None;}
        assert(ext_equal(b@,seq![41u8]));
        return Some(());
    }
    let ghost v=path(s,x,y);
    assert(step(v.work,k as int));
    let id=if s.quotient {
        assert(v.work.sub[k as int]==line(&s.sub@[k as int],true));
        97+triple(&s.sub[k],63)
    } else {
        assert(v.after.flags[k as int]<2);
        assert(s.after.c@[k as int]<2);
        89+triple(&s.after,k)
    };
    let p=if s.quotient {1-bit(s.value,k)} else {bit(s.value,k)};
    assert(id==bit_id(v,k as int) && p==choice(v,s.value,k as int));
    let out=start(b,t,id)?;
    let next=two(out,t,p)?;
    witness(next,t,s,k+1,x,y)?;
    Some(())
}

fn both(t:Expected,i:usize,b:&Input,x:u64,y:u64)->(ok:Option<()>)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,
    ensures ok.is_some() ==> pair(t,i as int,slots(b),path(b,x,y),b.value),
{
    if b.slots.len()!=20 {return None;}
    let mut j=0;
    while j<20
        invariant j<=20,b.slots.len()==20,
            forall |h:int| 0<=h<j ==> -1<= #[trigger] slots(b)[h]<(if h<16 {4int} else {2int}),
        decreases 20-j,
    {
        let c=b.slots[j];
        if c!=4 && c>=if j<16 {4u8}else{2u8} {return None;}
        j+=1;
    }
    if !wire(b,x,y) {return None;}
    let w=start(t.rows[2*i].0,t,2)?;
    let s=start(t.rows[2*i+1].0,t,2)?;
    witness(w,t,b,0,x,y)?;
    sound_scan(s,t,b,0)?;
    Some(())
}

pub open spec fn exact(r:Row,p:Seq<u64>,b:Input)->bool {
    &&& division_op(r.original) && r.z==Operand::Literal(0)
    &&& operand_value(r.x,p)==Some(r.left) && operand_value(r.y,p)==Some(r.right)
    &&& b.positive==positive(r.original) && b.quotient==quotient_op(r.original)
    &&& b.value as int==division_value(r.original,r.left,r.right)
    &&& crate::clock::word_trials(path(&b,r.left,r.right).work)
    &&& r.result==b.value
}


pub open spec fn ok_row(t:Expected,i:int,r:Row,p:Seq<u64>,b:&Input)->bool {
    &&& pair(t,i,slots(b),path(b,r.left,r.right),b.value)
    &&& exact(r,p,*b)
    &&& construct::bodies(t,i,r.left,r.right,b.positive,b.quotient)
    &&& ({
        let built=construct::build(r.left,r.right,b.positive,b.quotient);
        &&& construct::active(path(b,r.left,r.right),built)
        &&& slots(b)==construct::table(built)
    })
}
pub open spec fn expanded_slots(t:Expected,d:Seq<Definition>,s:Seq<int>)->bool {
    &&& shape(s)
    &&& forall |id:int| 0<=id<20 && s[id]>=0 ==>
        #[trigger] kernel::head(d,sound_id(id))==Some(s[id] as usize)
        && file::definition_at(t,d,sound_id(id)-3)
}

pub proof fn expand_slots(t:Expected,d:Seq<Definition>,s:Seq<int>)
    requires kernel::fixed_library(t,d),shape(s),
        forall |id:int| 0<=id<20 && s[id]>=0 ==> #[trigger] s[id]==construct::entry(id),
    ensures expanded_slots(t,d,s),
{
    assert forall |id:int| 0<=id<20 && s[id]>=0 implies
        #[trigger] kernel::head(d,sound_id(id))==Some(s[id] as usize)
        && file::definition_at(t,d,sound_id(id)-3) by {
        assert(s[id]==construct::entry(id));
        if id>=16 {assert(reference::logic_wire(sound_id(id))==s[id]);}
        assert(file::definition_at(t,d,sound_id(id)-3));
    }
}

pub open spec fn expanded_word(t:Expected,d:Seq<Definition>,s:Seq<int>,w:Word)->bool {
    &&& uses(w,s) && kernel::result(w)
    &&& forall |j:int| 0<=j<64 ==> {
        &&& #[trigger] kernel::encoded(w,j)
        &&& s[index(w,j)]==outputs(w,j)
        &&& kernel::head(d,sound_id(index(w,j)))==Some(outputs(w,j) as usize)
        &&& file::definition_at(t,d,sound_id(index(w,j))-3)
    }
}

pub proof fn expand_word(t:Expected,d:Seq<Definition>,s:Seq<int>,w:Word)
    requires expanded_slots(t,d,s),uses(w,s),w==kernel::canonical(w.left,w.right,w.sub),
    ensures expanded_word(t,d,s,w),
{
    kernel::all_inputs(w.left,w.right,w.sub);
    assert forall |j:int| 0<=j<64 implies {
        &&& #[trigger] kernel::encoded(w,j)
        &&& s[index(w,j)]==outputs(w,j)
        &&& kernel::head(d,sound_id(index(w,j)))==Some(outputs(w,j) as usize)
        &&& file::definition_at(t,d,sound_id(index(w,j))-3)
    } by {
        assert(kernel::encoded(w,j));
        assert(s[index(w,j)]==outputs(w,j));
    }
}

pub open spec fn expanded_guard(t:Expected,d:Seq<Definition>,s:Seq<int>,x:u64,g:Seq<int>)->bool {
    &&& guard(x,g,s)
    &&& forall |j:int| 0<=j<64 ==> {
        &&& #[trigger] guard_step(x,g,j)
        &&& kernel::head(d,sound_id(guard_id(x,g,j)))==Some(g[j+1] as usize)
        &&& file::definition_at(t,d,sound_id(guard_id(x,g,j))-3)
    }
}

pub proof fn expand_guard(t:Expected,d:Seq<Definition>,s:Seq<int>,x:u64,g:Seq<int>)
    requires expanded_slots(t,d,s),guard(x,g,s),
        forall |id:int| 16<=id<20 && s[id]>=0 ==> #[trigger] s[id]==construct::entry(id),
    ensures expanded_guard(t,d,s,x,g),
{
    assert forall |j:int| 0<=j<64 implies {
        &&& #[trigger] guard_step(x,g,j)
        &&& kernel::head(d,sound_id(guard_id(x,g,j)))==Some(g[j+1] as usize)
        &&& file::definition_at(t,d,sound_id(guard_id(x,g,j))-3)
    } by {
        let id=guard_id(x,g,j);
        assert(s[id]==g[j+1] && s[id]>=0 && 16<=id<20);
        assert(s[id]==construct::entry(id));
    }
}

pub open spec fn expanded_witness(t:Expected,d:Seq<Definition>,v:Request,z:u64,j:int)->bool {
    let id=bit_id(v,j);
    &&& file::definition_at(t,d,id-3)
    &&& kernel::head(d,id)==Some(choice(v,z,j) as usize)
}

// Quotient boards select the complement of the result digit with borrow.
// Remainder and clock boards read each digit from the last arithmetic word.
pub proof fn expand_witness(t:Expected,d:Seq<Definition>,v:Request,z:u64)
    requires kernel::fixed_library(t,d), z==answer(v),
        v.quotient ==> v.work.sub.len()==64,
        v.quotient ==> (forall |j:int| 0<=j<64 ==> #[trigger] kernel::encoded(v.work.sub[j],63)
            && v.work.sub[j].sub && kernel::links(v.work.sub[j])
            && digit(z as int,j)==1-v.work.sub[j].flags[64]),
        !v.quotient ==> (forall |j:int| 0<=j<64 ==> #[trigger] kernel::encoded(v.after,j)),
    ensures forall |j:int| 0<=j<64 ==> #[trigger] expanded_witness(t,d,v,z,j),
{
    assert forall |j:int| 0<=j<64 implies #[trigger] expanded_witness(t,d,v,z,j) by {
        let id=bit_id(v,j);
        if v.quotient {
            assert(kernel::encoded(v.work.sub[j],63));
            assert(v.work.sub[j].sub);
            assert(kernel::links(v.work.sub[j]));
        }
        else {assert(kernel::encoded(v.after,j));}
        assert(kernel::expected_slot(id)==choice(v,z,j));
        assert(file::definition_at(t,d,id-3));
    }
}

pub open spec fn expanded_run(t:Expected,d:Seq<Definition>,s:Seq<int>,w:Run)->bool {
    &&& trials(w)
    &&& forall |j:int| 0<=j<64 ==> #[trigger] expanded_word(t,d,s,w.sub[j])
        && digit(w.q as int,j)==1-w.sub[j].flags[64]
}

pub proof fn expand_run(t:Expected,d:Seq<Definition>,s:Seq<int>,w:Run)
    requires expanded_slots(t,d,s),trials(w),w==construct::restore_input(w.n,w.y),
        forall |j:int| 0<=j<64 ==> #[trigger] uses(w.sub[j],s),
    ensures expanded_run(t,d,s,w),
{
    assert forall |j:int| 0<=j<64 implies #[trigger] expanded_word(t,d,s,w.sub[j])
        && digit(w.q as int,j)==1-w.sub[j].flags[64] by {
        let a=w.sub[j];
        assert(trial_step(w,j));
        assert(step(w,j));
        assert(a==kernel::canonical(a.left,a.right,a.sub));
        expand_word(t,d,s,a);
    }
}

pub open spec fn expanded_division(t:Expected,d:Seq<Definition>,i:int,v:Request,s:Seq<int>,z:u64)->bool {
    &&& pair(t,i,s,v,z) && outcome(v) && z==answer(v)
    &&& construct::bodies(t,i,v.x,v.work.y,v.positive,v.quotient)
    &&& file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1)
    &&& expanded_slots(t,d,s)
    &&& forall |id:int| 0<=id<20 ==> (#[trigger] s[id]>=0 <==> visited(v,id))
    &&& expanded_run(t,d,s,v.work) && expanded_guard(t,d,s,v.work.y,v.gy)
    &&& v.positive ==> expanded_guard(t,d,s,v.x,v.gx) && expanded_word(t,d,s,v.before)
    &&& !v.quotient ==> expanded_word(t,d,s,v.after)
    &&& forall |j:int| 0<=j<64 ==> #[trigger] expanded_witness(t,d,v,z,j)
}

pub proof fn division_from_checked(t:Expected,m:Seq<u8>,d:Seq<Definition>,i:int,v:Request,s:Seq<int>,z:u64)
    requires reference::established(GENESIS@),canonical_text(t),kernel::fixed_library(t,d),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),pair(t,i,s,v,z),
    ensures expanded_division(t,d,i,v,s,z),
{
    construct::recover(t,m,t.rows.len(),i,v,s,z);
    let built=construct::build(v.x,v.work.y,v.positive,v.quotient);
    assert(file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1));
    assert forall |id:int| 0<=id<20 implies
        (#[trigger] s[id]>=0 <==> visited(v,id)) && (s[id]>=0 ==> s[id]==construct::entry(id)) by {
        assert(visited(v,id)==visited(built,id));
        assert(s[id]==construct::table(built)[id]);
    }
    expand_slots(t,d,s);
    assert forall |j:int| 0<=j<64 implies #[trigger] uses(v.work.sub[j],s) by { assert(step(v.work,j)); }
    expand_run(t,d,s,v.work);
    expand_guard(t,d,s,v.work.y,v.gy);
    if v.positive {
        expand_guard(t,d,s,v.x,v.gx);
        expand_word(t,d,s,v.before);
    }
    if !v.quotient {expand_word(t,d,s,v.after);}
    if v.quotient {
        assert forall |j:int| 0<=j<64 implies #[trigger] kernel::encoded(v.work.sub[j],63)
            && v.work.sub[j].sub && kernel::links(v.work.sub[j])
            && digit(z as int,j)==1-v.work.sub[j].flags[64] by {
            assert(expanded_word(t,d,s,v.work.sub[j]));
            assert(trial_step(v.work,j));
        }
    }
    expand_witness(t,d,v,z);
}

pub fn check(t:Expected,i:usize,r:&Row,b:&Input,mmb:&[u8],n:usize,Ghost(p):Ghost<Seq<u64>>)->(ok:bool)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,canonical_text(t),
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,mmb@,n),
        exists |a:Seq<u8>| #[trigger] denotes(a,p,*r),
    ensures ok ==> ok_row(t,i as int,*r,p,b),
{
        if !matches!(r.original,GraphOp::Div|GraphOp::Mod|GraphOp::Quot|GraphOp::Rem) {return false;}
        if b.positive!=matches!(r.original,GraphOp::Quot|GraphOp::Rem)
            || b.quotient!=matches!(r.original,GraphOp::Div|GraphOp::Quot) {return false;}
        if both(t,i,b,r.left,r.right).is_none(){return false;}
        proof {
            construct::recover(t,mmb@,n,i as int,path(b,r.left,r.right),slots(b),b.value);
            crate::clock::all_slots(path(b,r.left,r.right).work);
            assert(exact(*r,p,*b));
        }
        true
}

fn blank()->(l:Line)
    ensures l.x==0,l.y==0,l.z==0,l.c.len()==0,
{ Line{x:0,y:0,z:0,c:Vec::new()} }

pub fn decode(t:Expected,i:usize,row:&Row)->(out:Option<Input>)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,
    ensures out.is_some() ==> out.unwrap().slots.len()==20 && out.unwrap().gy.len()==65
        && out.unwrap().r.len()==65 && out.unwrap().sub.len()==64,
{
    let positive=matches!(row.original,GraphOp::Quot|GraphOp::Rem);
    let quotient=matches!(row.original,GraphOp::Div|GraphOp::Quot);
    let x=row.left;
    let y=row.right;
    let slots=crate::clock::read_slots(t,i)?;
    let gy=crate::clock::guard_bits(&slots,y)?;
    let gx=if positive {crate::clock::guard_bits(&slots,x)?} else {Vec::new()};
    let before=if positive {crate::clock::reconstruct(&slots,x,1,8)?} else {blank()};
    let n=if positive {before.z} else {x};
    let (q,r,sub)=crate::clock::trial(&slots,n,y)?;
    let after=if quotient {blank()} else if positive {
        crate::clock::reconstruct(&slots,r[0],1,0)?
    } else {
        if sub[0].c.len()!=65 {return None;}
        let d=if sub[0].c[64]==1 {0} else {y};
        crate::clock::reconstruct(&slots,sub[0].x,d,8)?
    };
    let value=if quotient {q} else {after.z};
    Some(Input{positive,quotient,slots,gx,gy,before,after,sub,n,q,r,value})
}
}

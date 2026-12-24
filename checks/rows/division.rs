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

use omega64lang_core::division_proof as gen_div;

// Compare the independent MM0 expansion with the generator's four masks.
// A slot can already have been supplied by a guard or an adjustment.
pub open spec fn mode(v:Request)->u64 {
    if v.positive {if v.quotient {11} else {12}}
    else {if v.quotient {30} else {31}}
}

proof fn match_trial(w:Run,slot:u64)
    requires trials(w),8<=slot<16,
    ensures (exists |i:int| 0<=i<64 && visits(#[trigger] w.sub[i],slot as int))
        <==> (exists |k:u64,j:u64| k<64 && j<64 &&
            #[trigger] gen_div::trial_column(gen_div::trial_word(w.n,w.y,k),w.y,j)==slot),
{
    use omega64mm0_core::columns::division::{trial_visits,trial_column};
    trial_visits(w,slot);
    if exists |k:u64,j:u64| k<64 && j<64 &&
        #[trigger] trial_column((((w.n>>k) as int)%(2*w.y)) as u64,w.y,j)==slot {
        let (k,j)=choose |k:u64,j:u64| k<64 && j<64 &&
            #[trigger] trial_column((((w.n>>k) as int)%(2*w.y)) as u64,w.y,j)==slot;
        gen_div::trial_exact(w.n,w.y,k);
        assert(gen_div::trial_column(gen_div::trial_word(w.n,w.y,k),w.y,j)==slot);
    }
    if exists |k:u64,j:u64| k<64 && j<64 &&
        #[trigger] gen_div::trial_column(gen_div::trial_word(w.n,w.y,k),w.y,j)==slot {
        let (k,j)=choose |k:u64,j:u64| k<64 && j<64 &&
            #[trigger] gen_div::trial_column(gen_div::trial_word(w.n,w.y,k),w.y,j)==slot;
        gen_div::trial_exact(w.n,w.y,k);
        assert(trial_column((((w.n>>k) as int)%(2*w.y)) as u64,w.y,j)==slot);
    }
}

spec fn initial_slot(v:Request,id:int)->bool {
    ||| visits_guard(v.work.y,v.gy,id)
    ||| v.positive && (visits_guard(v.x,v.gx,id) || visits(v.before,id))
    ||| !v.quotient && visits(v.after,id)
}

proof fn board_slot(v:Request,seed:u64,slot:u64)
    requires outcome(v),slot<20,
        (seed & (1u64<<slot)!=0)==initial_slot(v,slot as int),
    ensures (gen_div::trial_board(seed,v.work.n,v.work.y,64) & (1u64<<slot)!=0)
        ==visited(v,slot as int),
{
    let w=v.work;
    assert(gen_div::division_domain(mode(v),v.x,w.y,0));
    gen_div::division_trial_slots(mode(v),v.x,w.y,0,seed,slot);
    if 8<=slot<16 {
        match_trial(w,slot);
    } else if exists |i:int| 0<=i<64 && visits(#[trigger] w.sub[i],slot as int) {
        let i=choose |i:int| 0<=i<64 && visits(#[trigger] w.sub[i],slot as int);
        let t=w.sub[i];
        let j=choose |j:int| 0<=j<64 && #[trigger] index(t,j)==slot;
        assert(trial_step(w,i));
        assert(0<=t.flags[j]<2);
        assert(8<=index(t,j)<16);
    }
}

// The successful branch of selectors.o64 guard_set. All arithmetic
// involving the first one is at word width, including the shift of bit 63.
pub open spec fn guard_set(sel:u64,a:u64)->u64 {
    let first=a & 0u64.wrapping_sub(a);
    let rest=a ^ first;
    let upper=0u64.wrapping_sub(first << 1u64);
    let s=sel | 131072u64;
    let s=if first!=1 {s | 65536u64} else {s};
    let s=if rest!=upper {s | 262144u64} else {s};
    if rest!=0 {s | 524288u64} else {s}
}

// Bits whose columns consume the same OR entry.
spec fn guard_mask(a:u64,slot:u64)->u64 {
    let first=a & 0u64.wrapping_sub(a);
    let rest=a ^ first;
    let upper=0u64.wrapping_sub(first << 1u64);
    if slot==16 {first.wrapping_sub(1)}
    else if slot==17 {first}
    else if slot==18 {upper ^ rest}
    else if slot==19 {rest}
    else {0}
}

proof fn guard_prefix(a:u64,j:u64)
    requires j<64,
    ensures high(a as int,j as int)==a>>j,
        (digit(a as int,j as int)==1)==(a & (1u64<<j)!=0),
        construct::seen(a,j as int)==(a & (1u64<<j).wrapping_sub(1)!=0),
    decreases j,
{
    if j>0 {
        let k=(j-1) as u64;
        guard_prefix(a,k);
        assert((a>>k)/2u64==a>>j) by(bit_vector) requires j<64,j>0,k==j-1;
        assert((a & (1u64<<j).wrapping_sub(1)!=0)==
            (a & (1u64<<k).wrapping_sub(1)!=0 || a & (1u64<<k)!=0))
            by(bit_vector) requires j<64,j>0,k==j-1;
    } else {
        assert(a>>j==a && a & (1u64<<j).wrapping_sub(1)==0)
            by(bit_vector) requires j==0;
    }
    assert(((a>>j)%2u64==1)==(a & (1u64<<j)!=0)) by(bit_vector);
}

proof fn guard_column(a:u64,j:u64,slot:u64)
    requires a>0,j<64,slot<64,
    ensures (guard_mask(a,slot) & (1u64<<j)!=0)==
        (guard_id(a,construct::scan(a),j as int)==slot),
{
    guard_prefix(a,j);
    let bit=1u64<<j;
    let earlier=a & bit.wrapping_sub(1)!=0;
    let one=a & bit!=0;
    let first=a & 0u64.wrapping_sub(a);
    let rest=a ^ first;
    let upper=0u64.wrapping_sub(first<<1u64);
    assert((first & bit!=0)==(!earlier && one)) by(bit_vector)
        requires first==a & 0u64.wrapping_sub(a),one==(a & bit!=0),
            earlier==(a & bit.wrapping_sub(1)!=0),bit==1u64<<j,j<64;
    assert((first.wrapping_sub(1) & bit!=0)==(!earlier && !one)) by(bit_vector)
        requires first==a & 0u64.wrapping_sub(a),one==(a & bit!=0),
            earlier==(a & bit.wrapping_sub(1)!=0),bit==1u64<<j,j<64,a>0;
    assert((rest & bit!=0)==(earlier && one)) by(bit_vector)
        requires rest==a ^ first,one==(a & bit!=0),bit==1u64<<j,
            (first & bit!=0)==(!earlier && one);
    assert(((upper ^ rest) & bit!=0)==(earlier && !one)) by(bit_vector)
        requires first==a & 0u64.wrapping_sub(a),rest==a ^ first,
            upper==0u64.wrapping_sub(first<<1u64),one==(a & bit!=0),
            earlier==(a & bit.wrapping_sub(1)!=0),bit==1u64<<j,j<64,a>0;
    if slot<16 || slot>=20 {
        assert(0u64 & bit==0) by(bit_vector);
    }
}

proof fn guard_witness(m:u64,i:u64)->(j:u64)
    requires i<64,m>>i!=0,
    ensures j<64,m & (1u64<<j)!=0,
    decreases 64-i,
{
    if m & (1u64<<i)!=0 {i} else {
        assert(i<63 && m>>((i+1) as u64)!=0) by(bit_vector)
            requires i<64,m>>i!=0,m & (1u64<<i)==0;
        guard_witness(m,(i+1) as u64)
    }
}

pub proof fn guard_set_exact(sel:u64,a:u64,slot:u64)
    requires a>0,slot<64,
    ensures (guard_set(sel,a) & (1u64<<slot)!=0)==
        (sel & (1u64<<slot)!=0 || visits_guard(a,construct::scan(a),slot as int)),
{
    let first=a & 0u64.wrapping_sub(a);
    let rest=a ^ first;
    let upper=0u64.wrapping_sub(first<<1u64);
    let m=guard_mask(a,slot);
    let s=guard_set(sel,a);
    assert(first!=0) by(bit_vector) requires a>0,first==a & 0u64.wrapping_sub(a);
    assert((s & (1u64<<slot)!=0)==(sel & (1u64<<slot)!=0 || m!=0)) by(bit_vector)
        requires first!=0,slot<64,
            m==(if slot==16 {first.wrapping_sub(1)} else if slot==17 {first}
                else if slot==18 {upper ^ rest} else if slot==19 {rest} else {0u64}),
            s==({
                let z=sel | 131072u64;
                let z=if first!=1 {z | 65536u64} else {z};
                let z=if rest!=upper {z | 262144u64} else {z};
                if rest!=0 {z | 524288u64} else {z}
            });
    if m!=0 {
        assert(m>>0u64!=0) by(bit_vector) requires m!=0;
        let j=guard_witness(m,0);
        guard_column(a,j,slot);
        assert(guard_id(a,construct::scan(a),j as int)==slot);
    } else if visits_guard(a,construct::scan(a),slot as int) {
        let j=choose |j:int| 0<=j<64 && #[trigger] guard_id(a,construct::scan(a),j)==slot;
        let i=j as u64;
        guard_column(a,i,slot);
        assert(m & (1u64<<i)==0) by(bit_vector) requires m==0;
    }
}

// Columns classified by the two operands and the incoming carry or borrow.
pub open spec fn used_columns(w:Word,k:int)->u64 {
    let one=w.left^w.right;
    let c=one^w.value;
    let group=if k<2 {(w.left|w.right)^u64::MAX}
        else if k<4 {one&w.right} else if k<6 {one&w.left} else {w.left&w.right};
    if k<0 || k>=8 {0} else if k%2==1 {group&c} else {(group|c)^c}
}

pub open spec fn div_used(sel:u64,w:Word)->u64 {
    let mask=(if used_columns(w,1)!=0 {2u64} else {0u64})
        | (if used_columns(w,0)!=0 {1u64} else {0u64})
        | (if used_columns(w,7)!=0 {128u64} else {0u64})
        | (if used_columns(w,6)!=0 {64u64} else {0u64})
        | (if used_columns(w,5)!=0 {32u64} else {0u64})
        | (if used_columns(w,4)!=0 {16u64} else {0u64})
        | (if used_columns(w,3)!=0 {8u64} else {0u64})
        | (if used_columns(w,2)!=0 {4u64} else {0u64});
    sel|(mask<<(if w.sub {8u64} else {0u64}))
}

proof fn used_column(w:Word,k:int,j:usize)
    requires kernel::links(w),kernel::division::valid_word(w),j<64,
    ensures ((used_columns(w,k)>>j)&1!=0)==(inputs(w,j as int)==k),
{
    assert(kernel::equation(w,j as int));
    assert(0<=w.flags[j as int]<2);
    crate::clock::incoming(w,j);
    let a=w.left;
    let b=w.right;
    let c=a^b^w.value;
    let x=(a>>j)&1;
    let y=(b>>j)&1;
    let z=(c>>j)&1;
    assert(x<=1 && y<=1 && z<=1);
    if 0<=k<8 {
        let g=if k<2 {(a|b)^u64::MAX} else if k<4 {(a^b)&b}
            else if k<6 {(a^b)&a} else {a&b};
        let h=(g>>j)&1;
        if k<2 {
            assert((h!=0)==(x==0 && y==0)) by(bit_vector)
                requires j<64, h==((g>>j)&1), x==((a>>j)&1), y==((b>>j)&1), g==(a|b)^u64::MAX;
        } else if k<4 {
            assert((h!=0)==(x==0 && y==1)) by(bit_vector)
                requires h==((g>>j)&1), x==((a>>j)&1), y==((b>>j)&1), g==(a^b)&b;
        } else if k<6 {
            assert((h!=0)==(x==1 && y==0)) by(bit_vector)
                requires h==((g>>j)&1), x==((a>>j)&1), y==((b>>j)&1), g==(a^b)&a;
        } else {
            assert((h!=0)==(x==1 && y==1)) by(bit_vector)
                requires h==((g>>j)&1), x==((a>>j)&1), y==((b>>j)&1), g==a&b;
        }
        let m=used_columns(w,k);
        if k%2==1 {
            assert((((m>>j)&1)!=0)==(h!=0 && z==1)) by(bit_vector)
                requires m==g&c,h==((g>>j)&1),z==((c>>j)&1);
        } else {
            assert((((m>>j)&1)!=0)==(h!=0 && z==0)) by(bit_vector)
                requires m==(g|c)^c,h==((g>>j)&1),z==((c>>j)&1);
        }
    } else {assert(((0u64>>j)&1)==0) by(bit_vector);}
}

pub proof fn div_used_exact(sel:u64,w:Word,slot:u64)
    requires kernel::links(w),kernel::division::valid_word(w),slot<64,
    ensures (div_used(sel,w)&(1u64<<slot)!=0)==(sel&(1u64<<slot)!=0 || visits(w,slot as int)),
{
    let off=if w.sub {8u64} else {0u64};
    let k=slot as int-off as int;
    let m=used_columns(w,k);
    if m!=0 {
        assert(m>>0usize!=0) by(bit_vector) requires m!=0;
        let p=guard_witness(m,0);
        let j=p as usize;
        assert(((m>>j)&1)!=0) by(bit_vector) requires m & (1u64<<p)!=0,p<64,j==p;
        used_column(w,k,j);
        assert(index(w,j as int)==slot);
    } else if visits(w,slot as int) {
        let i=choose |i:int| 0<=i<64 && #[trigger] index(w,i)==slot;
        let j=i as usize;
        used_column(w,k,j);
        assert((0u64>>j)&1==0) by(bit_vector);
        assert(false);
    }
    let a=used_columns(w,0);
    let b=used_columns(w,1);
    let c=used_columns(w,2);
    let d=used_columns(w,3);
    let e=used_columns(w,4);
    let f=used_columns(w,5);
    let g=used_columns(w,6);
    let h=used_columns(w,7);
    let out=div_used(sel,w);
    assert((out&(1u64<<slot)!=0)==(sel&(1u64<<slot)!=0
        || (slot==off && a!=0) || (slot==off+1 && b!=0) || (slot==off+2 && c!=0)
        || (slot==off+3 && d!=0) || (slot==off+4 && e!=0) || (slot==off+5 && f!=0)
        || (slot==off+6 && g!=0) || (slot==off+7 && h!=0))) by(bit_vector)
        requires slot<64,off==0 || off==8,
            out==sel|(((if b!=0 {2u64} else {0u64})|(if a!=0 {1u64} else {0u64})
            | (if h!=0 {128u64} else {0u64})|(if g!=0 {64u64} else {0u64})
            | (if f!=0 {32u64} else {0u64})|(if e!=0 {16u64} else {0u64})
            | (if d!=0 {8u64} else {0u64})|(if c!=0 {4u64} else {0u64}))<<off);
}

// Inputs for long_div are fixed by the source, including the optional
// decrement, restoration and positive-remainder increment.
pub open spec fn initial_board(v:Request)->u64 {
    let a=guard_set(0,v.work.y);
    let b=if v.positive {div_used(guard_set(a,v.x),v.before)} else {a};
    if v.quotient {b} else {div_used(b,v.after)}
}

proof fn adjustment(w:Word)
    requires w==kernel::canonical(w.left,w.right,w.sub),
    ensures kernel::links(w),kernel::division::valid_word(w),
{
    kernel::all_inputs(w.left,w.right,w.sub);
    assert forall |j:int| 0<=j<64 implies #[trigger] kernel::equation(w,j) by {
        assert(kernel::encoded(w,j));
        assert(0<=w.flags[j]<2);
        kernel::column_identity(digit(w.left as int,j),digit(w.right as int,j),w.flags[j],w.sub);
    }
}

proof fn initial_exact(v:Request,slot:u64)
    requires outcome(v),slot<20,
        construct::active(v,construct::build(v.x,v.work.y,v.positive,v.quotient)),
    ensures (initial_board(v) & (1u64<<slot)!=0)==initial_slot(v,slot as int),
{
    assert(0u64 & (1u64<<slot)==0) by(bit_vector);
    guard_set_exact(0,v.work.y,slot);
    let a=guard_set(0,v.work.y);
    if v.positive {
        guard_set_exact(a,v.x,slot);
        adjustment(v.before);
        div_used_exact(guard_set(a,v.x),v.before,slot);
    }
    if !v.quotient {
        let b=if v.positive {div_used(guard_set(a,v.x),v.before)} else {a};
        adjustment(v.after);
        div_used_exact(b,v.after,slot);
    }
}

pub open spec fn matches_board(v:Request,s:Seq<int>)->bool {
    let board=gen_div::trial_board(initial_board(v),v.work.n,v.work.y,64);
    &&& gen_div::division_domain(mode(v),v.x,v.work.y,0)
    &&& forall |slot:u64| slot<20 ==> (#[trigger] s[slot as int]>=0 <==> board & (1u64<<slot)!=0)
}

proof fn board_from_words(v:Request,s:Seq<int>)
    requires outcome(v),construct::active(v,construct::build(v.x,v.work.y,v.positive,v.quotient)),
        forall |id:int| 0<=id<20 ==> (#[trigger] s[id]>=0 <==> visited(v,id)),
    ensures matches_board(v,s),
{
    let board=gen_div::trial_board(initial_board(v),v.work.n,v.work.y,64);
    assert forall |slot:u64| slot<20 implies
        (#[trigger] s[slot as int]>=0 <==> board & (1u64<<slot)!=0) by {
        initial_exact(v,slot);
        board_slot(v,initial_board(v),slot);
    }
}

use omega64lang_core::{procedure::Function,front_guard::{self as vm,TrialLoop,TrialPair}};

proof fn used_matches(sel:u64,w:Word)
    ensures div_used(sel,w)==vm::used_bits(sel,w.left,w.right,w.value,if w.sub {8u64} else {0u64}),
{
}

// The checked request gives the normalization, last trial and its borrow.
// In particular the ordinary remainder subtracts y only when that trial fits.
proof fn initial_from_request(v:Request,s:Seq<int>)
    requires outcome(v),connected(v,s),matches_board(v,s),
    ensures vm::div_seed(mode(v),v.x,v.work.y)==initial_board(v),
        !v.quotient ==> answer(v)==gen_div::division_remainder(mode(v),v.x,v.work.y),
{
    let w=v.work;
    let op=mode(v);
    let a=guard_set(0,w.y);
    assert(w.n==v.x as int-gen_div::division_offset(op));
    if v.positive {
        assert(v.before.value==v.x.wrapping_sub(1));
        used_matches(guard_set(a,v.x),v.before);
    }
    if !v.quotient {
        assert(trial_step(w,0));
        gen_div::trial_exact(w.n,w.y,0);
        gen_div::division_trial_slots(op,v.x,w.y,0,0,0);
        let t=gen_div::trial_word(w.n,w.y,0);
        assert(t==w.sub[0].left);
        assert((w.sub[0].flags[64]==1)==(t<w.y));
        let d=if t<w.y {0u64} else {w.y};
        assert(w.r[0]==t.wrapping_sub(d));
        let b=if v.positive {div_used(guard_set(a,v.x),v.before)} else {a};
        used_matches(b,v.after);
    }
}

// Table indices count triples of input bits. A quotient uses the high
// borrow of its own trial, a remainder uses column k of the last word.
proof fn packed_column(t:Word,j:u64)
    requires j<64,kernel::links(t),kernel::division::valid_word(t),
    ensures ({
        let c=t.left^t.right^t.value;
        let h=(((t.left>>j)&1u64)<<2u64) | (((t.right>>j)&1u64)<<1u64) | ((c>>j)&1u64);
        &&& h==inputs(t,j as int) && h<8
        &&& j==63 ==> h==(((t.left>>63u64)<<2u64) | ((t.right>>63u64)<<1u64) | (c>>63u64))
    }),
{
    assert(kernel::equation(t,j as int));
    assert(0<=t.flags[j as int]<2);
    crate::clock::incoming(t,j as usize);
    let a=t.left;
    let b=t.right;
    let c=a^b^t.value;
    let x=(a>>j)&1u64;
    let y=(b>>j)&1u64;
    let z=(c>>j)&1u64;
    assert(x<=1 && y<=1 && z<=1);
    assert(((x<<2u64) | (y<<1u64) | z)==4*x+2*y+z)
        by(bit_vector) requires x<=1,y<=1,z<=1;
    assert(((a>>63u64)&1u64)==a>>63u64 && ((b>>63u64)&1u64)==b>>63u64
        && ((c>>63u64)&1u64)==c>>63u64) by(bit_vector);
}

// Compare a supplied VM trace to the checked request, starting at the
// caller. The seed, mode and loop entry all follow from the prefix.
pub proof fn compare_trial_calls(v:Request,s:Seq<int>,prefix:vm::DivPrefix,
    scan:TrialLoop,first:TrialPair,second:TrialPair,
    fs:Seq<Function>,id:usize,child:usize,slot:u64,k:u64)
    requires matches_board(v,s),outcome(v),connected(v,s),slot<20,vm::trial_code(fs,child),
        vm::div_prefix_code(fs,id),prefix.args(mode(v),v.x,v.work.y,answer(v)),
        prefix.steps(fs,id,scan.start),vm::trial_loop_code(fs,id,0),scan.steps(fs,id,first.start),
        vm::trial_pair_code(fs,id,child,245,21,8),vm::trial_pair_code(fs,id,child,255,23,12),
        first.steps(fs,id,child),second.steps(fs,id,child),first.next==second.start,
        k<64,construct::active(v,construct::build(v.x,v.work.y,v.positive,v.quotient)),
    ensures scan.entry(id),scan.start.active.slots[10].value==initial_board(v),
        first.start.active.vm.frame.pc==245,
        vm::trial_column(scan.start.active.slots,k)==target_indices(v)[k as int],
        vm::flag_appended(scan.visits[k as int].start,scan.at(k as int+1),
            ((if v.quotient {40int} else {0int})+kernel::division::triple(v,k as int)) as u64),
        scan.visits.len()==64,second.next.active.vm.frame.pc==265,second.next.active.slots.len()==27,
        v.quotient ==> second.next.active.slots[15].value==answer(v),
        (second.next.active.slots[10].value & (1u64<<slot)!=0)==(s[slot as int]>=0),
{
    initial_from_request(v,s);
    prefix.prepare(fs,id,scan.start,mode(v),v.x,v.work.y,answer(v));
    assert(scan.entry(id));
    scan.finish(fs,id,0,first.start);
    let w=v.work;
    let l=scan.start.active.slots;
    assert(w.n==l[1].value);
    assert(first.start.active.vm.frame.pc==245);
    scan.column(fs,id,0,first.start,k);
    if v.quotient {
        let t=w.sub[k as int];
        assert(trial_step(w,k as int));
        gen_div::trial_exact(w.n,w.y,k);
        assert(t.left==gen_div::trial_word(w.n,w.y,k));
        assert(t.value==t.left.wrapping_sub(w.y));
        packed_column(t,63);
        assert(vm::trial_column(l,k)==40+inputs(t,63));
    } else {
        assert(trial_step(w,0));
        gen_div::trial_exact(w.n,w.y,0);
        let t=v.after;
        adjustment(t);
        packed_column(t,k);
        assert(l[17].value==t.left && l[18].value==t.right);
        assert(vm::trial_column(l,k)==inputs(t,k as int));
    }
    first.board(second,fs,id,child,245,mode(v),v.x,v.work.y,0,slot);
    gen_div::division_trial_slots(mode(v),v.x,v.work.y,0,initial_board(v),slot);
}

// These indices are derived from the checked request, independently of the
// VM selector. The last entry is the table's shared 44-slot suffix.
pub open spec fn target_indices(v:Request)->Seq<u64> {
    Seq::new(64,|i:int| ((if v.quotient {40int} else {0int})+kernel::division::triple(v,i)) as u64)
}

pub open spec fn sound_indices(s:Seq<int>)->Seq<u64> {
    Seq::new(21,|i:int| if i==20 {41u64} else if s[i]<0 {40u64}
        else if i<16 {i as u64} else {(24+2*(i-16)) as u64})
}

proof fn selected_index(sel:u64,s:Seq<int>,i:int)
    requires 0<=i<20,(sel & (1u64<<(i as u64))!=0)==(s[i]>=0),
    ensures vm::board_index(sel,i as u64)==sound_indices(s)[i],
{
    let k=i as u64;
    assert(((sel>>k)&1u64==0)==(sel & (1u64<<k)==0)) by(bit_vector) requires k<20;
}

// A successful trace writes the two buffers given by the caller. Require
// the indexed sources to be readable and distinct from their destinations.
// The strings in these tables are the responsibility of the builder.
pub proof fn compare_division_output(t:Expected,d:Seq<Definition>,i:int,v:Request,s:Seq<int>,z:u64,
    prefix:vm::DivPrefix,scan:TrialLoop,first:TrialPair,second:TrialPair,tail:vm::BoardCall,
    fs:Seq<Function>,id:usize,child:usize,board:usize)
    requires expanded_division(t,d,i,v,s,z),vm::trial_code(fs,child),
        vm::div_prefix_code(fs,id),prefix.args(mode(v),v.x,v.work.y,answer(v)),
        prefix.steps(fs,id,scan.start),vm::trial_loop_code(fs,id,0),scan.steps(fs,id,first.start),
        vm::trial_pair_code(fs,id,child,245,21,8),vm::trial_pair_code(fs,id,child,255,23,12),
        first.steps(fs,id,child),second.steps(fs,id,child),first.next==second.start,
        vm::board_call_code(fs,id,board),second.next==tail.start,tail.steps(fs,id,board),
        scan.start.heaps.len()>0,({
            let a=prefix.caller.active.vm.stack;
            let n=a.len() as int;
            &&& a[n-5].value!=a[n-4].value
            &&& vm::cat_ready(&scan.start.heaps.last(),a[n-5].value,a[n-3].value,target_indices(v))
            &&& vm::cat_ready(&tail.start.heaps.last(),a[n-4].value,a[n-2].value,sound_indices(s))
        }),
    ensures scan.visits.len()==64,tail.board.bodies.len()==20,
        tail.next.active.vm.frame.pc==269,tail.next.heaps.len()==scan.start.heaps.len()+170,({
            let a=prefix.caller.active.vm.stack;
            let n=a.len() as int;
            let goal=a[n-5].value;
            let sound=a[n-4].value;
            let h=scan.start.heaps.last();
            let b=tail.start.heaps.last();
            let f=tail.next.heaps.last();
            &&& vm::cat_prefix(&h,&b,goal,a[n-3].value,target_indices(v),64)
            &&& vm::cat_prefix(&b,&f,sound,a[n-2].value,sound_indices(s),21)
            &&& f.words()[goal as int]@==h.words()[goal as int]@
                +vm::cat_words(&h,a[n-3].value,target_indices(v),64)
            &&& f.words()[sound as int]@==h.words()[sound as int]@
                +vm::cat_words(&b,a[n-2].value,sound_indices(s),21)
        }),
{
    compare_trial_calls(v,s,prefix,scan,first,second,fs,id,child,0,0);
    prefix.prepare(fs,id,scan.start,mode(v),v.x,v.work.y,answer(v));
    let l=scan.start.active.slots;
    assert(ext_equal(vm::trial_flags(l),target_indices(v))) by {
        assert forall |j:int| 0<=j<64 implies
            #[trigger] vm::trial_flags(l)[j]==target_indices(v)[j] by {
            compare_trial_calls(v,s,prefix,scan,first,second,fs,id,child,0,j as u64);
        }
    }
    scan.finish(fs,id,0,first.start);
    scan.target(fs,id,0,first.start);
    first.board(second,fs,id,child,245,mode(v),v.x,v.work.y,0,0);
    let sel=tail.start.active.slots[10].value;
    assert(ext_equal(vm::board_flags(sel),sound_indices(s))) by {
        assert forall |j:int| 0<=j<21 implies
            #[trigger] vm::board_flags(sel)[j]==sound_indices(s)[j] by {
            if j<20 {
                compare_trial_calls(v,s,prefix,scan,first,second,fs,id,child,j as u64,0);
                selected_index(sel,s,j);
            }
        }
    }
    tail.advance(fs,id,board);
}

pub open spec fn expanded_division(t:Expected,d:Seq<Definition>,i:int,v:Request,s:Seq<int>,z:u64)->bool {
    &&& matches_board(v,s) && construct::active(v,construct::build(v.x,v.work.y,v.positive,v.quotient))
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
    board_from_words(v,s);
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

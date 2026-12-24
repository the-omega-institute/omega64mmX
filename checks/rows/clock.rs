use vstd::prelude::*;
use omega64mm0_core::{verify_strict,GENESIS,reference,text::{Expected,canonical_text,same_text}};
use omega64mm0_core::columns::division::clock::{build_clock,table,bodies,characterize,identical};
use omega64mm0_core::columns::division::{Clock,Run,uses,step,index,guard,guard_id,visits,visits_guard,shape,local,entries,bits,bit_id,choice,clock_step,clock_links,clock_visit,clock_pair,counter,from_clock,transition,ticks};
use omega64mmx_core::arithmetic_question::{GraphOp,Operand,unique_identity,operand_value};
use omega64mmx_core::arithmetic_source::{Row,parse,parsed,parsed_row,denotes};
verus! {

use omega64mm0_core::columns::{high,digit,call_text,logic_args,args_text,Word,inputs,outputs};
use omega64mmx_core::arithmetic_question::clock_ticks;
use omega64mm0_core::{columns as kernel,conversion::Definition,file};
use omega64mm0_core::columns::division::{construct,answer,clock as clock_spec};
use crate::div::{expand_slots,expand_word,expand_guard,expand_run,expand_witness,expanded_slots,expanded_word,expanded_guard,expanded_run,expanded_witness};
pub struct Line {
    pub x:u64,pub y:u64,pub z:u64,pub c:Vec<u8>,
}
pub struct Round {
    pub n:u64,pub y:u64,pub q:u64,pub r:Vec<u64>,pub guard:Vec<u8>,
    pub sub:Vec<Line>,pub count:Line,
}
pub struct Input {
    pub slots:Vec<u8>,pub rounds:Vec<Round>,pub value:u64,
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
pub open spec fn work(r:&Round)->Run {
    Run{n:r.n,y:r.y,q:r.q,r:r.r@,
        sub:Seq::new(r.sub@.len(),|i:int|line(&r.sub@[i],true))}
}
pub open spec fn path(b:&Input,x:u64,y:u64)->Clock {
    let n=b.rounds@.len();
    Clock{x,y,rounds:Seq::new(n,|k:int|work(&b.rounds@[k])),
        guards:Seq::new(n,|k:int|flags(&b.rounds@[k].guard)),
        counts:Seq::new(n,|k:int|line(&b.rounds@[k].count,false))}
}
proof fn shift_high(x: u64, i: usize)
    requires i < 64,
    ensures (x >> i) as int == high(x as int, i as int),
        ((x>>i)&1u64) as int == digit(x as int,i as int),
    decreases i,
{
    if i == 0 {
        assert(x >> 0usize == x) by(bit_vector);
    } else {
        let j = (i-1) as usize;
        shift_high(x,j);
        assert((x >> i) == ((x >> j) / 2u64)) by(bit_vector)
            requires i < 64, j < 63, i == (j + 1) as usize;
        assert(high(x as int,i as int) == high(x as int,j as int)/2);
    }
    let y = x >> i;
    assert((y & 1u64) == (y % 2u64)) by(bit_vector);
}

fn bit(x:u64,i:usize)->(z:usize)
    requires i<64,
    ensures z==digit(x as int,i as int),z<2,
{
    proof { shift_high(x,i); }
    ((x>>i)&1u64) as usize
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

fn one(b:&Input,x:u64,y:u64,k:usize,seen:&mut [bool;20])->(ok:bool)
    requires shape(slots(b)),k<b.rounds.len(),
        k>0 ==> b.rounds@[k-1].r.len()==65,
    ensures ok ==> clock_step(path(b,x,y),slots(b),k as int),
        ok ==> forall |j:int| 0<=j<20 && #[trigger] final(seen)@[j] ==>
            old(seen)@[j] || clock_visit(path(b,x,y),k as int,j),
{
    let d=&b.rounds[k];
    if d.r.len()!=65 || d.r[64]!=0 || d.sub.len()!=64 {return false;}
    if k==0 {
        if d.n!=x || d.y!=y || d.count.x!=0 {return false;}
    } else {
        let prev=&b.rounds[k-1];
        if d.n!=prev.y || d.y!=prev.r[0] || d.count.x!=prev.count.z {return false;}
    }
    let ghost c=path(b,x,y);
    let ghost w=work(d);
    let ghost s=slots(b);
    assert(c.rounds[k as int]==w);
    if !check_guard(d.y,&d.guard,b,seen) {return false;}
    if d.count.y!=1 || !check_line(&d.count,false,b,seen) {return false;}
    assert forall |j:int| 0<=j<20 && #[trigger] seen@[j] implies old(seen)@[j] || clock_visit(c,k as int,j) by {}
    let mut i=0usize;
    while i<64
        invariant i<=64,d.r.len()==65,d.sub.len()==64,shape(s),k<b.rounds.len(),
            d==&b.rounds@[k as int],c==path(b,x,y),w==work(d),s==slots(b),
            forall |h:int| 0<=h<i ==> #[trigger] step(w,h) && uses(w.sub[h],s),
            forall |j:int| 0<=j<20 && #[trigger] seen@[j] ==> old(seen)@[j] || clock_visit(c,k as int,j),
        decreases 64-i,
    {
        let l=&d.sub[i];
        if !check_line(l,true,b,seen) || l.y!=d.y {return false;}
        let a=d.r[i+1];
        if a>=9223372036854775808u64 || l.x!=2*a+bit(d.n,i) as u64 {return false;}
        let borrow=l.c[64];
        if bit(d.q,i)+borrow as usize!=1 || d.r[i]!=(if borrow==1 {l.x}else{l.z}) {return false;}
        assert(w.sub[i as int]==line(l,true));
        assert(step(w,i as int));
        assert(uses(w.sub[i as int],s));
        assert forall |h:int| 0<=h<i+1 implies #[trigger] step(w,h) && uses(w.sub[h],s) by {
            if h<i {assert(step(w,h));} else {assert(h==i);}
        }
        assert forall |j:int| 0<=j<20 && #[trigger] seen@[j] implies old(seen)@[j] || clock_visit(c,k as int,j) by {
            if visits(line(l,true),j) {assert(visits(w.sub[i as int],j));}
        }
        i+=1;
    }
    true
}

fn wire(b:&Input,x:u64,y:u64)->(ok:bool)
    requires shape(slots(b)),
    ensures ok ==> clock_links(path(b,x,y),slots(b)),
{
    let n=b.rounds.len();
    if n==0 {return false;}
    let ghost c=path(b,x,y);
    let ghost s=slots(b);
    let mut seen=[false;20];
    let mut k=0usize;
    while k<n
        invariant k<=n,n==b.rounds.len(),n>0,c==path(b,x,y),s==slots(b),shape(s),
            forall |i:int| 0<=i<k ==> #[trigger] clock_step(c,s,i),
            forall |j:int| 0<=j<20 && #[trigger] seen@[j] ==>
                exists |i:int| 0<=i<k && #[trigger] clock_visit(c,i,j),
        decreases n-k,
    {
        if k>0 {assert(clock_step(c,s,k-1));}
        if !one(b,x,y,k,&mut seen) {return false;}
        assert forall |j:int| 0<=j<20 && #[trigger] seen@[j] implies
            exists |i:int| 0<=i<k+1 && #[trigger] clock_visit(c,i,j) by {
                if clock_visit(c,k as int,j) {assert(k<k+1);}
            }
        k+=1;
    }
    assert(clock_step(c,s,n-1));
    if b.rounds[n-1].r[0]!=0 {return false;}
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
    requires k<=64,t.names.len()>=129,clock_links(path(s,x,y),slots(s)),
    ensures ok.is_some() ==> b@==bits(t,counter(path(s,x,y)),s.value,k as int),
    decreases 64-k,
{
    if k==64 {
        if b.len()!=1 || b[0]!=41 {return None;}
        assert(ext_equal(b@,seq![41u8]));
        return Some(());
    }
    let ghost c=path(s,x,y);
    let ghost v=counter(c);
    let last=s.rounds.len()-1;
    assert(clock_step(c,slots(s),last as int));
    let l=&s.rounds[last].count;
    assert(v.after==line(l,false));
    assert(v.after.flags[k as int]<2);
    assert(l.c@[k as int]<2);
    let id=89+triple(l,k);
    let p=bit(s.value,k);
    assert(id==bit_id(v,k as int) && p==choice(v,s.value,k as int));
    let out=start(b,t,id)?;
    let next=two(out,t,p)?;
    witness(next,t,s,k+1,x,y)?;
    Some(())
}

fn both(t:Expected,i:usize,b:&Input,x:u64,y:u64)->(ok:Option<()>)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,
    ensures ok.is_some() ==> clock_pair(t,i as int,slots(b),path(b,x,y),b.value),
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


// The last trial uses the old remainder. Only shorter prefixes can
// substitute MAX for a doubled divisor that is too wide for a word.
pub open spec fn trial_input(x:u64,y:u64,i:usize)->u64 {
    if i==0 { (((x>>1)%y)<<1) | (x&1) }
    else { (x>>i) % (if y>>63==1 {u64::MAX} else {y<<1}) }
}

pub open spec fn trial_slot(w:Run,i:usize,j:usize)->bool {
    let t=w.sub[i as int];
    let a=trial_input(w.n,w.y,i);
    let b=w.y;
    let z=t.value;
    let c=(a ^ b ^ z);
    &&& t.left==a && t.right==b && t.sub && t.flags.len()==65
    &&& z as int==(a as int-b as int)%18446744073709551616int
    &&& t.flags[j as int]==((c>>j)&1) as int
    &&& index(t,j as int)==8+4*(((a>>j)&1) as int)+2*(((b>>j)&1) as int)+(((c>>j)&1) as int)
}

proof fn trial_value(w:Run,i:usize)
    requires omega64mm0_core::columns::division::trials(w),i<64,
    ensures w.sub[i as int].left==trial_input(w.n,w.y,i),
{
    use omega64mm0_core::columns::division::trial;
    let x=w.n;
    let y=w.y;
    let a=w.sub[i as int].left;
    assert(trial(w,i as int));
    shift_high(x,i);
    if i==0 {
        assert(trial(w,1));
        shift_high(x,1);
        let r=(x>>1)%y;
        assert(w.r[1]==r);
        assert(a==2*r+(x&1));
        assert(a==((r<<1)|(x&1))) by(bit_vector) requires a==2*r+(x&1);
    } else {
        assert((y>>63==1)==(y>=9223372036854775808u64)) by(bit_vector);
        if y>>63!=1 {
            assert((y<<1)==2*y) by(bit_vector) requires y<9223372036854775808u64;
        }
    }
}

pub proof fn incoming(t:Word,j:usize)
    requires j<64,omega64mm0_core::columns::equation(t,j as int),
        0<=t.flags[j as int]<2,
    ensures (((t.left^t.right^t.value)>>j)&1) as int==t.flags[j as int],
        ((t.left>>j)&1) as int==digit(t.left as int,j as int),
        ((t.right>>j)&1) as int==digit(t.right as int,j as int),
{
    let a=t.left;
    let b=t.right;
    let z=t.value;
    let k=j as int;
    shift_high(a,j);
    shift_high(b,j);
    shift_high(z,j);
    let c=a^b^z;
    assert(((c>>j)&1)==(((a>>j)&1)^((b>>j)&1)^((z>>j)&1))) by(bit_vector)
        requires c==a^b^z;
    let u=(a>>j)&1;
    let v=(b>>j)&1;
    let d=(z>>j)&1;
    assert(u<=1 && v<=1 && d<=1);
    assert(((u^v^d) as int)==(u+v+d)%2) by(bit_vector)
        requires u<=1,v<=1,d<=1;
    assert(((c>>j)&1) as int==t.flags[k]);
}

pub proof fn slot_from_trial(w:Run,i:usize,j:usize)
    requires omega64mm0_core::columns::division::trials(w),i<64,j<64,
    ensures trial_slot(w,i,j),
{
    let t=w.sub[i as int];
    let k=j as int;
    assert(omega64mm0_core::columns::division::trial(w,i as int));
    trial_value(w,i);
    assert(omega64mm0_core::columns::equation(t,k));
    assert(0<=t.flags[k]<2);
    incoming(t,j);
}

pub open spec fn word_trials(w:Run)->bool {
    forall |i:usize,j:usize| i<64 && j<64 ==> #[trigger] trial_slot(w,i,j)
}

pub proof fn all_slots(w:Run)
    requires omega64mm0_core::columns::division::trials(w),
    ensures word_trials(w),
{
    assert forall |i:usize,j:usize| i<64 && j<64 implies #[trigger] trial_slot(w,i,j) by {
        slot_from_trial(w,i,j);
    }
}

// A trial is indexed only by the dividend, divisor and two bit positions.
// Its difference and incoming borrow need no information from the proof.
pub open spec fn subtract_id(n:u64,y:u64,i:usize,j:usize)->int {
    let a=trial_input(n,y,i);
    let d=((a as int-y as int)%18446744073709551616int) as u64;
    let c=a^y^d;
    8+4*(((a>>j)&1) as int)+2*(((y>>j)&1) as int)+(((c>>j)&1) as int)
}

pub open spec fn increment_id(k:int,j:usize)->int {
    let carry=(k as u64)^1^((k+1) as u64);
    4*digit(k,j as int)+2*digit(1,j as int)+(((carry>>j)&1) as int)
}

pub open spec fn has_one(y:u64,j:int)->bool
    decreases j,
{
    j>0 && (has_one(y,j-1) || digit(y as int,j-1)==1)
}

pub open spec fn divisor_id(y:u64,j:int)->int {
    16+(if has_one(y,j) {2int} else {0int})+digit(y as int,j)
}

pub open spec fn selected(c:Clock,id:int)->bool {
    ||| exists |k:int,j:usize| 0<=k<c.rounds.len() && j<64
        && #[trigger] increment_id(k,j)==id
    ||| exists |k:int,j:int| 0<=k<c.rounds.len() && 0<=j<64
        && #[trigger] divisor_id(c.rounds[k].y,j)==id
    ||| exists |k:int,i:usize,j:usize| 0<=k<c.rounds.len() && i<64 && j<64
        && #[trigger] subtract_id(c.rounds[k].n,c.rounds[k].y,i,j)==id
}

proof fn guard_prefix(c:Clock,s:Seq<int>,k:int,j:int)
    requires clock_step(c,s,k),transition(c,k),0<=j<=64,
    ensures (c.guards[k][j]==1) <==> has_one(c.rounds[k].y,j),
    decreases j,
{
    if j>0 {
        guard_prefix(c,s,k,j-1);
        assert(omega64mm0_core::columns::division::guard_step(c.rounds[k].y,c.guards[k],j-1));
    }
}

proof fn guard_at(c:Clock,s:Seq<int>,k:int,j:int)
    requires clock_step(c,s,k),transition(c,k),0<=j<64,
    ensures ({
        let y=c.rounds[k].y;
        let id=divisor_id(y,j);
        &&& guard_id(y,c.guards[k],j)==id && s[id]>=0
    }),
{
    let y=c.rounds[k].y;
    let g=c.guards[k];
    guard_prefix(c,s,k,j);
    assert(0<=g[j]<2 && 0<=g[j+1]<2);
    assert(s[guard_id(y,g,j)]==g[j+1]);
}

proof fn increment_at(c:Clock,s:Seq<int>,k:int,j:usize)
    requires clock_step(c,s,k),transition(c,k),j<64,
    ensures index(c.counts[k],j as int)==increment_id(k,j),s[increment_id(k,j)]>=0,
{
    let t=c.counts[k];
    let p=j as int;
    assert(omega64mm0_core::columns::equation(t,p));
    assert(0<=t.flags[p]<2 && 0<=t.flags[p+1]<2);
    incoming(t,j);
    assert(s[index(t,p)]==outputs(t,p));
}

proof fn sub_at(c:Clock,s:Seq<int>,k:int,i:usize,j:usize)
    requires clock_step(c,s,k),word_trials(c.rounds[k]),i<64,j<64,
    ensures ({
        let w=c.rounds[k];
        let id=subtract_id(w.n,w.y,i,j);
        &&& index(w.sub[i as int],j as int)==id
        &&& s[id]>=0
    }),
{
    let w=c.rounds[k];
    let t=w.sub[i as int];
    assert(step(w,i as int));
    assert(uses(t,s));
    assert(trial_slot(w,i,j));
    assert(0<=t.flags[j as int+1]<2);
    assert(s[index(t,j as int)]==outputs(t,j as int));
}

proof fn occupied(c:Clock,s:Seq<int>,id:int)
    requires clock_links(c,s),shape(s),0<=id<20,
        forall |k:int| 0<=k<c.rounds.len() ==> #[trigger] transition(c,k),
        forall |k:int| 0<=k<c.rounds.len() ==> #[trigger] word_trials(c.rounds[k]),
    ensures (s[id]>=0) <==> selected(c,id),
{
    if s[id]>=0 {
        let k=choose |k:int| 0<=k<c.rounds.len() && #[trigger] clock_visit(c,k,id);
        let w=c.rounds[k];
        if visits_guard(w.y,c.guards[k],id) {
            let j=choose |j:int| 0<=j<64 && #[trigger] guard_id(w.y,c.guards[k],j)==id;
            guard_at(c,s,k,j);
            assert(divisor_id(w.y,j)==id);
        } else if visits(c.counts[k],id) {
            let j=choose |j:int| 0<=j<64 && #[trigger] index(c.counts[k],j)==id;
            increment_at(c,s,k,j as usize);
            assert(increment_id(k,j as usize)==id);
        } else {
            let i=choose |i:int| 0<=i<64 && visits(#[trigger] w.sub[i],id);
            let j=choose |j:int| 0<=j<64 && #[trigger] index(w.sub[i],j)==id;
            sub_at(c,s,k,i as usize,j as usize);
            assert(subtract_id(w.n,w.y,i as usize,j as usize)==id);
        }
        assert(selected(c,id));
    }
    if exists |k:int,j:usize| 0<=k<c.rounds.len() && j<64 && #[trigger] increment_id(k,j)==id {
        let (k,j)=choose |k:int,j:usize| 0<=k<c.rounds.len() && j<64 && #[trigger] increment_id(k,j)==id;
        increment_at(c,s,k,j);
    } else if exists |k:int,j:int| 0<=k<c.rounds.len() && 0<=j<64
        && #[trigger] divisor_id(c.rounds[k].y,j)==id {
        let (k,j)=choose |k:int,j:int| 0<=k<c.rounds.len() && 0<=j<64
            && #[trigger] divisor_id(c.rounds[k].y,j)==id;
        guard_at(c,s,k,j);
    } else if selected(c,id) {
        let (k,i,j)=choose |k:int,i:usize,j:usize| 0<=k<c.rounds.len() && i<64 && j<64
            && #[trigger] subtract_id(c.rounds[k].n,c.rounds[k].y,i,j)==id;
        sub_at(c,s,k,i,j);
    }
}

proof fn equal_clock(x:u64,y:u64)
    ensures ticks(x,y)==clock_ticks(x,y),
    decreases y,
{
    if y>0 { equal_clock(y,(x%y) as u64); }
}
pub open spec fn exact(r:Row,p:Seq<u64>,b:Input)->bool {
    let c=path(&b,r.left,r.right);
    &&& r.original==GraphOp::Tick && r.z==Operand::Literal(0)
    &&& operand_value(r.x,p)==Some(r.left) && operand_value(r.y,p)==Some(r.right)
    &&& r.right>0 && b.value==clock_ticks(r.left,r.right) && b.value==ticks(r.left,r.right)
    &&& 1<=b.value<=92 && b.value==b.rounds.len() && r.result==b.value
    &&& forall |k:int| 0<=k<c.rounds.len() ==> #[trigger] transition(c,k)
    &&& forall |k:int| 0<=k<c.rounds.len() ==> #[trigger] word_trials(c.rounds[k])
    &&& forall |id:int| 0<=id<20 ==> (slots(&b)[id]>=0 <==> #[trigger] selected(c,id))
}


pub open spec fn ok_row(t:Expected,i:int,r:Row,p:Seq<u64>,b:&Input)->bool {
    &&& clock_pair(t,i,slots(b),path(b,r.left,r.right),b.value)
    &&& exact(r,p,*b)
    &&& bodies(t,i,r.left,r.right)
    &&& path(b,r.left,r.right)==build_clock(r.left,r.right)
    &&& slots(b)==table(build_clock(r.left,r.right))
}
pub open spec fn expanded_round(t:Expected,d:Seq<Definition>,s:Seq<int>,c:Clock,k:int)->bool {
    &&& clock_step(c,s,k) && transition(c,k)
    &&& expanded_run(t,d,s,c.rounds[k])
    &&& expanded_guard(t,d,s,c.rounds[k].y,c.guards[k])
    &&& expanded_word(t,d,s,c.counts[k])
}

proof fn expand_round(t:Expected,d:Seq<Definition>,s:Seq<int>,c:Clock,k:int)
    requires expanded_slots(t,d,s), c==build_clock(c.x,c.y),
        clock_step(c,s,k),transition(c,k),0<=k<c.rounds.len(),
        forall |id:int| 16<=id<20 && s[id]>=0 ==> #[trigger] s[id]==construct::entry(id),
    ensures expanded_round(t,d,s,c,k),
{
    let w=c.rounds[k];
    let (a,b)=clock_spec::state(c.x,c.y,k);
    assert(w==construct::restore_input(a,b));
    assert(c.counts[k]==kernel::canonical(k as u64,1,false));
    assert forall |j:int| 0<=j<64 implies #[trigger] uses(w.sub[j],s) by {assert(step(w,j));}
    expand_run(t,d,s,w);
    expand_guard(t,d,s,w.y,c.guards[k]);
    expand_word(t,d,s,c.counts[k]);
}

pub open spec fn expanded_clock(t:Expected,d:Seq<Definition>,i:int,c:Clock,s:Seq<int>,z:u64)->bool {
    &&& clock_pair(t,i,s,c,z) && bodies(t,i,c.x,c.y)
    &&& file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1)
    &&& expanded_slots(t,d,s)
    &&& forall |id:int| 0<=id<20 ==> (#[trigger] s[id]>=0 <==>
        exists |k:int| 0<=k<c.rounds.len() && #[trigger] clock_visit(c,k,id))
    &&& c.y>0 && 1<=z<=92 && z==ticks(c.x,c.y) && z==c.rounds.len()
    &&& forall |k:int| 0<=k<c.rounds.len() ==> #[trigger] expanded_round(t,d,s,c,k)
    &&& forall |j:int| 0<=j<64 ==> #[trigger] expanded_witness(t,d,counter(c),z,j)
}

pub proof fn clock_from_checked(t:Expected,m:Seq<u8>,d:Seq<Definition>,i:int,c:Clock,s:Seq<int>,z:u64)
    requires reference::established(GENESIS@),canonical_text(t),kernel::fixed_library(t,d),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),clock_pair(t,i,s,c,z),
        c==build_clock(c.x,c.y),s==table(c),bodies(t,i,c.x,c.y),
    ensures expanded_clock(t,d,i,c,s,z),
{
    from_clock(t.source.0@,m,t.rows.len(),t,i,s,c,z);
    assert(file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1));
    assert forall |id:int| 0<=id<20 implies
        (#[trigger] s[id]>=0 <==> exists |k:int| 0<=k<c.rounds.len() && #[trigger] clock_visit(c,k,id))
        && (s[id]>=0 ==> s[id]==construct::entry(id)) by {assert(s[id]==table(c)[id]);}
    expand_slots(t,d,s);
    assert forall |k:int| 0<=k<c.rounds.len() implies #[trigger] expanded_round(t,d,s,c,k) by {
        assert(clock_step(c,s,k));
        assert(transition(c,k));
        expand_round(t,d,s,c,k);
    }
    let last=c.rounds.len()-1;
    assert(expanded_round(t,d,s,c,last));
    assert(answer(counter(c))==z);
    expand_witness(t,d,counter(c),z);
}

pub fn check(t:Expected,i:usize,r:&Row,b:&Input,mmb:&[u8],n:usize,Ghost(p):Ghost<Seq<u64>>)->(ok:bool)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,canonical_text(t),
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,mmb@,n),
        exists |a:Seq<u8>| #[trigger] denotes(a,p,*r),
    ensures ok ==> ok_row(t,i as int,*r,p,b),
{
        if !matches!(r.original,GraphOp::Tick) {return false;}
        if both(t,i,b,r.left,r.right).is_none(){return false;}
        proof {
            equal_clock(r.left,r.right);
            from_clock(t.source.0@,mmb@,n,t,i as int,slots(b),path(b,r.left,r.right),b.value);
            let c=path(b,r.left,r.right);
            assert forall |k:int| 0<=k<c.rounds.len() implies #[trigger] word_trials(c.rounds[k]) by {
                assert(transition(c,k));
                all_slots(c.rounds[k]);
            }
            assert forall |id:int| 0<=id<20 implies (slots(b)[id]>=0 <==> #[trigger] selected(c,id)) by {
                occupied(c,slots(b),id);
            }
            assert(exact(*r,p,*b));
            characterize(t,mmb@,n,i as int,r.left,r.right);
            assert(bodies(t,i as int,r.left,r.right));
            let built=build_clock(r.left,r.right);
            identical(t,mmb@,n,i as int,slots(b),c,b.value,
                t,mmb@,n,i as int,table(built),built,ticks(r.left,r.right) as u64);
        }
        true
}

// Read the twenty selectors from the sound theorem. The ordinary clock
// checker below still binds both complete bodies, including all padding.
pub fn read_slots(t:Expected,i:usize)->(v:Option<Vec<u8>>)
    requires 2*i+1<t.rows.len(), t.names.len()>=129,
    ensures v.is_some() ==> v.unwrap().len()==20,
{
    let mut b=start(t.rows[2*i+1].0,t,2)?;
    let mut s=Vec::new();
    let mut j=0usize;
    while j<20
        invariant j<=20,s.len()==j,t.names.len()>=129,
        decreases 20-j,
    {
        if let Some(tail)=atom(b,t,0) {
            s.push(4u8);
            b=tail;
        } else if j<16 {
            let a=start(b,t,113+j)?;
            let mut p=0u8;
            loop
                invariant p<4,j<16,t.names.len()>=129,
                decreases 4-p,
            {
                if let Some(tail)=four(a,t,j,p,0) {
                    b=tail;
                    break;
                }
                if p==3 {return None;}
                p+=1;
            }
            s.push(p);
        } else {
            let a=start(b,t,9+j-16)?;
            if let Some(tail)=two(a,t,0) {
                s.push(0u8);
                b=tail;
            } else {
                b=two(a,t,1)?;
                s.push(1u8);
            }
        }
        j+=1;
    }
    Some(s)
}

pub fn reconstruct(s:&Vec<u8>,x:u64,y:u64,offset:usize)->(v:Option<Line>)
    requires s.len()==20,offset==0 || offset==8,
    ensures v.is_some() ==> v.unwrap().c.len()==65,
{
    let mut c=Vec::new();
    let mut next=0u8;
    let mut z=0u64;
    c.push(next);
    let mut i=0usize;
    while i<64
        invariant i<=64,c.len()==i+1,next<2,s.len()==20,offset==0 || offset==8,
        decreases 64-i,
    {
        let p=s[offset+4*bit(x,i)+2*bit(y,i)+next as usize];
        if p>=4 {return None;}
        next=p%2;
        z |= ((p/2) as u64)<<i;
        c.push(next);
        i+=1;
    }
    Some(Line{x,y,z,c})
}

pub fn guard_bits(s:&Vec<u8>,y:u64)->(v:Option<Vec<u8>>)
    requires s.len()==20,
    ensures v.is_some() ==> v.unwrap().len()==65 && v.unwrap()@[64]==1,
{
    let mut g=Vec::new();
    let mut flag=0u8;
    g.push(flag);
    let mut i=0usize;
    while i<64
        invariant i<=64,flag<2,s.len()==20,g.len()==i+1,g@[i as int]==flag,
        decreases 64-i,
    {
        flag=s[16+2*(flag as usize)+bit(y,i)];
        if flag>=2 {return None;}
        g.push(flag);
        i+=1;
    }
    if flag==0 {return None;}
    Some(g)
}

pub fn trial(s:&Vec<u8>,x:u64,y:u64)->(v:Option<(u64,Vec<u64>,Vec<Line>)>)
    requires s.len()==20,
    ensures v.is_some() ==> v.unwrap().1.len()==65 && v.unwrap().2.len()==64,
{
    let mut q=0u64;
    let mut rem=0u64;
    let mut sub=Vec::new();
    let mut r=Vec::new();
    r.push(0u64);
    let mut k=64usize;
    while k>0
        invariant k<=64,s.len()==20,r.len()==65-k,sub.len()==64-k,
        decreases k,
    {
        k-=1;
        if rem>=9223372036854775808u64 {return None;}
        let n=2*rem+bit(x,k) as u64;
        let l=reconstruct(s,n,y,8)?;
        if l.c[64]==0 {
            q |= 1u64<<k;
            rem=l.z;
        } else {
            rem=n;
        }
        sub.push(l);
        r.push(rem);
    }
    let mut rs=Vec::new();
    let mut ls=Vec::new();
    rs.push(r[64]);
    while sub.len()>0
        invariant sub.len()<=64,rs.len()+sub.len()==65,r.len()==rs.len()+sub.len(),
            ls.len()+sub.len()==64,
        decreases sub.len(),
    {
        ls.push(sub.pop()?);
        rs.push(r[sub.len()]);
    }
    Some((q,rs,ls))
}

fn next_round(s:&Vec<u8>,x:u64,y:u64,count:u64)->(v:Option<Round>)
    requires s.len()==20,
    ensures v.is_some() ==> v.unwrap().r.len()==65,
{
    let g=guard_bits(s,y)?;
    let (q,rs,ls)=trial(s,x,y)?;
    Some(Round{n:x,y,q,r:rs,guard:g,sub:ls,count:reconstruct(s,count,1,0)?})
}

pub open spec fn decoded(t:Expected,i:int,r:Row,p:Seq<u64>)->bool {
    exists |b:Input| #[trigger] ok_row(t,i,r,p,&b)
}

pub fn check_local(t:Expected,i:usize,r:&Row,mmb:&[u8],n:usize,Ghost(p):Ghost<Seq<u64>>)->(ok:bool)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,canonical_text(t),
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,mmb@,n),
        exists |a:Seq<u8>| #[trigger] denotes(a,p,*r),
    ensures ok ==> decoded(t,i as int,*r,p),
{
    if !matches!(r.original,GraphOp::Tick) {return false;}
    let s=match read_slots(t,i) {Some(s)=>s,None=>return false};
    let mut a=r.left;
    let mut d=r.right;
    let mut value=0u64;
    let mut rounds=Vec::new();
    while d!=0
        invariant rounds.len()<=92,s.len()==20,
        decreases 92-rounds.len(),
    {
        if rounds.len()==92 {return false;}
        let step=match next_round(&s,a,d,value) {Some(v)=>v,None=>return false};
        a=d;
        d=step.r[0];
        value=step.count.z;
        rounds.push(step);
    }
    let b=Input{slots:s,rounds,value};
    if !check(t,i,r,&b,mmb,n,Ghost(p)) {return false;}
    assert(ok_row(t,i as int,*r,p,&b));
    true
}
}

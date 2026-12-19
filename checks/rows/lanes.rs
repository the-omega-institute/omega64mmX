use vstd::prelude::*;
use omega64mm0_core::{verify_strict,GENESIS,reference,text::{Expected,canonical_text,same_text}};
use omega64mm0_core::columns::division::{uses,index,visits,shape,local,entries,bits,bit_id,choice,lanes::{Path,stage,size,wiring,outcome,last,pair,flag_slot,lane,low,head_bits,from_pair,build,table,bodies}};
use omega64mmx_core::arithmetic_question::{GraphOp,Operand,unique_identity,operand_value};
use omega64mmx_core::arithmetic_source::{Row,parse,parsed,parsed_row,denotes};
verus! {

use omega64mm0_core::columns::{high,digit,call_text,logic_args,args_text,Word,inputs,outputs};

use crate::clock::Line;
pub struct Input {
    pub slots:Vec<u8>,pub words:Vec<Line>,pub value:u64,pub miss:Vec<u8>,pub hit:bool,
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
pub open spec fn subtract(b:&Input,k:int)->bool {
    if k==b.words.len()-1 {b.hit} else {k<26 || k%2==1}
}
pub open spec fn path(b:&Input,x:u64,y:u64,z:u64)->Path {
    Path{x,y,z,hit:b.hit,miss:flags(&b.miss),
        words:Seq::new(b.words@.len(),|k:int|line(&b.words@[k],subtract(b,k)))}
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

fn digit10(x:u64,i:usize)->(a:u64)
    requires i<6,
    ensures a==lane(x,i as int),
{
    let j=10*i;
    proof {shift_high(x,j);}
    (x>>j)%1024
}
fn lower(b:&Input,x:u64,y:u64,z:u64,i:usize)->(res:Option<u64>)
    requires i<=6,b.words.len()==39,
    ensures res.is_some() ==> res.unwrap()==low(path(b,x,y,z),i as int),
    decreases 6-i,
{
    if i==6 {return Some(0);}
    let a=lower(b,x,y,z,i+1)?;
    let v=b.words[26+2*i].z;
    if a>18014398509481983 || v>=1024 {return None;}
    Some(1024*a+v)
}

fn wire(b:&Input,x:u64,y:u64,z:u64)->(ok:bool)
    requires shape(slots(b)),
    ensures ok ==> wiring(path(b,x,y,z),slots(b)),
{
    if b.miss.len()!=7 || b.miss[0]!=0 {return false;}
    let n=b.words.len();
    if n!=if b.miss[6]==1 {27usize} else {39usize} {return false;}
    let ghost v=path(b,x,y,z);
    let ghost w=v.words;
    let ghost s=slots(b);
    assert(n==size(v));
    let mut seen=[false;20];
    let mut i=0usize;
    while i<n
        invariant i<=n,n==b.words.len(),n==size(v),w==v.words,s==slots(b),shape(s),
            v==path(b,x,y,z),n==27 || n==39,
            forall |k:int| 0<=k<i ==> uses(#[trigger] w[k],s),
            forall |j:int| 0<=j<20 && #[trigger] seen@[j] ==>
                exists |k:int| 0<=k<i && visits(#[trigger] w[k],j),
        decreases n-i,
    {
        let a=&b.words[i];
        let sub=if i==n-1 {b.hit} else {i<26 || i%2==1};
        if !check_line(a,sub,b,&mut seen) {return false;}
        assert(w[i as int]==line(a,sub));
        assert forall |j:int| 0<=j<20 && #[trigger] seen@[j] implies
            exists |k:int| 0<=k<i+1 && visits(#[trigger] w[k],j) by {
                if visits(line(a,sub),j) {assert(visits(w[i as int],j));}
            }
        i+=1;
    }
    let a=&b.words;
    let m=1152921504606846976u64;
    assert(uses(w[0],s) && uses(w[1],s));
    if a[0].x!=y || a[0].y!=m || a[0].c[64]!=1 ||
       a[1].x!=z || a[1].y!=m || a[1].c[64]!=1 {return false;}
    i=0;
    while i<6
        invariant i<=6,n==b.words.len(),n==size(v),w==v.words,s==slots(b),shape(s),
            v==path(b,x,y,z),a==&b.words,b.miss.len()==7,n==27 || n==39,
            forall |k:int| 0<=k<n ==> uses(#[trigger] w[k],s),
            forall |k:int| 0<=k<=i ==> 0<= #[trigger] v.miss[k]<2,
            forall |k:int| 0<=k<i ==> #[trigger] stage(v,s,k),
            forall |j:int| 0<=j<20 && #[trigger] seen@[j] ==> (
                (exists |k:int| 0<=k<n && visits(#[trigger] w[k],j)) ||
                (exists |k:int| 0<=k<i && #[trigger] flag_slot(v,k)==j)),
        decreases 6-i,
    {
        let k=2+4*i;
        let e=digit10(x,i);
        let c=digit10(y,i);
        let d=digit10(z,i);
        assert(uses(w[k as int],s) && uses(w[k+1],s) && uses(w[k+2],s) && uses(w[k+3],s));
        if a[k].x!=e || a[k].y!=512 || a[k].c[64]!=1
            || a[k+1].x!=c || a[k+1].y!=512 || a[k+1].c[64]!=1
            || a[k+2].x!=d || a[k+2].y!=512 || a[k+2].c[64]!=1
            || a[k+3].x!=e || a[k+3].y!=d {return false;}
        assert(v.miss[i as int]<2 && w[k+3].flags[64]<2);
        let j=16+2*b.miss[i] as usize+a[k+3].c[64] as usize;
        if b.miss[i+1]>1 || b.slots[j]!=b.miss[i+1] {return false;}
        assert(flag_slot(v,i as int)==j);
        seen[j]=true;
        if b.miss[6]==0 {
            let h=26+2*i;
            assert(uses(w[h as int],s) && uses(w[h+1],s));
            if a[h].x!=a[k+3].z || a[h].y!=c || a[h].c[64]!=0 ||
                a[h+1].x!=a[h].z || a[h+1].y!=512 || a[h+1].c[64]!=1 {return false;}
        }
        assert(stage(v,s,i as int));
        assert forall |q:int| 0<=q<20 && #[trigger] seen@[q] implies (
            (exists |h:int| 0<=h<n && visits(#[trigger] w[h],q)) ||
            (exists |h:int| 0<=h<i+1 && #[trigger] flag_slot(v,h)==q)) by {
            if q==j {assert(flag_slot(v,i as int)==q);}
        }
        i+=1;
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
    let end=&a[n-1];
    if b.hit {
        if end.x!=1 || end.y!=b.miss[6] as u64 {return false;}
    } else {
        if end.x!=(x/m)*m {return false;}
        if b.miss[6]==1 {
            if end.y!=x%m {return false;}
        } else {
            let z0=match lower(b,x,y,z,0) {Some(v0)=>v0,None=>return false};
            if end.y!=z0 {return false;}
        }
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

fn witness(b:&[u8],t:Expected,s:&Input,k:usize,x:u64,y:u64,z:u64)->(ok:Option<()>)
    requires k<=64,t.names.len()>=129,wiring(path(s,x,y,z),slots(s)),
    ensures ok.is_some() ==> b@==bits(t,last(path(s,x,y,z)),s.value,k as int),
    decreases 64-k,
{
    if k==64 {
        if b.len()!=1 || b[0]!=41 {return None;}
        assert(ext_equal(b@,seq![41u8]));
        return Some(());
    }
    let ghost v=last(path(s,x,y,z));
    let n=s.words.len();
    let l=&s.words[n-1];
    assert(uses(path(s,x,y,z).words[n-1],slots(s)));
    assert(v.after==line(l,s.hit));
    assert(v.after.flags[k as int]<2);
    assert(l.c@[k as int]<2);
    let id=89+triple(l,k);
    let p=bit(s.value,k);
    assert(id==bit_id(v,k as int) && p==choice(v,s.value,k as int));
    let out=start(b,t,id)?;
    let next=two(out,t,p)?;
    witness(next,t,s,k+1,x,y,z)?;
    Some(())
}

fn both(t:Expected,i:usize,b:&Input,x:u64,y:u64,z:u64)->(ok:Option<()>)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,
    ensures ok.is_some() ==> pair(t,i as int,slots(b),path(b,x,y,z),b.value),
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
    if !wire(b,x,y,z) {return None;}
    let w=start(t.rows[2*i].0,t,2)?;
    let s=start(t.rows[2*i+1].0,t,2)?;
    witness(w,t,b,0,x,y,z)?;
    sound_scan(s,t,b,0)?;
    Some(())
}


pub open spec fn ok_row(t:Expected,i:int,r:Row,p:Seq<u64>,b:&Input)->bool {
    let v=path(b,r.left,r.right,r.third);
    &&& pair(t,i,slots(b),v,b.value)
    &&& v==build(r.left,r.right,r.third,b.hit) && slots(b)==table(v)
    &&& bodies(t,i,r.left,r.right,r.third,b.hit)
    &&& r.original==(if b.hit {GraphOp::Hit} else {GraphOp::Step})
    &&& operand_value(r.x,p)==Some(r.left) && operand_value(r.y,p)==Some(r.right)
    &&& operand_value(r.z,p)==Some(r.third)
    &&& outcome(v,b.value) && b.value==r.result
}
pub fn check(t:Expected,i:usize,r:&Row,b:&Input,mmb:&[u8],n:usize,Ghost(p):Ghost<Seq<u64>>)->(ok:bool)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,canonical_text(t),
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,mmb@,n),
        exists |a:Seq<u8>| #[trigger] denotes(a,p,*r),
    ensures ok ==> ok_row(t,i as int,*r,p,b),
{
        if !(if b.hit {matches!(r.original,GraphOp::Hit)} else {matches!(r.original,GraphOp::Step)}) {return false;}
        if both(t,i,b,r.left,r.right,r.third).is_none(){return false;}
        proof {
            from_pair(t.source.0@,mmb@,n,t,i as int,slots(b),path(b,r.left,r.right,r.third),b.value);
            crate::lnequal1::agree(path(b,r.left,r.right,r.third),b.value);
            assert(r.result==omega64mmx_core::arithmetic_question::transition_value(
                !b.hit,r.left,r.right,r.third));
        }
        true
}

pub fn decode(t:Expected,i:usize,row:&Row)->(out:Option<Input>)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,
    ensures out.is_some() ==> out.unwrap().slots.len()==20 && out.unwrap().miss.len()==7
        && (out.unwrap().words.len()==27 || out.unwrap().words.len()==39),
{
    let slots=crate::clock::read_slots(t,i)?;
    let mut words=Vec::new();
    let mut miss=Vec::new();
    let hit=matches!(row.original,GraphOp::Hit);
    let m=1152921504606846976u64;
    words.push(crate::clock::reconstruct(&slots,row.right,m,8)?);
    words.push(crate::clock::reconstruct(&slots,row.third,m,8)?);
    let mut flag=0u8;
    miss.push(flag);
    let mut k=0usize;
    while k<6
        invariant k<=6,flag<2,slots.len()==20,words.len()==2+4*k,miss.len()==k+1,
        decreases 6-k,
    {
        let x=digit10(row.left,k);
        let y=digit10(row.right,k);
        let z=digit10(row.third,k);
        words.push(crate::clock::reconstruct(&slots,x,512,8)?);
        words.push(crate::clock::reconstruct(&slots,y,512,8)?);
        words.push(crate::clock::reconstruct(&slots,z,512,8)?);
        let delta=crate::clock::reconstruct(&slots,x,z,8)?;
        let borrow=delta.c[64];
        if borrow>1 {return None;}
        flag=slots[16+2*(flag as usize)+borrow as usize];
        if flag>1 {return None;}
        miss.push(flag);
        words.push(delta);
        k+=1;
    }
    let mut low_word=row.left%m;
    if flag==0 {
        low_word=0;
        k=0;
        while k<6
            invariant k<=6,words.len()==26+2*k,slots.len()==20,
            decreases 6-k,
        {
            let a=crate::clock::reconstruct(&slots,words[5+4*k].z,digit10(row.right,k),0)?;
            let bound=crate::clock::reconstruct(&slots,a.z,512,8)?;
            if a.z>=512 {return None;}
            low_word|=a.z<<(10*k);
            words.push(a);
            words.push(bound);
            k+=1;
        }
    }
    let last=if hit {
        crate::clock::reconstruct(&slots,1,flag as u64,8)?
    } else {
        crate::clock::reconstruct(&slots,row.left&0xf000000000000000u64,low_word,0)?
    };
    let value=last.z;
    words.push(last);
    Some(Input{slots,words,value,miss,hit})
}
}

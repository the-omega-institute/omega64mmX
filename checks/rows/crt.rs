use vstd::prelude::*;
use omega64mm0_core::{verify_strict,GENESIS,reference,text::{Expected,canonical_text,same_text}};
use omega64mm0_core::columns::division::{uses,index,visits,shape,local,entries,bits,bit_id,choice,crt::{build,bodies},construct::word_table,crt_wire,crt_pair,crt_last,from_crt,crt_unique,residues};
use omega64mmx_core::arithmetic_question::{GraphOp,Operand,unique_identity,operand_value};
use omega64mmx_core::arithmetic_source::{Row,parse,parsed,parsed_row,denotes};
verus! {

use omega64mm0_core::columns::{high,digit,call_text,logic_args,args_text,Word,inputs,outputs};
use omega64mmx_core::arithmetic_question::crt_sum;
use crate::clock::Line;
pub struct Input {
    pub slots:Vec<u8>,pub words:Vec<Line>,pub value:u64,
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
pub open spec fn path(b:&Input)->Seq<Word> {
    Seq::new(b.words@.len(),|k:int|line(&b.words@[k],k<4))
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

fn wire(b:&Input,x:u64,y:u64,z:u64)->(ok:bool)
    requires shape(slots(b)),
    ensures ok ==> crt_wire(path(b),x,y,z,slots(b)),
{
    if b.words.len()!=14 {return false;}
    let ghost w=path(b);
    let ghost s=slots(b);
    let mut seen=[false;20];
    let mut i=0usize;
    while i<14
        invariant i<=14,b.words.len()==14,w==path(b),s==slots(b),shape(s),
            forall |k:int| 0<=k<i ==> uses(#[trigger] w[k],s) && w[k].sub==(k<4)
                && w[k].flags[64]==if k<4 {1int} else {0int},
            forall |j:int| 0<=j<20 && #[trigger] seen@[j] ==>
                exists |k:int| 0<=k<i && visits(#[trigger] w[k],j),
        decreases 14-i,
    {
        let a=&b.words[i];
        if !check_line(a,i<4,b,&mut seen) || a.c[64]!=if i<4 {1u8}else{0u8} {return false;}
        assert(w[i as int]==line(a,i<4));
        assert forall |j:int| 0<=j<20 && #[trigger] seen@[j] implies
            exists |k:int| 0<=k<i+1 && visits(#[trigger] w[k],j) by {
                if visits(line(a,i<4),j) {assert(visits(w[i as int],j));}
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
    let a=&b.words;
    a[0].x==x && a[0].y==3 && a[1].x==y && a[1].y==4 && a[2].x==z && a[2].y==5
        && a[3].x==a[13].z && a[3].y==60
        && a[4].x==a[4].y && a[5].x==a[4].z && a[5].y==a[4].x
        && a[6].x==a[5].z && a[6].y==x
        && a[7].x==a[7].y && a[8].x==a[7].z && a[8].y==a[7].z
        && a[9].x==a[8].z && a[9].y==y
        && a[10].x==a[10].y && a[11].x==a[10].z && a[11].y==a[10].z
        && a[12].x==a[11].z && a[12].y==a[10].x
        && a[13].x==a[12].z && a[13].y==z
        && a[6].z==a[13].z && a[9].z==a[13].z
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
    requires k<=64,t.names.len()>=129,crt_wire(path(s),x,y,z,slots(s)),
    ensures ok.is_some() ==> b@==bits(t,crt_last(path(s)),s.value,k as int),
    decreases 64-k,
{
    if k==64 {
        if b.len()!=1 || b[0]!=41 {return None;}
        assert(ext_equal(b@,seq![41u8]));
        return Some(());
    }
    let ghost v=crt_last(path(s));
    let l=&s.words[13];
    assert(uses(path(s)[13],slots(s)));
    assert(v.after==line(l,false));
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
    ensures ok.is_some() ==> crt_pair(t,i as int,slots(b),path(b),x,y,z,b.value),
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


pub open spec fn exact(r:Row,p:Seq<u64>,b:Input)->bool {
    &&& r.original==GraphOp::Crt
    &&& operand_value(r.x,p)==Some(r.left) && operand_value(r.y,p)==Some(r.right)
    &&& operand_value(r.z,p)==Some(r.third)
    &&& r.left<3 && r.right<4 && r.third<5
    &&& b.value==crt_sum(r.left,r.right,r.third)%60 && b.value==r.result
    &&& residues(b.value as int,r.left,r.right,r.third)
    &&& forall |q:int| #[trigger] residues(q,r.left,r.right,r.third) ==> q==b.value
}

pub open spec fn ok_row(t:Expected,i:int,r:Row,p:Seq<u64>,b:&Input)->bool {
    &&& crt_pair(t,i,slots(b),path(b),r.left,r.right,r.third,b.value)
    &&& path(b)==build(r.left,r.right,r.third) && slots(b)==word_table(path(b))
    &&& bodies(t,i,r.left,r.right,r.third)
    &&& exact(r,p,*b)
    &&& b.value==r.result
}
pub fn check(t:Expected,i:usize,r:&Row,b:&Input,mmb:&[u8],n:usize,Ghost(p):Ghost<Seq<u64>>)->(ok:bool)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,canonical_text(t),
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,mmb@,n),
        exists |a:Seq<u8>| #[trigger] denotes(a,p,*r),
    ensures ok ==> ok_row(t,i as int,*r,p,b),
{
        if !matches!(r.original,GraphOp::Crt) {return false;}
        if both(t,i,b,r.left,r.right,r.third).is_none(){return false;}
        proof {
            from_crt(t.source.0@,mmb@,n,t,i as int,slots(b),path(b),r.left,r.right,r.third,b.value);
            assert forall |q:int| #[trigger] residues(q,r.left,r.right,r.third) implies q==b.value by {
                crt_unique(q,b.value as int,r.left,r.right,r.third);
            }
            assert(exact(*r,p,*b));
        }
        true
}

pub fn decode(t:Expected,i:usize,row:&Row)->(out:Option<Input>)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,
    ensures out.is_some() ==> out.unwrap().slots.len()==20 && out.unwrap().words.len()==14 && out.unwrap().value<60,
{
    let slots=crate::clock::read_slots(t,i)?;
    let mut words=Vec::new();
    let mut value=0u64;
    // The candidate is a witness only. The existing check binds every
    // bound, quotient, addition and remainder through the two statements.
    while value<60
        invariant value<=60,
        decreases 60-value,
    {
        if value%3==row.left && value%4==row.right && value%5==row.third {break;}
        value+=1;
    }
    if value==60 {return None;}
    words.push(crate::clock::reconstruct(&slots,row.left,3,8)?);
    words.push(crate::clock::reconstruct(&slots,row.right,4,8)?);
    words.push(crate::clock::reconstruct(&slots,row.third,5,8)?);
    words.push(crate::clock::reconstruct(&slots,value,60,8)?);
    let mut m=3u64;
    while m<=5
        invariant 3<=m<=6,slots.len()==20,words.len()==if m==6 {14int} else {4+3*(m-3)},
        decreases 6-m,
    {
        let q=value/m;
        let a=crate::clock::reconstruct(&slots,q,q,0)?;
        let b=crate::clock::reconstruct(&slots,a.z,if m==3 {q} else {a.z},0)?;
        let mut v=b.z;
        words.push(a);
        words.push(b);
        if m==5 {
            let c=crate::clock::reconstruct(&slots,v,q,0)?;
            v=c.z;
            words.push(c);
        }
        let residue=if m==3 {row.left} else if m==4 {row.right} else {row.third};
        words.push(crate::clock::reconstruct(&slots,v,residue,0)?);
        m+=1;
    }
    Some(Input{slots,words,value})
}
}

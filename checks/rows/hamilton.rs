use vstd::prelude::*;
use omega64mm0_core::{verify_strict,GENESIS,reference,text::{Expected,canonical_text,same_text}};
use omega64mm0_core::columns::division::{uses,index,visits,shape,local,entries,bits,bit_id,choice,construct::word_table,hamilton::{build,bodies,Path,component,raw,lane,round,accumulate,negative,wiring,last,pair,from_pair}};
use omega64mmx_core::arithmetic_question::{GraphOp,Operand,unique_identity,operand_value};
use omega64mmx_core::arithmetic_source::{Row,parse,parsed,parsed_row,denotes};
verus! {

use omega64mm0_core::columns::{high,digit,call_text,logic_args,args_text,Word,inputs,outputs};

use crate::clock::Line;
pub struct Input {
    pub slots:Vec<u8>,pub words:Vec<Line>,pub value:u64,pub sub:Vec<bool>,pub op:u8,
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
pub open spec fn path(b:&Input,x:u64,y:u64,z:u64)->Path {
    Path{x,y,k:z,conjugate:b.op!=33,
        words:Seq::new(b.words@.len(),|k:int|line(&b.words@[k],b.sub@[k]))}
}
pub proof fn shift_high(x: u64, i: usize)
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

pub fn bit(x:u64,i:usize)->(z:usize)
    requires i<64,
    ensures z==digit(x as int,i as int),z<2,
{
    proof { shift_high(x,i); }
    ((x>>i)&1u64) as usize
}


pub fn check_line(l:&Line,sub:bool,b:&Input,seen:&mut [bool;20])->(ok:bool)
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


fn factor(x:u64,i:u64)->(v:u64)
    requires i<4,
    ensures v==lane(x,i)%18446744073709551616int,
{
    let a=(x>>(16*(3-i)))%65536;
    if a>=32768 {
        let u=a-32768;
        proof {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                a-65536,18446744073709551616int,-1,u+18446744073709518848int);
        }
        u+18446744073709518848u64
    } else {a}
}

fn product(b:&Input,x:u64,y:u64,z:u64,i:usize)->(ok:bool)
    requires b.words.len()==132,b.sub.len()==132,i<4,z<4,
    ensures ok ==> accumulate(path(b,x,y,z),i as int),
        ok ==> forall |k:int| 0<=k<16 ==> #[trigger] round(path(b,x,y,z),i as int,k),
{
    let ghost p=path(b,x,y,z);
    let a=i as u64;
    let j=a^z;
    assert(j<4) by(bit_vector) requires a<4,z<4,j==a^z;
    let f=factor(x,a);
    let r=(y>>(16*(3-j)))%65536;
    let mut k=16usize;
    let at=33*i;
    let w=&b.words;
    while k>0
        invariant k<=16,b.words.len()==132,b.sub.len()==132,i<4,z<4,at==33*i,
            w==&b.words,p==path(b,x,y,z),r==raw(y,j),a==i,j==a^z,
            f==lane(x,a)%18446744073709551616int,
            forall |n:int| k<=n<16 ==> #[trigger] round(p,i as int,n),
        decreases k,
    {
        k-=1;
        let h=at+2*(15-k);
        let prior=if k==15 {0u64} else {w[h-1].z};
        let delta=if bit(r,k)==0 {0u64} else {f};
        if b.sub[h] || w[h].x!=prior || w[h].y!=prior ||
            b.sub[h+1]!=(k==15) || w[h+1].x!=w[h].z || w[h+1].y!=delta {return false;}
        assert(round(p,i as int,k as int));
    }
    let rev=a!=0 && j!=0 && (a==j || (a==2 && j==1) || (a==3 && j==2) || (a==1 && j==3));
    let prev=if i==0 {0u64} else {w[at-1].z};
    if b.sub[at+32]!=(rev!=(b.op!=33 && i!=0)) ||
        w[at+32].x!=prev || w[at+32].y!=w[at+31].z {return false;}
    assert(accumulate(p,i as int));
    true
}

fn wire(b:&Input,x:u64,y:u64,z:u64)->(ok:bool)
    requires shape(slots(b)),
    ensures ok ==> wiring(path(b,x,y,z),slots(b)) && b.sub.len()==132,
{
    if z>=4 || b.sub.len()!=132 || b.words.len()!=132 {return false;}
    let n=b.words.len();
    let ghost v=path(b,x,y,z);
    let ghost w=v.words;
    let ghost s=slots(b);
    let mut seen=[false;20];
    let mut i=0usize;
    while i<n
        invariant i<=n,n==b.words.len(),b.sub.len()==132,w==v.words,s==slots(b),shape(s),
            v==path(b,x,y,z),n==132,
            forall |k:int| 0<=k<i ==> uses(#[trigger] w[k],s),
            forall |j:int| 0<=j<20 && #[trigger] seen@[j] ==>
                exists |k:int| 0<=k<i && visits(#[trigger] w[k],j),
        decreases n-i,
    {
        let a=&b.words[i];
        let sub=b.sub[i];
        if !check_line(a,sub,b,&mut seen) {return false;}
        assert(w[i as int]==line(a,sub));
        assert forall |j:int| 0<=j<20 && #[trigger] seen@[j] implies
            exists |k:int| 0<=k<i+1 && visits(#[trigger] w[k],j) by {
                if visits(line(a,sub),j) {assert(visits(w[i as int],j));}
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

    let mut k=0usize;
    while k<4
        invariant k<=4,b.words.len()==132,b.sub.len()==132,z<4,v==path(b,x,y,z),
            forall |l:int| 0<=l<k ==> #[trigger] accumulate(v,l),
            forall |l:int,n:int| 0<=l<k && 0<=n<16 ==> #[trigger] round(v,l,n),
        decreases 4-k,
    {
        if !product(b,x,y,z,k) {return false;}
        k+=1;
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

pub fn start<'a>(b:&'a [u8],t:Expected,h:usize)->(o:Option<&'a [u8]>)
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


pub fn two<'a>(b:&'a [u8],t:Expected,p:usize)->(o:Option<&'a [u8]>)
    requires p<2,t.names.len()>=129,
    ensures o.is_some() ==> b@==logic_args(t,p as int,o.unwrap()@),
{
    let q=atom(b,t,p)?;
    let end=atom(q,t,1-p)?;
    finish(end)
}

pub fn sound_scan(b:&[u8],t:Expected,s:&Input,j:usize)->(ok:Option<()>)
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

pub fn triple(l:&Line,k:usize)->(j:usize)
    requires k<64,l.c.len()==65,l.c@[k as int]<2,
    ensures j==inputs(line(l,true),k as int),j==inputs(line(l,false),k as int),j<8,
{
    4*bit(l.x,k)+2*bit(l.y,k)+l.c[k] as usize
}

fn witness(b:&[u8],t:Expected,s:&Input,k:usize,x:u64,y:u64,z:u64)->(ok:Option<()>)
    requires k<=64,t.names.len()>=129,s.sub.len()==132,wiring(path(s,x,y,z),slots(s)),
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
    assert(v.after==line(l,s.sub@[131]));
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
    &&& v==build(r.left,r.right,r.third,r.original!=GraphOp::Mulq)
    &&& slots(b)==word_table(v.words)
    &&& bodies(t,i,r.left,r.right,r.third,r.original!=GraphOp::Mulq)
    &&& match r.original {
        GraphOp::Dot=> b.op==9 && r.third==0 && r.z==Operand::Literal(0),
        GraphOp::Spin=>b.op==10,
        GraphOp::Mulq=>b.op==33,
        _=>false,
    }
    &&& operand_value(r.x,p)==Some(r.left) && operand_value(r.y,p)==Some(r.right)
    &&& operand_value(r.z,p)==Some(r.third)
    &&& b.value==r.result && component(v)==r.result as i64 as int
    &&& (r.original==GraphOp::Dot ==> component(v)==omega64mm0_core::columns::division::hamilton::dot(v.x,v.y))
    &&& forall |j:int| 0<=j<132 ==> omega64mm0_core::columns::result(#[trigger] v.words[j])
}
pub fn check(t:Expected,i:usize,r:&Row,b:&Input,mmb:&[u8],n:usize,Ghost(p):Ghost<Seq<u64>>)->(ok:bool)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,canonical_text(t),
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,mmb@,n),
        exists |a:Seq<u8>| #[trigger] denotes(a,p,*r),
    ensures ok ==> ok_row(t,i as int,*r,p,b),
{

    match r.original {
        GraphOp::Dot=>if b.op!=9 || r.third!=0 {return false;},
        GraphOp::Spin=>if b.op!=10 {return false;},
        GraphOp::Mulq=>if b.op!=33 {return false;},
        _=>return false,
    }
    if both(t,i,b,r.left,r.right,r.third).is_none(){return false;}
    proof {
        let v=path(b,r.left,r.right,r.third);
        from_pair(t.source.0@,mmb@,n,t,i as int,slots(b),v,b.value);
        let c=r.original!=GraphOp::Mulq;
        let a=omega64mmx_core::arithmetic_question::hamilton(r.left,r.right,r.third,c);
        assert(component(v)==a);
        assert(r.result==a as u64);
        omega64mmx_core::arithmetic_question::component_columns(r.left,r.right,r.third,c);
        let decoded=b.value;
        let parsed_value=r.result;
        assert(decoded==parsed_value) by(bit_vector)
            requires decoded as i64==parsed_value as i64;
    }
    true
}

pub fn decode(t:Expected,i:usize,row:&Row)->(out:Option<Input>)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,
    ensures out.is_some() ==> out.unwrap().slots.len()==20 && out.unwrap().words.len()==132 && out.unwrap().sub.len()==132,
{
    let slots=crate::clock::read_slots(t,i)?;
    let op=match row.original {
        GraphOp::Dot=>9u8,GraphOp::Spin=>10u8,GraphOp::Mulq=>33u8,_=>return None,
    };
    let mut words=Vec::new();
    let mut sub=Vec::new();
    let mut value=0u64;
    let mut a=0u64;
    while a<4
        invariant a<=4,slots.len()==20,words.len()==33*a,sub.len()==words.len(),
        decreases 4-a,
    {
        let j=a^row.third;
        if j>=4 {return None;}
        let f=factor(row.left,a);
        let raw_y=(row.right>>(16*(3-j)))%65536;
        let mut k=16usize;
        let mut acc=0u64;
        while k>0
            invariant k<=16,slots.len()==20,words.len()==33*a+2*(16-k),sub.len()==words.len(),
            decreases k,
        {
            k-=1;
            let x=crate::clock::reconstruct(&slots,acc,acc,0)?;
            let delta=if bit(raw_y,k)==0 {0u64} else {f};
            let y=crate::clock::reconstruct(&slots,x.z,delta,if k==15 {8} else {0})?;
            acc=y.z;
            words.push(x);
            words.push(y);
            sub.push(false);
            sub.push(k==15);
        }
        let rev=a!=0 && j!=0 && (a==j || (a==2 && j==1) || (a==3 && j==2) || (a==1 && j==3));
        let minus=rev!=(op!=33 && a!=0);
        let l=crate::clock::reconstruct(&slots,value,acc,if minus {8} else {0})?;
        value=l.z;
        words.push(l);
        sub.push(minus);
        a+=1;
    }
    Some(Input{slots,words,value,sub,op})
}
}

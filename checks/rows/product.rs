use vstd::prelude::*;
use omega64mm0_core::{verify_strict,GENESIS,reference,text::{Expected,canonical_text,same_text}};
use omega64mm0_core::columns::inline_product::{Wiring,pair,from_pair,bodies,build,active,table};
use omega64mmx_core::arithmetic_question::{GraphOp,Operand,unique_identity,operand_value};
use omega64mmx_core::arithmetic_source::{Row,parse,parsed,parsed_row,denotes};
verus! {
pub open spec fn exact(r:Row,p:Seq<u64>,x:u64,y:u64,z:u64)->bool {
    &&& r.original==GraphOp::Times && r.z==Operand::Literal(0)
    &&& operand_value(r.x,p)==Some(x) && operand_value(r.y,p)==Some(y)
    &&& z==((x as int)*(y as int))%18446744073709551616int
    &&& r.result==z
}


use omega64mm0_core::columns::{high,digit,call_text,logic_args,args_text};
use omega64mm0_core::columns::inline_product::{shape,index,connected,connection,slot,entries,local,add,bits,summand};
pub struct Input {
    pub slots:Vec<u8>,
    pub steps:Vec<u64>,
    pub flags:Vec<Vec<u8>>,
    pub value:u64,
}
pub open spec fn slots(b:&Input)->Seq<int> {
    Seq::new(b.slots@.len(),|j:int| if b.slots@[j]==4 {-1int} else {b.slots@[j] as int})
}
pub open spec fn path(b:&Input,x:u64,y:u64)->Wiring {
    Wiring{x,y,value:b.value,subtotal:b.steps@,
        carry:Seq::new(b.flags@.len(),|k:int|Seq::new(b.flags@[k]@.len(),|j:int|b.flags@[k]@[j] as int))}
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

fn wire(b:&Input,x:u64,y:u64)->(ok:bool)
    requires shape(slots(b)),
    ensures ok ==> connected(path(b,x,y),slots(b)),
{
    if b.steps.len()!=65 || b.steps[0]!=0 || b.flags.len()!=64 {return false;}
    let ghost s=slots(b);
    let ghost w=path(b,x,y);
    let mut seen=[false;16];
    let mut k=0usize;
    while k<64
        invariant k<=64,b.steps.len()==65,b.steps[0]==0,b.flags.len()==64,
            w==path(b,x,y),s==slots(b),shape(s),
            forall |h:int| 0<=h<k ==> (#[trigger] w.carry[h]).len()==65-h && w.carry[h][0]==0,
            forall |h:int,i:int| 0<=h<k && 0<=i<64-h ==> #[trigger] connection(w,s,h,i),
            forall |j:int| 0<=j<16 && #[trigger] seen@[j] ==> exists |h:int,i:int|
                0<=h<k && 0<=i<64-h && #[trigger] index(w,h,i)==j,
        decreases 64-k,
    {
        let c=&b.flags[k];
        if c.len()!=65-k || c[0]!=0 {return false;}
        assert(w.carry[k as int].len()==65-k && w.carry[k as int][0]==0);
        let v=bit(y,k);
        let mut i=0usize;
        while i<64-k
            invariant k<64,i<=64-k,v==digit(y as int,k as int),v<2,
                b.steps.len()==65,w==path(b,x,y),s==slots(b),shape(s),
                b.flags.len()==64,c==&b.flags@[k as int],c.len()==65-k,
                forall |l:int| 0<=l<i ==> #[trigger] connection(w,s,k as int,l),
                forall |j:int| 0<=j<16 && #[trigger] seen@[j] ==> exists |h:int,l:int|
                  0<=h<=k && 0<=l<64-h && #[trigger] index(w,h,l)==j,
            decreases 64-k-i,
        {
            if c[i]>1 {return false;}
            let j=8*bit(x,i)+4*v+2*bit(b.steps[k],i)+c[i] as usize;
            let p=b.slots[j];
            let z=if i==0 {bit(b.value,k)} else {bit(b.steps[k+1],i-1)};
            if p>=4 || p%2!=c[i+1] || (p/2) as usize!=z {return false;}
            assert(index(w,k as int,i as int)==j);
            assert(connection(w,s,k as int,i as int));
            seen[j]=true;
            i+=1;
        }
        k+=1;
    }
    let mut j=0usize;
    while j<16
        invariant j<=16,shape(s),s==slots(b),
            forall |p:int| 0<=p<j && #[trigger] s[p]>=0 ==> seen@[p],
        decreases 16-j,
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

fn four<'a>(b:&'a [u8],t:Expected,j:usize,y:usize,p:u8,k:usize)->(o:Option<&'a [u8]>)
    requires k<=4,j<16,y<2,p<4,t.names.len()>=129,
    ensures o.is_some() ==> b@==args_text(t,local(j as int,y as int,p as int),1,k as int,o.unwrap()@),
    decreases 4-k,
{
    let ghost w=local(j as int,y as int,p as int);
    proof {
        reveal_with_fuel(high,2);
        assert(omega64mm0_core::columns::outputs(w,1)==p);
    }
    if k==4 {finish(b)} else {
        let tail=atom(b,t,if k==p as usize {0}else{1})?;
        let end=four(tail,t,j,y,p,k+1)?;
        Some(end)
    }
}

fn branch<'a>(b:&'a [u8],t:Expected,j:usize,y:usize,p:u8)->(o:Option<&'a [u8]>)
    requires j<16,y<2,p<4,t.names.len()>=129,
    ensures o.is_some() ==> b@==add(t,j as int,y as int,p as int,o.unwrap()@),
{
    let rest=start(b,t,113+4*(j/2%2)+2*y+j%2)?;
    four(rest,t,j,y,p,0)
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
    let end=if j<16 && s.slots[j]!=4 {
        let p=s.slots[j];
        assert(slots(s)[j as int]==p);
        let rest=start(b,t,5+j/4)?;
        let right=branch(rest,t,j,0,p)?;
        let close=branch(right,t,j,1,p)?;
        let next=finish(close)?;
        assert(b@==slot(t,j as int,p as int,next@));
        next
    } else {atom(b,t,0)?};
    sound_scan(end,t,s,j+1)?;
    Some(())
}

fn witness(b:&[u8],t:Expected,s:&Input,k:usize,x:u64,y:u64)->(ok:Option<()>)
    requires k<=64,t.names.len()>=129,s.steps.len()==65,
    ensures ok.is_some() ==> b@==bits(t,path(s,x,y),s.value,k as int),
    decreases 64-k,
{
    if k==64 {
        if b.len()!=1 || b[0]!=41 {return None;}
        assert(ext_equal(b@,seq![41u8]));
        return Some(());
    }
    let a=bit(s.steps[k],0);
    let v=if bit(x,0)==1 && bit(y,k)==1 {1usize} else {0usize};
    let id=89+4*a+2*v;
    let p=bit(s.value,k);
    let out=start(b,t,id)?;
    let q=atom(out,t,p)?;
    let end=atom(q,t,1-p)?;
    let next=finish(end)?;
    witness(next,t,s,k+1,x,y)?;
    assert(id==89+summand(path(s,x,y),k as int));
    assert(out@==logic_args(t,p as int,next@));
    Some(())
}

fn both(t:Expected,i:usize,b:&Input,x:u64,y:u64)->(ok:Option<()>)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,
    ensures ok.is_some() ==> pair(t,i as int,slots(b),path(b,x,y),b.value),
{
    if b.slots.len()!=16 {return None;}
    let mut j=0;
    while j<16
        invariant j<=16,b.slots.len()==16,
            forall |h:int| 0<=h<j ==> #[trigger] b.slots@[h]<=4,
        decreases 16-j,
    {
        if b.slots[j]>4 {return None;}
        j+=1;
    }
    assert forall |h:int| 0<=h<16 implies -1<= #[trigger] slots(b)[h]<4 by {
        assert(b.slots@[h]<=4);
    }
    if !wire(b,x,y) {return None;}
    let w=start(t.rows[2*i].0,t,2)?;
    let s=start(t.rows[2*i+1].0,t,2)?;
    witness(w,t,b,0,x,y)?;
    sound_scan(s,t,b,0)?;
    Some(())
}

pub open spec fn ok_row(t:Expected,i:int,r:Row,p:Seq<u64>,b:&Input)->bool {
    &&& pair(t,i,slots(b),path(b,r.left,r.right),b.value)
    &&& active(path(b,r.left,r.right),build(r.left,r.right))
    &&& slots(b)==table(build(r.left,r.right)) && bodies(t,i,r.left,r.right)
    &&& slots(b)[1]== -1 && slots(b)[3]== -1 && slots(b)[9]== -1 && slots(b)[11]== -1
    &&& exact(r,p,r.left,r.right,b.value)
    &&& b.value==r.result
}
pub fn check(t:Expected,i:usize,r:&Row,b:&Input,mmb:&[u8],n:usize,Ghost(p):Ghost<Seq<u64>>)->(ok:bool)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,canonical_text(t),
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,mmb@,n),
        exists |a:Seq<u8>| #[trigger] denotes(a,p,*r),
    ensures ok ==> ok_row(t,i as int,*r,p,b),
{
        if !matches!(r.original,GraphOp::Times) {return false;}
        if both(t,i,b,r.left,r.right).is_none(){return false;}
        proof {
            from_pair(t.source.0@,mmb@,n,t,i as int,slots(b),path(b,r.left,r.right),b.value);
            assert(exact(*r,p,r.left,r.right,b.value));
        }
        true
}

fn product_slots(t:Expected,i:usize)->(s:Option<Vec<u8>>)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,
    ensures s.is_some() ==> s.unwrap().len()==16,
{
    let mut b=start(t.rows[2*i+1].0,t,2)?;
    let mut out=Vec::new();
    let mut j=0usize;
    while j<16
        invariant j<=16,out.len()==j,t.names.len()>=129,
        decreases 16-j,
    {
        if let Some(tail)=atom(b,t,0) {
            out.push(4u8);
            b=tail;
        } else {
            let rest=start(b,t,5+j/4)?;
            let mut p=0u8;
            loop
                invariant p<4,j<16,t.names.len()>=129,
                decreases 4-p,
            {
                if let Some(tail)=branch(rest,t,j,0,p) {
                    b=finish(branch(tail,t,j,1,p)?)?;
                    break;
                }
                if p==3 {return None;}
                p+=1;
            }
            out.push(p);
        }
        j+=1;
    }
    Some(out)
}

pub fn decode(t:Expected,i:usize,row:&Row)->(out:Option<Input>)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,
    ensures out.is_some() ==> out.unwrap().slots.len()==16 && out.unwrap().steps.len()==65 && out.unwrap().flags.len()==64,
{
    let slots=product_slots(t,i)?;
    let mut steps=Vec::new();
    let mut flags=Vec::new();
    let mut value=0u64;
    let mut prior=0u64;
    steps.push(prior);
    let mut k=0usize;
    while k<64
        invariant k<=64,slots.len()==16,steps.len()==k+1,flags.len()==k,
        decreases 64-k,
    {
        let y=bit(row.right,k);
        let mut word=0u64;
        let mut carry=0u8;
        let mut c=Vec::new();
        c.push(carry);
        let mut h=0usize;
        while h<64-k
            invariant k<64,h<=64-k,slots.len()==16,carry<2,y<2,
            decreases 64-k-h,
        {
            let j=8*bit(row.left,h)+4*y+2*bit(prior,h)+carry as usize;
            let p=slots[j];
            if p>=4 {return None;}
            carry=p%2;
            c.push(carry);
            word|=((p/2) as u64)<<h;
            h+=1;
        }
        value|=(word&1u64)<<k;
        prior=word>>1;
        steps.push(prior);
        flags.push(c);
        k+=1;
    }
    Some(Input{slots,steps,flags,value})
}
}

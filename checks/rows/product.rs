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
use omega64mm0_core::{columns as kernel,conversion::Definition,file};
use omega64mm0_core::columns::inline_product::{response,visited};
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
pub open spec fn meet_id(j:int)->int {5+j/4}
pub open spec fn add_id(j:int,b:int)->int {113+4*(j/2%2)+2*b+j%2}
pub open spec fn selected_branch(j:int)->int {if j/4==3 {1int} else {0int}}

pub open spec fn expanded_slot(t:Expected,d:Seq<Definition>,j:int,p:int)->bool {
    let b=selected_branch(j);
    &&& file::definition_at(t,d,meet_id(j)-3)
    &&& kernel::head(d,meet_id(j))==Some(b as usize)
    &&& file::definition_at(t,d,add_id(j,0)-3)
    &&& file::definition_at(t,d,add_id(j,1)-3)
    &&& kernel::head(d,add_id(j,0))==Some(kernel::expected_slot(add_id(j,0)) as usize)
    &&& kernel::head(d,add_id(j,1))==Some(kernel::expected_slot(add_id(j,1)) as usize)
    &&& kernel::head(d,add_id(j,b))==Some(p as usize)
}

proof fn expand_slot(t:Expected,d:Seq<Definition>,j:int,p:int)
    requires kernel::fixed_library(t,d),0<=j<16,p==response(j),
    ensures expanded_slot(t,d,j,p),
{
    let a=add_id(j,0);
    let b=add_id(j,1);
    assert(113<=a<b<121);
    assert(file::definition_at(t,d,meet_id(j)-3));
    assert(file::definition_at(t,d,a-3));
    assert(file::definition_at(t,d,b-3));
    assert(kernel::expected_slot(add_id(j,selected_branch(j)))==p);
}

pub open spec fn expanded_cell(t:Expected,d:Seq<Definition>,w:Wiring,s:Seq<int>,k:int,j:int)->bool {
    let id=index(w,k,j);
    &&& connection(w,s,k,j) && expanded_slot(t,d,id,s[id])
    &&& 0<=w.carry[k][j]<2 && 0<=w.carry[k][j+1]<2
}

// Successive half-open intervals enumerate the cells and flags by stage.
pub open spec fn cell_offset(k:nat)->nat
    decreases k,
{
    if k==0 {0} else {cell_offset((k-1) as nat)+(65-k) as nat}
}

pub open spec fn flag_offset(k:nat)->nat { cell_offset(k)+k }

pub open spec fn dimensions(w:Wiring)->bool {
    &&& w.subtotal.len()==65 && w.carry.len()==64
    &&& cell_offset(0)==0 && cell_offset(64)==2080
    &&& flag_offset(0)==0 && flag_offset(64)==2144
    &&& forall |k:int| 0<=k<64 ==> (#[trigger] w.carry[k]).len()==65-k
        && w.carry[k][0]==0
        && cell_offset((k+1) as nat)==cell_offset(k as nat)+(64-k)
        && flag_offset((k+1) as nat)==flag_offset(k as nat)+w.carry[k].len()
}

proof fn measure(w:Wiring,s:Seq<int>)
    requires connected(w,s),
    ensures dimensions(w),
{
    assert(cell_offset(64)==2080) by(compute);
    assert forall |k:int| 0<=k<64 implies (#[trigger] w.carry[k]).len()==65-k
        && w.carry[k][0]==0
        && cell_offset((k+1) as nat)==cell_offset(k as nat)+(64-k)
        && flag_offset((k+1) as nat)==flag_offset(k as nat)+w.carry[k].len() by {
        assert(cell_offset((k+1) as nat)==cell_offset(k as nat)+(64-k));
    }
}

pub open spec fn expanded_product(t:Expected,d:Seq<Definition>,i:int,w:Wiring,s:Seq<int>,z:u64)->bool {
    &&& pair(t,i,s,w,z) && bodies(t,i,w.x,w.y)
    &&& file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1)
    &&& z==w.value && z==((w.x as int)*(w.y as int))%18446744073709551616int
    &&& active(w,build(w.x,w.y)) && dimensions(w)
    &&& shape(s) && s[1]== -1 && s[3]== -1 && s[9]== -1 && s[11]== -1
    &&& expanded_activity(t,d,w,s)
    &&& forall |k:int| 0<=k<64 ==>
        #[trigger] kernel::head(d,89+summand(w,k))==Some(digit(z as int,k) as usize)
        && file::definition_at(t,d,86+summand(w,k))
}

pub open spec fn expanded_activity(t:Expected,d:Seq<Definition>,w:Wiring,s:Seq<int>)->bool {
    &&& forall |j:int| 0<=j<16 ==> (#[trigger] s[j]>=0 <==> visited(w,j))
    &&& forall |j:int| 0<=j<16 && s[j]>=0 ==> #[trigger] expanded_slot(t,d,j,s[j])
    &&& forall |k:int,j:int| 0<=k<64 && 0<=j<64-k ==> #[trigger] expanded_cell(t,d,w,s,k,j)
}

proof fn expand_activity(t:Expected,d:Seq<Definition>,w:Wiring,b:Wiring,s:Seq<int>)
    requires kernel::fixed_library(t,d),connected(w,s),s==table(b),
    ensures expanded_activity(t,d,w,s),
{
    assert forall |j:int| 0<=j<16 implies (#[trigger] s[j]>=0 <==> visited(w,j)) by {
        if s[j]>=0 {assert(visited(w,j));}
        if visited(w,j) {
            let (k,i)=choose |k:int,i:int| 0<=k<64 && 0<=i<64-k && #[trigger] index(w,k,i)==j;
            assert(connection(w,s,k,i));
        }
        assert(s[j]==table(b)[j]);
    }
    assert forall |j:int| 0<=j<16 && s[j]>=0 implies #[trigger] expanded_slot(t,d,j,s[j]) by {
        assert(s[j]==response(j));
        expand_slot(t,d,j,s[j]);
    }
    assert forall |k:int,j:int| 0<=k<64 && 0<=j<64-k implies
        #[trigger] expanded_cell(t,d,w,s,k,j) by {
        assert(connection(w,s,k,j));
        if j>0 {assert(connection(w,s,k,j-1));}
        else {assert(w.carry[k][0]==0);}
        assert(expanded_slot(t,d,index(w,k,j),s[index(w,k,j)]));
    }
}

proof fn expand_product_witness(t:Expected,d:Seq<Definition>,w:Wiring,s:Seq<int>,z:u64)
    requires kernel::fixed_library(t,d),connected(w,s),z==w.value,
        forall |j:int| 0<=j<16 && s[j]>=0 ==> #[trigger] s[j]==response(j),
    ensures forall |k:int| 0<=k<64 ==>
        #[trigger] kernel::head(d,89+summand(w,k))==Some(digit(z as int,k) as usize)
        && file::definition_at(t,d,86+summand(w,k)),
{
    assert forall |k:int| 0<=k<64 implies
        #[trigger] kernel::head(d,89+summand(w,k))==Some(digit(z as int,k) as usize)
        && file::definition_at(t,d,86+summand(w,k)) by {
        let id=index(w,k,0);
        assert(w.carry[k][0]==0 && connection(w,s,k,0));
        assert(s[id]==response(id));
        assert(summand(w,k)==4*(id/2%2)+2*selected_branch(id));
        assert(digit(z as int,k)==kernel::sum_wire(summand(w,k)));
        assert(file::definition_at(t,d,86+summand(w,k)));
    }
}

pub proof fn product_from_checked(t:Expected,m:Seq<u8>,d:Seq<Definition>,i:int,w:Wiring,s:Seq<int>,z:u64)
    requires reference::established(GENESIS@),canonical_text(t),kernel::fixed_library(t,d),
        omega64mm0_core::checked(t.source.0@,m,t.rows.len()),pair(t,i,s,w,z),
    ensures expanded_product(t,d,i,w,s,z),
{
    from_pair(t.source.0@,m,t.rows.len(),t,i,s,w,z);
    let b=build(w.x,w.y);
    assert(file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1));
    measure(w,s);
    expand_activity(t,d,w,b,s);
    assert forall |j:int| 0<=j<16 && s[j]>=0 implies #[trigger] s[j]==response(j) by {
        assert(s[j]==table(b)[j]);
    }
    expand_product_witness(t,d,w,s,z);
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

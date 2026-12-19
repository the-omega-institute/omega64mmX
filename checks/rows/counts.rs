use vstd::prelude::*;
use vstd::bits::nat_count_ones;
use omega64mm0_core::{GENESIS,reference,text::{Expected,canonical_text}};
use omega64mm0_core::columns::{high,digit,inputs};
use omega64mm0_core::columns::division::{visits,shape,bits,bit_id,choice,counts::*};
use omega64mmx_core::arithmetic_question::{GraphOp,Operand,operand_value,count_value,count_word};
use omega64mmx_core::arithmetic_source::{Row,denotes};
use crate::hj::{Input,slots,line,check_line,bit,start,two,triple,sound_scan};
#[cfg(verus_keep_ghost)]
use omega64mm0_core::{columns as kernel,conversion::Definition,file};
verus! {
pub open spec fn path(b:&Input,x:u64)->Path {
    Path{x,op:b.op as u64,words:Seq::new(b.words@.len(),|k:int|line(&b.words@[k],b.sub@[k]))}
}
fn links(b:&Input,x:u64)->(ok:bool)
    requires shape(slots(b)),
    ensures ok ==> wiring(path(b,x),slots(b)) && b.sub.len()==b.words.len(),
{
    let n=b.words.len();
    let sub=b.op==6;
    if b.sub.len()!=n || (b.op!=4 && b.op!=6 && b.op!=17) ||
        (b.op==17 && x>=64) || n!=(if sub {30usize} else if b.op==4 {64usize}else{3usize}) {return false;}
    let ghost v=path(b,x);
    let ghost w=v.words;
    let ghost s=slots(b);
    let mut seen=[false;20];
    let mut i=0usize;
    while i<n
        invariant i<=n,n==b.words.len(),b.sub.len()==n,w==v.words,s==slots(b),shape(s),
            v==path(b,x),n==size(v.op),sub==(v.op==6),v.op==4 || sub || (v.op==17 && x<64),
            forall |k:int| 0<=k<i ==> #[trigger] wire(v,s,k),
            forall |j:int| 0<=j<20 && #[trigger] seen@[j] ==>
                exists |k:int| 0<=k<i && (visits(#[trigger] w[k],j)
                    || (v.op==6 && union_id(x,k)==j)),
        decreases n-i,
    {
        let l=&b.words[i];
        let left=if i>0 {b.words[i-1].z} else if sub {30u64} else {0u64};
        if l.x!=left || b.sub[i]!=sub {return false;}
        let ghost prior=seen@;
        if sub {
            let j=16+2*bit(x,2*i)+bit(x,2*i+1);
            if b.slots[j]==4 || b.slots[j] as u64!=l.y {return false;}
            assert(union_id(x,i as int)==j);
            seen[j]=true;
        } else {
            let j=if b.op==4 {i}else{i+3};
            if bit(x,j) as u64!=l.y {return false;}
        }
        let ghost union_seen=seen@;
        if !check_line(l,sub,b,&mut seen) {return false;}
        assert(w[i as int]==line(l,sub));
        assert(wire(v,s,i as int));
        assert forall |j:int| 0<=j<20 && #[trigger] seen@[j] implies
            exists |k:int| 0<=k<i+1 && (visits(#[trigger] w[k],j)
                    || (v.op==6 && union_id(x,k)==j)) by {
            if prior[j] {
                let k=choose |k:int| 0<=k<i && (visits(#[trigger] w[k],j)
                    || (v.op==6 && union_id(x,k)==j));
                assert(0<=k<i+1 && (visits(w[k],j) || (v.op==6 && union_id(x,k)==j)));
            } else {
                if union_seen[j] {assert(v.op==6 && union_id(x,i as int)==j);}
                else {assert(visits(w[i as int],j));}
                assert(visits(w[i as int],j) || (v.op==6 && union_id(x,i as int)==j));
            }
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
    assert forall |j:int| 0<=j<20 && #[trigger] s[j]>=0 implies
        exists |k:int| 0<=k<size(v.op) && (visits(#[trigger] v.words[k],j)
            || (v.op==6 && union_id(v.x,k)==j)) by {
        assert(seen@[j]);
        let k=choose |k:int| 0<=k<i && (visits(#[trigger] w[k],j)
                    || (v.op==6 && union_id(x,k)==j));
        assert(0<=k<size(v.op) && (visits(v.words[k],j)
            || (v.op==6 && union_id(v.x,k)==j)));
    }
    assert(wiring(v,s));
    true
}
fn witness(b:&[u8],t:Expected,s:&Input,k:usize,x:u64)->(ok:Option<()>)
    requires k<=64,t.names.len()>=129,s.sub.len()==s.words.len(),wiring(path(s,x),slots(s)),
    ensures ok.is_some() ==> b@==bits(t,last(path(s,x)),s.value,k as int),
    decreases 64-k,
{
    if k==64 {
        if b.len()!=1 || b[0]!=41 {return None;}
        assert(ext_equal(b@,seq![41u8]));
        return Some(());
    }
    let ghost v=last(path(s,x));
    let n=s.words.len();
    let l=&s.words[n-1];
    assert(wire(path(s,x),slots(s),n-1));
    assert(v.after==line(l,s.sub@[n-1]));
    assert(v.after.flags[k as int]<2);
    assert(l.c@[k as int]<2);
    let id=89+triple(l,k);
    let p=bit(s.value,k);
    assert(id==bit_id(v,k as int) && p==choice(v,s.value,k as int));
    let out=start(b,t,id)?;
    let next=two(out,t,p)?;
    witness(next,t,s,k+1,x)?;
    Some(())
}

fn both(t:Expected,i:usize,b:&Input,x:u64)->(ok:Option<()>)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,
    ensures ok.is_some() ==> pair(t,i as int,slots(b),path(b,x),b.value),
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
    if !links(b,x) {return None;}
    let w=start(t.rows[2*i].0,t,2)?;
    let s=start(t.rows[2*i+1].0,t,2)?;
    witness(w,t,b,0,x)?;
    sound_scan(s,t,b,0)?;
    Some(())
}




proof fn part(x:u64,i:int)
    requires 0<=i<=64,
    ensures 0<=high(x as int,i)<=x,
    decreases i,
{
    if i>0 {part(x,i-1);}
}

proof fn split(x:u64)
    ensures nat_count_ones(x as nat)==x%2+nat_count_ones((x/2) as nat),
{
    reveal(nat_count_ones);
}

proof fn sum_bits(x:u64,op:u64,k:int)
    requires (op==4 || (op==17 && x<64)),0<=k<=size(op),
    ensures tally(op,x,k)+nat_count_ones(high(x as int,k+if op==4 {0int}else{3int}) as nat)
        ==nat_count_ones((if op==4 {x} else {x>>3u32}) as nat),
    decreases k,
{
    let i=k+if op==4 {0int} else {3int};
    if k>0 {
        sum_bits(x,op,k-1);
        part(x,i-1);
        let w=high(x as int,i-1) as u64;
        split(w);
        assert(high(x as int,i)==w/2);
    } else if op==17 {
        reveal_with_fuel(high,4);
        assert(x>>3u32==x/2/2/2) by(bit_vector);
    }
}

spec fn mask(w:u64)->u64 {
    (w | (w>>1u32)) & 0x0555555555555555u64
}

proof fn next(w:u64)
    requires w<1152921504606846976u64,
    ensures mask(w)/2/2==mask(w/4), (mask(w)/2)%2==0,
        mask(w)%2==if w%4==0 {0int} else {1int},
{
    assert(((w | (w>>1u32)) & 0x0555555555555555u64)/2/2==
        (((w/4) | ((w/4)>>1u32)) & 0x0555555555555555u64)) by(bit_vector)
        requires w<1152921504606846976u64;
    assert((((w | (w>>1u32)) & 0x0555555555555555u64)/2)%2==0 &&
        ((w | (w>>1u32)) & 0x0555555555555555u64)%2==
        if w%4==0 {0u64} else {1u64}) by(bit_vector);
}

proof fn eyes(x:u64,k:int)
    requires 0<=k<=30,
    ensures tally(6,x,k)+nat_count_ones(mask(x) as nat)==k+
        nat_count_ones(mask(high((x%1152921504606846976u64) as int,2*k) as u64) as nat),
        high(x as int,2*k)%4==high((x%1152921504606846976u64) as int,2*k)%4 || k==30,
    decreases k,
{
    let a=x%1152921504606846976u64;
    if k==0 {
        assert(((x | (x>>1u32)) & 0x0555555555555555u64)==
            ((a | (a>>1u32)) & 0x0555555555555555u64)) by(bit_vector)
            requires a==x%1152921504606846976u64;
    } else {
        eyes(x,k-1);
        part(a,2*k-2);
        let w=high(a as int,2*k-2) as u64;
        next(w);
        split(mask(w));
        split(mask(w)/2);
        assert(high(a as int,2*k)==w/4) by {reveal_with_fuel(high,3);}
    }
    if k<30 {
        residue(x,2*k);
    }
}
proof fn residue(x:u64,i:int)
    requires 0<=i<=58,
    ensures high(x as int,i)%4==high((x%1152921504606846976u64) as int,i)%4,
{
    let a=x%1152921504606846976u64;
    let j=i as usize;
    crate::hj::shift_high(x,j);
    crate::hj::shift_high(a,j);
    assert((x>>j)%4==(a>>j)%4) by(bit_vector)
        requires j<=58,a==x%1152921504606846976u64;
}

pub proof fn equality(op:GraphOp,x:u64,tag:u64)
    requires (op==GraphOp::Eyes && tag==6) || (op==GraphOp::Count && tag==4)
        || (op==GraphOp::Shell && tag==17 && x<64),
    ensures tally(tag,x,size(tag))==count_value(op,x),
{
    assert(nat_count_ones(0nat)==0) by(compute);
    if op==GraphOp::Eyes {
        eyes(x,30);
        let a=x%1152921504606846976u64;
        crate::hj::shift_high(a,60);
        assert(a>>60usize==0) by(bit_vector) requires a<1152921504606846976u64;
        assert(mask(0)==0) by(compute_only);
    } else {
        sum_bits(x,tag,size(tag));
        if tag==4 {
            crate::hj::shift_high(x,63);
            assert((x>>63usize)/2==0) by(bit_vector);
            assert(high(x as int,64)==0);
        } else {
            crate::hj::shift_high(x,6);
            assert(x>>6usize==0) by(bit_vector) requires x<64;
        }
    }
}

pub open spec fn ok_row(t:Expected,i:int,r:Row,p:Seq<u64>,b:&Input)->bool {
    let v=path(b,r.left);
    &&& pair(t,i,slots(b),v,b.value)
    &&& v==build(v.op,r.left) && slots(b)==table(v)
    &&& bodies(t,i,v.op,r.left)
    &&& match r.original {
        GraphOp::Count=>b.op==4,GraphOp::Eyes=>b.op==6,GraphOp::Shell=>b.op==17,_=>false
    }
    &&& operand_value(r.x,p)==Some(r.left)
    &&& r.y==Operand::Literal(0) && r.z==Operand::Literal(0)
    &&& b.value==r.result && tally(v.op,r.left,size(v.op))==count_value(r.original,r.left)
    &&& forall |k:int| 0<=k<size(v.op) ==> omega64mm0_core::columns::result(#[trigger] v.words[k])
        && v.words[k].flags[64]==0 && v.words[k].value==
          tally(v.op,r.left,k+1)+(if v.op==6 {29-k}else{0int})
}
// The first sixteen slots name add/sub pairs. The last four name union
// definitions used by eyes. Unvisited slots must remain empty.
pub open spec fn sound_id(j:int)->int {
    if j<16 {113+j} else {9+j-16}
}

pub open spec fn expanded_count(t:Expected,d:Seq<Definition>,i:int,p:Path,s:Seq<int>,z:u64)->bool {
    &&& pair(t,i,s,p,z) && bodies(t,i,p.op,p.x)
    &&& p==build(p.op,p.x) && s==table(p) && domain(p.op,p.x)
    &&& z==tally(p.op,p.x,size(p.op))
    &&& file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1)
    &&& forall |j:int| 0<=j<20 ==> (#[trigger] s[j]>=0 <==> touched(p,j))
    &&& forall |j:int| 0<=j<20 && s[j]>=0 ==>
        #[trigger] kernel::head(d,sound_id(j))==Some(s[j] as usize)
        && file::definition_at(t,d,sound_id(j)-3)
    &&& forall |k:int| 0<=k<size(p.op) ==> kernel::result(#[trigger] p.words[k])
        && p.words[k].flags[64]==0 && p.words[k].value==balance(p.op,p.x,k+1)
        && kernel::links(p.words[k])
        && (forall |j:int| 0<=j<64 ==> #[trigger] kernel::encoded(p.words[k],j))
    &&& forall |j:int| 0<=j<64 ==>
        #[trigger] kernel::head(d,bit_id(last(p),j))==Some(digit(z as int,j) as usize)
        && file::definition_at(t,d,bit_id(last(p),j)-3)
}

pub proof fn count_from_checked(t:Expected,m:Seq<u8>,d:Seq<Definition>,i:int,p:Path,s:Seq<int>,z:u64)
    requires reference::established(GENESIS@),canonical_text(t),kernel::fixed_library(t,d),
        file::accepted(m,t),omega64mm0_core::checked(t.source.0@,m,t.rows.len()),pair(t,i,s,p,z),
    ensures expanded_count(t,d,i,p,s,z),
{
    from_pair(t.source.0@,m,t.rows.len(),t,i,s,p,z);
    assert(file::conclusion(t,d,2*i) && file::conclusion(t,d,2*i+1));
    assert forall |j:int| 0<=j<20 implies (#[trigger] s[j]>=0 <==> touched(p,j)) by {
        assert(s[j]==table(p)[j]);
    }
    assert forall |j:int| 0<=j<20 && s[j]>=0 implies
        #[trigger] kernel::head(d,sound_id(j))==Some(s[j] as usize)
        && file::definition_at(t,d,sound_id(j)-3) by {
        assert(s[j]==table(p)[j]);
        assert(s[j]==kernel::division::construct::entry(j));
        if j<16 { assert((sound_id(j)-113)%8==j%8); }
        else { assert(reference::logic_wire(sound_id(j))==s[j]); }
        assert(file::definition_at(t,d,sound_id(j)-3));
    }
    assert forall |k:int| 0<=k<size(p.op) implies kernel::result(#[trigger] p.words[k])
        && p.words[k].flags[64]==0 && p.words[k].value==balance(p.op,p.x,k+1)
        && kernel::links(p.words[k])
        && (forall |j:int| 0<=j<64 ==> #[trigger] kernel::encoded(p.words[k],j)) by {
        assert(p.words[k]==build(p.op,p.x).words[k]);
        kernel::all_inputs(balance(p.op,p.x,k) as u64,amount(p.op,p.x,k) as u64,p.op==6);
    }
    let w=p.words[size(p.op)-1];
    assert(kernel::result(w));
    assert(w.value==z);
    assert forall |j:int| 0<=j<64 implies
        #[trigger] kernel::head(d,bit_id(last(p),j))==Some(digit(z as int,j) as usize)
        && file::definition_at(t,d,bit_id(last(p),j)-3) by {
        assert(kernel::encoded(w,j));
        assert(file::definition_at(t,d,bit_id(last(p),j)-3));
    }
}

pub fn check(t:Expected,i:usize,r:&Row,b:&Input,mmb:&[u8],n:usize,Ghost(p):Ghost<Seq<u64>>)->(ok:bool)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,canonical_text(t),
        reference::established(GENESIS@),omega64mm0_core::checked(t.source.0@,mmb@,n),
        exists |a:Seq<u8>| #[trigger] denotes(a,p,*r),
    ensures ok ==> ok_row(t,i as int,*r,p,b),
{
    match r.original {
        GraphOp::Count=>if b.op!=4 {return false;},
        GraphOp::Eyes=>if b.op!=6 {return false;},
        GraphOp::Shell=>if b.op!=17 {return false;},
        _=>return false,
    }
    if both(t,i,b,r.left).is_none(){return false;}
    proof {
        let v=path(b,r.left);
        from_pair(t.source.0@,mmb@,n,t,i as int,slots(b),v,b.value);
        equality(r.original,r.left,v.op);
        assert(r.result as int==count_value(r.original,r.left));
    }
    true
}

pub fn decode(t:Expected,i:usize,row:&Row)->(out:Option<Input>)
    requires 2*i+1<t.rows.len(),t.names.len()>=129,
    ensures out.is_some() ==> out.unwrap().slots.len()==20 && out.unwrap().words.len()==out.unwrap().sub.len()
        && (out.unwrap().words.len()==3 || out.unwrap().words.len()==30 || out.unwrap().words.len()==64),
{
    let slots=crate::clock::read_slots(t,i)?;
    let op=match row.original { GraphOp::Count=>4u8,GraphOp::Eyes=>6u8,
        GraphOp::Shell=>17u8,_=>return None };
    let mut words=Vec::new();
    let mut sub=Vec::new();
    let minus=op==6;
    let count=if minus {30usize} else if op==4 {64usize} else {3usize};
    let mut value=if minus {30u64} else {0u64};
    let mut k=0usize;
    while k<count
        invariant k<=count,slots.len()==20,words.len()==k,sub.len()==k,
            count==if minus {30usize} else if op==4 {64usize} else {3usize},
        decreases count-k,
    {
        let x=row.left;
        let a=if minus {
            let p=slots[16+2*bit(x,2*k)+bit(x,2*k+1)];
            if p>=2 {return None;}
            p as u64
        } else {bit(x,if op==4 {k} else {k+3}) as u64};
        let l=crate::clock::reconstruct(&slots,value,a,if minus {8} else {0})?;
        value=l.z;
        words.push(l);
        sub.push(minus);
        k+=1;
    }
    Some(Input{slots,words,value,sub,op})
}
}

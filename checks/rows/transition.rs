use vstd::prelude::*;
use omega64mmx_core::arithmetic_question::{advanced,transition_domain,transition_value,fits,difference};
use omega64mm0_core::columns::{high,digit,division::lanes::{Path,head_bits,lane,enabled,enough,changed,outcome,format_ok,overflow_free}};
verus! {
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


pub open spec fn legal(p:Path)->bool {
    &&& p.y<1152921504606846976 && p.z<1152921504606846976
    &&& forall |i:int| 0<=i<6 ==> #[trigger] format_ok(p,i)
}
pub open spec fn valid(p:Path)->bool {
    &&& legal(p)
    &&& enabled(p) ==> forall |i:int| 0<=i<6 ==> #[trigger] overflow_free(p,i)
}
proof fn by_digit(p:Path,i:int)
    requires 0<=i<6,
    ensures lane(p.x,i)==(p.x>>((10*i) as usize))%1024,
        lane(p.y,i)==(p.y>>((10*i) as usize))%1024,
        lane(p.z,i)==(p.z>>((10*i) as usize))%1024,
{
    shift_high(p.x,(10*i) as usize);
    shift_high(p.y,(10*i) as usize);
    shift_high(p.z,(10*i) as usize);
}
proof fn translate(p:Path)
    ensures legal(p)==(((p.x&0x0802008020080200u64)|((p.y|p.z)&0xf802008020080200u64))==0),
        legal(p) ==> (fits(p.x,p.z)==enabled(p)),
{
    let x=p.x;
    let y=p.y;
    let z=p.z;
    let d=difference(x,z);
    by_digit(p,0); by_digit(p,1); by_digit(p,2); by_digit(p,3); by_digit(p,4); by_digit(p,5);
    assert((((x&0x0802008020080200u64)|((y|z)&0xf802008020080200u64))==0)==(y<1152921504606846976u64 && z<1152921504606846976u64 &&
        ((x>>0usize)%1024u64)<512u64 && ((y>>0usize)%1024u64)<512u64 && ((z>>0usize)%1024u64)<512u64 &&
        ((x>>10usize)%1024u64)<512u64 && ((y>>10usize)%1024u64)<512u64 && ((z>>10usize)%1024u64)<512u64 &&
        ((x>>20usize)%1024u64)<512u64 && ((y>>20usize)%1024u64)<512u64 && ((z>>20usize)%1024u64)<512u64 &&
        ((x>>30usize)%1024u64)<512u64 && ((y>>30usize)%1024u64)<512u64 && ((z>>30usize)%1024u64)<512u64 &&
        ((x>>40usize)%1024u64)<512u64 && ((y>>40usize)%1024u64)<512u64 && ((z>>40usize)%1024u64)<512u64 &&
        ((x>>50usize)%1024u64)<512u64 && ((y>>50usize)%1024u64)<512u64 && ((z>>50usize)%1024u64)<512u64)) by(bit_vector);
    if ((x&0x0802008020080200u64)|((y|z)&0xf802008020080200u64))==0 {
    assert((d&0x0802008020080200u64==0x0802008020080200u64)==(
        ((x>>0usize)%1024u64)>=((z>>0usize)%1024u64) &&
        ((x>>10usize)%1024u64)>=((z>>10usize)%1024u64) &&
        ((x>>20usize)%1024u64)>=((z>>20usize)%1024u64) &&
        ((x>>30usize)%1024u64)>=((z>>30usize)%1024u64) &&
        ((x>>40usize)%1024u64)>=((z>>40usize)%1024u64) &&
        ((x>>50usize)%1024u64)>=((z>>50usize)%1024u64))) by(bit_vector)
        requires ((x&0x0802008020080200u64)|((y|z)&0xf802008020080200u64))==0,d==(x|0x0802008020080200u64).wrapping_sub(z);
    }
    if ((x&0x0802008020080200u64)|((y|z)&0xf802008020080200u64))==0 {
        assert forall |i:int| 0<=i<6 implies #[trigger] format_ok(p,i) by {
            assert(i==0 || i==1 || i==2 || i==3 || i==4 || i==5);
        }
        if fits(x,z) {
            assert forall |i:int| 0<=i<6 implies #[trigger] enough(p,i) by {
                assert(i==0 || i==1 || i==2 || i==3 || i==4 || i==5);
            }
        }
    }
    if legal(p) {
        assert(format_ok(p,0)); assert(format_ok(p,1)); assert(format_ok(p,2)); assert(format_ok(p,3)); assert(format_ok(p,4)); assert(format_ok(p,5));
        if enabled(p) {assert(enough(p,0)); assert(enough(p,1)); assert(enough(p,2)); assert(enough(p,3)); assert(enough(p,4)); assert(enough(p,5));}
    }
}
proof fn lane_sum(x:u64,y:u64,z:u64,v:u64)
    requires x<512,y<512,z<=x,v==x.wrapping_sub(z).wrapping_add(y),
    ensures v==x-z+y,
{
    assert(x.wrapping_sub(z)==x-z && x.wrapping_sub(z).wrapping_add(y)==x-z+y) by(bit_vector)
        requires x<512,y<512,z<=x;
}
proof fn advance(p:Path)
    requires legal(p),enabled(p),
    ensures head_bits(advanced(p.x,p.y,p.z))==head_bits(p.x),
        forall |i:int| 0<=i<6 ==> lane(advanced(p.x,p.y,p.z),i)==#[trigger] changed(p,i),
        transition_domain(p.x,p.y,p.z)==valid(p),
{
    translate(p);
    let x=p.x;
    let y=p.y;
    let z=p.z;
    let d=difference(x,z);
    let a=advanced(x,y,z);
    assert((a>>60usize)==(x>>60usize) && (
        ((a>>0usize)%1024u64)==((x>>0usize)%1024u64).wrapping_sub(((z>>0usize)%1024u64)).wrapping_add(((y>>0usize)%1024u64)) &&
        ((a>>10usize)%1024u64)==((x>>10usize)%1024u64).wrapping_sub(((z>>10usize)%1024u64)).wrapping_add(((y>>10usize)%1024u64)) &&
        ((a>>20usize)%1024u64)==((x>>20usize)%1024u64).wrapping_sub(((z>>20usize)%1024u64)).wrapping_add(((y>>20usize)%1024u64)) &&
        ((a>>30usize)%1024u64)==((x>>30usize)%1024u64).wrapping_sub(((z>>30usize)%1024u64)).wrapping_add(((y>>30usize)%1024u64)) &&
        ((a>>40usize)%1024u64)==((x>>40usize)%1024u64).wrapping_sub(((z>>40usize)%1024u64)).wrapping_add(((y>>40usize)%1024u64)) &&
        ((a>>50usize)%1024u64)==((x>>50usize)%1024u64).wrapping_sub(((z>>50usize)%1024u64)).wrapping_add(((y>>50usize)%1024u64)))) by(bit_vector)
        requires ((x&0x0802008020080200u64)|((y|z)&0xf802008020080200u64))==0,d==(x|0x0802008020080200u64).wrapping_sub(z),d&0x0802008020080200u64==0x0802008020080200u64,a==(d&0xf7fdff7fdff7fdffu64).wrapping_add(y);
    assert((a&0x0802008020080200u64==0)==(
        ((a>>0usize)%1024u64)<512u64 &&
        ((a>>10usize)%1024u64)<512u64 &&
        ((a>>20usize)%1024u64)<512u64 &&
        ((a>>30usize)%1024u64)<512u64 &&
        ((a>>40usize)%1024u64)<512u64 &&
        ((a>>50usize)%1024u64)<512u64)) by(bit_vector);
    assert(a/1152921504606846976u64==x/1152921504606846976u64) by(bit_vector)
        requires (a>>60usize)==(x>>60usize);
    by_digit(p,0); shift_high(a,0); assert(format_ok(p,0) && enough(p,0));
    lane_sum((((x>>0usize)%1024u64)) as u64,(((y>>0usize)%1024u64)) as u64,(((z>>0usize)%1024u64)) as u64,(((a>>0usize)%1024u64)) as u64);
    by_digit(p,1); shift_high(a,10); assert(format_ok(p,1) && enough(p,1));
    lane_sum((((x>>10usize)%1024u64)) as u64,(((y>>10usize)%1024u64)) as u64,(((z>>10usize)%1024u64)) as u64,(((a>>10usize)%1024u64)) as u64);
    by_digit(p,2); shift_high(a,20); assert(format_ok(p,2) && enough(p,2));
    lane_sum((((x>>20usize)%1024u64)) as u64,(((y>>20usize)%1024u64)) as u64,(((z>>20usize)%1024u64)) as u64,(((a>>20usize)%1024u64)) as u64);
    by_digit(p,3); shift_high(a,30); assert(format_ok(p,3) && enough(p,3));
    lane_sum((((x>>30usize)%1024u64)) as u64,(((y>>30usize)%1024u64)) as u64,(((z>>30usize)%1024u64)) as u64,(((a>>30usize)%1024u64)) as u64);
    by_digit(p,4); shift_high(a,40); assert(format_ok(p,4) && enough(p,4));
    lane_sum((((x>>40usize)%1024u64)) as u64,(((y>>40usize)%1024u64)) as u64,(((z>>40usize)%1024u64)) as u64,(((a>>40usize)%1024u64)) as u64);
    by_digit(p,5); shift_high(a,50); assert(format_ok(p,5) && enough(p,5));
    lane_sum((((x>>50usize)%1024u64)) as u64,(((y>>50usize)%1024u64)) as u64,(((z>>50usize)%1024u64)) as u64,(((a>>50usize)%1024u64)) as u64);
    assert forall |i:int| 0<=i<6 implies lane(a,i)==#[trigger] changed(p,i) by {
        assert(i==0 || i==1 || i==2 || i==3 || i==4 || i==5);
    }
    if transition_domain(x,y,z) {
        assert forall |i:int| 0<=i<6 implies #[trigger] overflow_free(p,i) by {
            assert(i==0 || i==1 || i==2 || i==3 || i==4 || i==5);
        }
    }
    if valid(p) {assert(overflow_free(p,0)); assert(overflow_free(p,1)); assert(overflow_free(p,2)); assert(overflow_free(p,3)); assert(overflow_free(p,4)); assert(overflow_free(p,5));}
}
pub proof fn domain(p:Path)
    ensures valid(p)==transition_domain(p.x,p.y,p.z),
{
    translate(p);
    if legal(p) && enabled(p) {advance(p);}
}
proof fn same_word(a:u64,b:u64)
    requires head_bits(a)==head_bits(b),
        forall |i:int| 0<=i<6 ==> #[trigger] lane(a,i)==lane(b,i),
    ensures a==b,
{
    shift_high(a,0); shift_high(b,0); assert(lane(a,0)==lane(b,0));
    shift_high(a,10); shift_high(b,10); assert(lane(a,1)==lane(b,1));
    shift_high(a,20); shift_high(b,20); assert(lane(a,2)==lane(b,2));
    shift_high(a,30); shift_high(b,30); assert(lane(a,3)==lane(b,3));
    shift_high(a,40); shift_high(b,40); assert(lane(a,4)==lane(b,4));
    shift_high(a,50); shift_high(b,50); assert(lane(a,5)==lane(b,5));
    assert(a==b) by(bit_vector)
        requires a/1152921504606846976u64==b/1152921504606846976u64,
            ((a>>0usize)%1024u64)==((b>>0usize)%1024u64),
            ((a>>10usize)%1024u64)==((b>>10usize)%1024u64),
            ((a>>20usize)%1024u64)==((b>>20usize)%1024u64),
            ((a>>30usize)%1024u64)==((b>>30usize)%1024u64),
            ((a>>40usize)%1024u64)==((b>>40usize)%1024u64),
            ((a>>50usize)%1024u64)==((b>>50usize)%1024u64);
}
pub proof fn agree(p:Path,t:u64)
    requires outcome(p,t),
    ensures transition_domain(p.x,p.y,p.z),transition_value(!p.hit,p.x,p.y,p.z)==t,
{
    domain(p);
    translate(p);
    if enabled(p) {
        advance(p);
        if !p.hit {
            let a=advanced(p.x,p.y,p.z);
            assert forall |i:int| 0<=i<6 implies #[trigger] lane(t,i)==lane(a,i) by {
                assert(lane(a,i)==changed(p,i));
            }
            same_word(t,a);
        }
    }
}
}

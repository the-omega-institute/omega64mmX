use vstd::prelude::*;

verus! {
// The three digits are constant and linear coefficients of 1,w in F4.
// Keep coefficients in positions 0,2,4. Reduce w*w as 1+w.
#[verifier::inline]
spec fn mul(a:u16, x:u16) -> u16 {
    let a0 = a & 21u16;
    let a1 = (a >> 1u16) & 21u16;
    let x0 = x & 21u16;
    let x1 = (x >> 1u16) & 21u16;
    let p = a0 & x0;
    let q = a1 & x1;
    let r = (a0 ^ a1) & (x0 ^ x1);
    (p ^ q) | ((p ^ r) << 1u16)
}

#[verifier::inline]
spec fn apply(h:u16, x:u16) -> u16 { mul(h >> 6u16, x) ^ (h & 63u16) }

#[verifier::inline]
spec fn star(h:u16, g:u16) -> u16 {
    (mul(h >> 6u16, g >> 6u16) << 6u16) | apply(h, g & 63u16)
}

proof fn composition(h:u16,g:u16,x:u16)
    requires h < 4096, g < 4096, x < 64,
    ensures star(h,g) < 4096, apply(h,x) < 64,
        apply(star(h,g),x) == apply(h,apply(g,x)),
{
    assert(star(h,g) < 4096u16 && apply(h,x) < 64u16) by(bit_vector);
    assert(apply(star(h,g),x) == apply(h,apply(g,x))) by(bit_vector);
}

proof fn probes(h:u16)
    requires h < 4096,
    ensures (((apply(h,21) ^ apply(h,0)) << 6u16) | apply(h,0)) == h,
        star(1344,h) == h && star(h,1344) == h,
{
    assert((((apply(h,21) ^ apply(h,0)) << 6u16) | apply(h,0)) == h) by(bit_vector)
        requires h < 4096u16;
    assert(star(1344,h) == h && star(h,1344) == h) by(bit_vector)
        requires h < 4096u16;
}

proof fn associativity(h:u16,g:u16,f:u16)
    requires h < 4096, g < 4096, f < 4096,
    ensures star(star(h,g),f) == star(h,star(g,f)),
{
    assert(star(star(h,g),f) == star(h,star(g,f))) by(bit_vector);
}

proof fn constants(h:u16,x:u16)
    requires h < 4096, x < 64,
    ensures star(h,x) == apply(h,x), star(x,h) == x,
{
    assert(star(h,x) == apply(h,x) && star(x,h) == x) by(bit_vector)
        requires x < 64u16;
}
// Each output digit depends only on the corresponding input digits.
proof fn independent_axes(a:u16, x:u16, j:u16)
    requires j == 0 || j == 2 || j == 4,
    ensures ((mul(a,x) >> j) & 3u16) == mul((a>>j)&3u16,(x>>j)&3u16),
{
    assert(((mul(a,x) >> j) & 3u16) == mul((a>>j)&3u16,(x>>j)&3u16)) by(bit_vector)
        requires j == 0u16 || j == 2u16 || j == 4u16;
}

// Single-axis multiplication table in Books 38.58, in the basis 1,w.
#[verifier::inline]
spec fn table(a:u16, x:u16) -> u16 {
    if a == 0 || x == 0 { 0 }
    else if a == 1 { x }
    else if x == 1 { a }
    else if a != x { 1 }
    else if a == 2 { 3 }
    else { 2 }
}
proof fn digit(a:u16,x:u16)
    requires a < 4, x < 4,
    ensures mul(a,x) == table(a,x),
{
    assert(mul(a,x) == table(a,x)) by(bit_vector)
        requires a < 4u16, x < 4u16;
}

#[verifier::inline]
spec fn lane(l:u64,h:u64,i:u64)->u16 {
    (((l>>i) & 1u64) | (((h>>i) & 1u64)<<1u64)) as u16
}
proof fn parallel_product(a:u64,b:u64,c:u64,d:u64,i:u64)
    requires i < 64,
    ensures lane((a&c)^(b&d),(a&c)^((a^b)&(c^d)),i) == mul(lane(a,b,i),lane(c,d,i)),
{
    assert(lane((a&c)^(b&d),(a&c)^((a^b)&(c^d)),i) == mul(lane(a,b,i),lane(c,d,i))) by(bit_vector)
        requires i < 64u64;
}
proof fn parallel_add(a:u64,b:u64,c:u64,d:u64,i:u64)
    requires i < 64,
    ensures lane(a^c,b^d,i) == (lane(a,b,i)^lane(c,d,i)),
{
    assert(lane(a^c,b^d,i) == (lane(a,b,i)^lane(c,d,i))) by(bit_vector)
        requires i < 64u64;
}
}

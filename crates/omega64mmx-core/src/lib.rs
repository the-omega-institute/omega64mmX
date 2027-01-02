#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

extern crate alloc;

// Section 38.58, global affine action. Checked with the core, erased at run time.
#[cfg(verus_keep_ghost)]
mod affine;
pub mod agency_gain;
pub mod arithmetic_question;
pub mod arithmetic_source;
pub mod claims;
pub mod throat42;

/// Return the first differing byte, including missing or trailing data.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_none() <==> (a.len()==b.len() && forall |k:int| 0<=k<a.len() ==> a@[k]==b@[k]),
        r.is_none() <==> a@==b@,
        r.is_some() ==> r.unwrap()<=a.len() && r.unwrap()<=b.len(),
        r.is_some() && r.unwrap()<a.len() && r.unwrap()<b.len()
            ==> a@[r.unwrap() as int]!=b@[r.unwrap() as int],
        r.is_some() ==> forall |k:int| 0<=k<r.unwrap() ==> a@[k]==b@[k],
))]
pub fn mismatch(a: &[u8], b: &[u8]) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=a.len(),i<=b.len(),
            forall |k:int| 0<=k<i ==> a@[k]==b@[k],
        decreases a.len()-i,
    ))]
    while i < a.len() && i < b.len() {
        if a[i] != b[i] {
            return Some(i);
        }
        i += 1;
    }
    if a.len() == b.len() {
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(a@,b@)); }
        None
    } else {
        Some(i)
    }
}
pub mod agency_boundary;

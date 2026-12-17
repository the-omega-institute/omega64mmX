//! Join the receiver and the pure checker on one immutable target.
use omega64mm0_core::verify_strict;
pub use omega64mmx_core::arithmetic_source::Failure;
use omega64mmx_core::arithmetic_source::{check_graph, pair_results};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn joined(genesis: Seq<u8>, source: Seq<u8>, target: Seq<u8>, mmb: Seq<u8>, rows: usize) -> bool {
    &&& genesis == omega64mm0_core::GENESIS@
    &&& omega64mmx_core::arithmetic_source::bound_graph(genesis, source, target, rows)
    &&& 0 < rows <= 4096
    &&& omega64mm0_core::checked(target, mmb, (2 * rows) as usize)
}
}

// verus-boundary d0378c8cdc0796f4bc70172a020f89361fc0cf564b9480c1f96ef493e116fb10 将同一借用目标传给验题和纯 MM0 核验，原样传回配对判决。verify.sh 用两个库的实际契约检查此处的联合断言。
pub fn verify(genesis: &[u8], source: &[u8], target: &[u8], mmb: &[u8]) -> Result<usize, Failure> {
    let questions = check_graph(genesis, source, target);
    let theorems = verify_strict(genesis, target, mmb);
    let verdict = pair_results(questions, theorems);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(verdict.is_ok() ==> joined(genesis@, source@, target@, mmb@, verdict.unwrap()));
    }
    verdict
}

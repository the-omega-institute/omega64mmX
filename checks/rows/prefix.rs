#![forbid(unsafe_code)]
use std::io::{self, Write};

// verus-boundary 840e967e785bd235beacd09e68f371818c2fef3bdb7320bf0eea85bc0b11ce81 Write the runtime and entry from the pinned language rlib for the checked build.
fn main() -> io::Result<()> {
    let prefix = omega64lang_core::business_runtime::proved_prefix().map_err(io::Error::other)?;
    let mut out = io::stdout().lock();
    out.write_all(prefix.as_bytes())?;
    out.write_all(omega64lang_core::business_render::ENTRY)?;
    out.flush()
}

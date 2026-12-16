# Omega64mmX

[中文](README.zh-CN.md) · [Inputs](tests/ch38.o64) · [Expected observations](tests/ch38.goal) · [Book sections](spec/catalog.json)

The first 49 observations keep their original indices. Rows 49 to 59 test
three radix-four digits. Rows 60 to 74 test two three-bit fields on the same
six-bit domain. Each program yields the singleton at bit 42. The independent
[Rust oracle](crates/omega64mmx-core/tests/cases.rs) checks both truth tables.

Run `sh verify.sh` on Linux with Rust, Cargo, Git, gcc, curl, tar and coreutils.
[Replay](replay.sh) fetches the pinned [kernel](https://github.com/the-omega-institute/omega64mm0)
and [compiler](https://github.com/the-omega-institute/omega64lang) and checks the reference MM0 source archive digest.
Temporary files expire with this run. A nonzero exit rejects the replay.
For an independent handoff, run `sh replay.sh --export NEW_DIR` at the producer.
The verifier obtains this repository and [manifest](spec/replay.sha256) separately.
Run `sh replay.sh --tools NEW_BIN` in that trusted checkout to prepare three
checkers without fetching the language compiler. Keep them outside the bundle.
With NEW_BIN on PATH, run `sh replay.sh --offline BUNDLE` from the checkout.
Use a stable read-only bundle and trusted PATH. Offline verification checks
the eight regular files, original target and proof, then compares recorded
Rust output. Only production compiles and executes Rust. Retain one export
until the receiving revision finishes validation. The owner can then remove it.

```text
ch38.o64 -> compiler -> Rust execution -> compare all lines with ch38.goal
ch38.o64 + ch38.goal -> MM0 + native proof -> K1 closed checker
ch38.goal + MM0 -> conditional conversion with an open hypothesis per row
                     -> MM1 -> MMB + same MM0 -> mm0-c
```

The native checker receives a separate source and ordered goals. It checks
the raw reference edges and 33 fixed rules without using the producer evaluator.
The generated Rust compiles without linking the kernel. The compiler uses
the pinned evaluator, while the program runs standalone arithmetic. Independent expectations
and finite enumerations provide the cross-check. The MM0 theorems are conditional
bit conversions. Verus checks the byte comparator. The host template follows
omegamm0 at 35e5fed with digest checked downloads. See the [host guide](.chrono-harness/USAGE.md).

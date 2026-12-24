# Omega64mmX

[中文](README.zh-CN.md) · [Inputs](tests/ch38.o64) · [Expected observations](tests/ch38.goal) · [Book sections](spec/catalog.json)

The first 49 observations keep their original indices. Rows 49 to 59 test
three radix-four digits. Rows 60 to 74 test two three-bit fields on the same
six-bit domain. Each program yields the singleton at bit 42. The independent
[Rust oracle](crates/omega64mmx-core/tests/cases.rs) checks both truth tables.

Run `sh verify.sh` on Linux with Rust, Cargo, Git, gcc, curl, tar, jq and coreutils
after `mise run harness-setup` installs the pinned Verus launcher.
[Replay](replay.sh) fetches the pinned [kernel](https://github.com/the-omega-institute/omega64mm0)
and [language commit](https://github.com/the-omega-institute/omega64lang), rebuilds
B and C from that checkout, and checks the reference MM0 archive digest.
Temporary files expire with this run. A nonzero exit rejects the replay.
For a local trial with a supplied delivery, run `sh replay.sh --bootstrap B1_DELIVERY NEW_DIR`.
The result saves both bundles, process records and verdicts. Its receipt records
the trial and both cross-generation rejections. The standard export records the
language commit acquired by the production entry point.
The bootstrap provenance has three lines for the compiler source digest, seed
digest and exact rustc version. The source digest is fixed by the receiver.

For an independent handoff, run `sh replay.sh --export NEW_DIR` at the producer.
After B and C pass, this publishes C. Obtain this checkout and its
[manifest](spec/replay.sha256) independently. Use `sh replay.sh --tools NEW_BIN`
to build the pure Rust checker, standard C checker, research
receiver, paired receiver, business auditor and same-build reference test. Keep these six
executables, genesis and checker.receipt together in a trusted directory.
Place NEW_BIN first on PATH and run `sh replay.sh --offline BUNDLE` from
the checkout. Before and after replay the receiver compares local build
inputs, versions and tool hashes against the receipt. Protect the checkout,
bundle and tools throughout. Simultaneous replacement of the tools and
receipt cannot be detected by this comparison alone.

For each **unmodified** bundle from `--bootstrap`, use
`sh replay.sh --offline NEW_DIR/B/bundle B EXECUTABLE_SHA256` and the
corresponding C command. Take the generation from the expected delivery
slot and the digest from the independently verified B1 compiler in that slot.
Never derive either expectation from the supplied bundle. The receiver
checks both fields even when the two compiler executables are identical.
The production replay checks both original bundles and rejects a swapped
generation or a wrong digest before issuing its receipt.

### Candidate proof pairs

For the current compiler use the receiver from the trusted tools directory.

```sh
omega64mmx-receive genesis.mm0 source.o64 program.mm0 program.mmb program.rs
```

[Replay](replay.sh) passes the independently selected source and the same
target to [the receiver](checks/rows/receive.rs) and checks the proof again
with MM0-C. Each source row has two named statements. The receiver checks
the original operands, including reference tags, before checking the Rust
bytes. It reconstructs intermediate values from the operands and the slots
in the proof. For example, the final hit test with arguments 2 and 4 can
have identical MMB bytes. A target swap fails at `Name(5)` and a Rust swap
fails at `Row(5)`.

The receiver requires valid UTF-8 throughout the source, including comments.
It accepts exactly the 126 definitions in genesis and no extension before
the theorem pairs. A successful call to `consume` gives a graph satisfying
`represents`. For two such graphs with byte-identical MM0 targets,
`same_target` proves equality of every operation, literal or reference,
resolved operand, result and ordered observation. The sources may use
different whitespace, number spellings or comments. Equal MMB bytes alone
do not imply equal targets.

[`expanded_file`](checks/rows/receive.rs) is part of the success contract
of `consume`. It supplies one sequence of expanded definitions for all
rows in that graph. [`expanded_row`](checks/rows/receive.rs) covers the
33 operations and binds each pair of conclusions to its row. This is a
guarantee about accepted files. It leaves open whether the compiler can
produce such a file for every valid source within its resource budget.

[`target::resolve`](checks/rows/target.rs) constructs the expected columns
and active slots from valid operands and prior results. It takes no proof
file or proposed answer. On success, `consume` gives `target::determined`.
For any complete parse of these source bytes, the target consists of the
fixed genesis followed by the named witness and sound statements in order.
The first 129 names have the same spelling in every canonical layout.
Use `target::unique_file` with two successful calls on the same source to
obtain byte equality of the MM0 files. MMB proof bytes may differ.

For `pinch`, `coherence` and `transpose`, use [`matrix_row`](checks/rows/receive.rs)
with the graph and expanded definitions from one successful `consume`.
Both theorem bodies use the same definitions. For every output bit,
[`matrix_column`](checks/rows/ordinary.rs) identifies the input bit, mask,
selected `meet` definition and result. In the matrix layout `pinch` keeps
bit 9 and clears bit 3. Flipping input bit 3 still changes the required
definition. Transpose reads bit `8*(j%8)+j/8` for output bit `j`.

[`routed_row`](checks/rows/receive.rs) uses the same library for shifts,
`plane`, `no11`, `zoom`, `cell`, `conj`, `shadow`, `meet`, `and`, `or` and
`xor`. It gives the input bounds, resolved operands and two checked
statements. [`routed_column`](checks/rows/ordinary.rs) gives both gate
inputs and the selected definition. For a right shift by one, output
bit 63 is zero but input bit 0 still selects the gate. For `no11`,
address 12 fails because bits 2 and 3 are adjacent across the two groups.

For `plus`, `minus` and `neg`, [`additive_row`](checks/rows/receive.rs)
binds the source operands to the two statements. For example, `neg $0 0 0`
subtracts the result of row 0 from zero. [`additive_column`](checks/rows/ordinary.rs)
identifies the definitions selected for each result bit and outgoing carry
or borrow. The 65 flags include the initial zero and the final carry or borrow.

For `times`, [the receiver](checks/rows/product.rs) recovers both
conclusions, the exact 16 slots, all carries and the bits read at
each of the 2,080 positions from the two resolved operands. Slots
1, 3, 9 and 11 are always empty. Stage k reads only the low 64-k
bits of its subtotal. The final subtotal can change without affecting
any checked position. [`times_from_source`](checks/rows/receive.rs)
also gives the 2,144 carry flags, both add branches of each active
entry and the 64 witness bits.

The [CRT receiver](checks/rows/crt.rs) binds all 14 words to the three
residues. The [signed component receiver](checks/rows/hamilton.rs)
binds the 132 words of `dot`, `spin` and `mulq` to both inputs, component
and conjugation choice. Both checks recover the 20 slots and both
conclusion bodies. A dot product and component zero of a left-conjugated
product can agree on every word. The operation and original references
still have to match the two theorem names and the Rust call.

For `step` and `hit`, [the receiver](checks/rows/lanes.rs) binds both
conclusions, all 20 slots and the full path to the three resolved inputs
and operation. A miss takes 27 words. A hit takes 39, including six
increments and six range checks. With inputs 511, 1 and 1024 the
second lane misses, so the first lane never increments. Changing 1024
to zero makes both operations fail on overflow.

[`crt_row`, `hamilton_row` and `lanes_row`](checks/rows/receive.rs)
link these paths to the definitions in one accepted file. Each column
selects an arithmetic entry. The last word supplies all 64 witness bits.
For each of the six lanes the selected union entry gives the next miss flag.

For `count`, `eyes` and `shell`, [the receiver](checks/rows/counts.rs)
binds both conclusions, the 20 table slots and every counter update
to the original input. For example, `eyes 1` and `eyes 2` both return 29
but use different slots for their first pair of bits.
After `consume` succeeds, [`count_row`](checks/rows/receive.rs) uses the
same expanded library to identify every active slot and all 64 witness
bits. The proof also gives the 65 flags for each counter update and
excludes entries for unused slots.

For `div`, `mod`, `quot` and `rem`, [the receiver](checks/rows/division.rs)
binds both MM0 conclusions, 20 slots and the division history to the
resolved operands and the selected operation. Only positive division
uses the dividend guard and pre-decrement. Only remainders use a final
adjustment word. At 64 and 8, `div` and `mod` give 8 and 0, while
`quot` and `rem` give 7 and 8.

For each accepted `tick` row, [the receiver](checks/rows/clock.rs)
proves that the two MM0 conclusions, all 20 slots and the full division
history match the construction from the resolved input words alone.
This leaves open whether every valid input can be compiled and decoded.

[`division_from_source` and `tick_from_source`](checks/rows/receive.rs)
recover the definitions used by each guard, trial subtraction and witness
bit from that same file. A quotient bit complements the last borrow of its
trial subtraction. A remainder bit reads the final adjusted word. Each
`tick` round also checks the increment of the counter.

For any two accepted `tick` rows with equal resolved inputs,
[`compare_ticks`](checks/rows/receive.rs) proves equal results and
byte-identical witness and sound conclusions. Either corresponding label
matches exactly when the row index and original operands also match.
For example, if rows 0 and 1 both produce 55, replacing `tick $0 34 0`
with `tick $1 34 0` keeps both bodies and changes both names. The receiver
rejects the new target when given the original source.

The standalone question command below describes the single-operation
format. It does not cover the compiler's multi-step proofs. The new
success contract covers accepted inputs. The file adapter, runtime
extraction, rustc and external execution remain separate obligations.
The pins here are integration candidates. Adoption and freeze remain open.

### Verification of the receiver

The host registers `verify.omega-rows` for [receive.rs](checks/rows/receive.rs).
[The driver](checks/verus.sh) delegates the core check directly to the pinned
Verus binary. The receiver build checks Cargo’s locked artifacts for a single
source and library for each of the kernel and language targets. Both package
IDs must name the expected repository and full commit. The build then runs
the genesis reference test and verifies the kernel, language and receiver core
with both strict flags. Each exports a library and its Verus contracts into
a fresh directory. [The build](checks/verdict.sh) supplies the same three
pairs to the scheduled check and the delivered receiver. The first failed
step stops the build.

In the registered plan the driver runs the complete replay during
`verify.omega-rows`. It reserves stdout for the original Verus JSON and
sends replay output, dependency digests and compiler arguments to stderr.
The runner checks the original JSON, library and source checksums.
The replay compares the original library to its private copy under
rustc's required `libreceive.rlib` name before linking it. It records the
compiler exit, library digest and original dep-info in the replay log.
A link or replay failure fails the operation even when Verus succeeded.
In that case the log is diagnostic evidence only. The following
`validate.omega-proof` runs the shell and Cargo tests via
`verify.sh --project-tests`. Standalone verification and delivery still
build their own receiver. Pairing imports remains the driver's responsibility.
The [runtime prefix](checks/rows/runtime.prefix) is the first 16,372 bytes
of the generated `program.rs` including the entry line. Both builds compare
it to the prefix extracted from the locked language library and check the
extraction digest. Changes require fresh compiler output.

### Evidence mapping

The [original manifest](https://github.com/the-omega-institute/omega64mmX/blob/52df0fa614e62a1af48ffb7eb11941b5f6290ad3/spec/replay.sha256) listed 47 files alongside versions.
Of those 48 paths, 35 remain and 13 have replacements. Two new paths carry the selector code and graph. Six more carry the affine program.
The current export has 42 hashed regular files and a separate versions file.
Links, missing or extra members, wrong versions and changed bytes fail replay.

| Original members | Current evidence and consumer |
| --- | --- |
| versions (1) | versions records the pure kernel, language, MM0 reference and generation. The trial also records each executable digest. |
| program.rs, program.nodes, actual (3) | Same paths. Check the original goals, raw edges, emitted bytes, clock remainders and all observations. |
| program.mm0, program.mm1, program.mmb (3) | Keep all three. Compile MM1 to MMB and check 75 witness/sound pairs against MM0. The receiver checks the source and Rust against the same target. |
| program.o64p, part0.o64p, part1.o64p, part2.o64p (4) | For each base name, `verify_delivered_rust` runs the language auditor on the corresponding Rust and source. It uses ch38.goal for the main program and each independently reconstructed part's actual results for that part. The MM0 receiver separately checks the pairs. |
| trajectory (1) | The independently computed index and final unsuccessful scan must match. |
| partN.o64, partN.nodes, partN.rs, partN.actual (12) | Same paths for N = 0, 1, 2. Reconstruct every attempt from the ordered rules before consuming each source and result. |
| partN.mm0, partN.mm1, partN.mmb (9) | Keep all three for each N. The receiver checks each row and its columns. Rust and C check the same target and MMB. |
| partN.selector.{mm0,mm1,mmb} (9) | For each N and extension, partN now carries the selector columns in its sound rows. The corresponding MM0 states the claims, MM1 produces the proof and MMB carries the compiled proof. |
| selector.o64, selector.goal, selector.actual and selector.{mm0,mm1,mmb} (6) | Keep all six. The receiver rebuilds the source and goals and checks the observed words and proof. |
| Added selector.rs and selector.nodes (2) | The auditor checks the fifth Rust file offline. `--selectors` checks the 98 node records against the local request, including views, raw references and ten remainders on three tick rows. |
| Added axis.mm0, axis.mm1, axis.mmb, axis.nodes, axis.rs and axis.actual (6) | Both generations use the receiver’s [fixed source](tests/axis.o64) and [expected trace](tests/axis.goal). Verify the proof and wiring, check all six digests and compare every output row. |

```text
Receiver source and goals --> graph, constraints and observed results
Compiler B or C --> Rust --> byte check and independent audit --> rustc and execution
                +-> MM0 + MM1 --> stripped MMB --> Rust and C on the same MM0
Wrong graph, changed output, proof failure or missing evidence --> reject
```

Each MM0 conversion assumes a board of 64 literal ok entries. The kernel
candidate checks only MM0 and MMB under the selected genesis. The receiver
chooses the original question. The language auditor and bootstrap use the
language repository's own closed-calculation checks. The K5 relation
is retained there as a mathematical specification. The separate test workspace
uses the local language core directly. Remaining proof and adoption obligations are
tracked by [#42](https://github.com/the-omega-institute/omega64mmX/issues/42).

## What a successful replay establishes

### Affine closure in section 38.58

The [v0.2.0 release condition](https://github.com/the-omega-institute/omega64mm0/issues/35)
uses three independent two-bit coordinates over F4, with w² = w + 1.
The [Verus proof](crates/omega64mmx-core/src/affine.rs) checks composition
in order, closure, identity and the correspondence between packed bits
and the scalar operation. The [Rust test](crates/omega64mmx-core/tests/affine.rs)
uses a multiplication table to check every ordered pair of maps on each
of 64 inputs and reconstruct the receiver's source and goals.

One coordinate has 16 affine maps. For each of 16 outer maps, the 64 bits
cover every inner map and input. Each 45-row batch compares both coefficients
of sequential and composed evaluation. B and C each deliver 720 rows with
1,440 MM0 theorems. All 32 difference words must vanish. Exchanging two
zero-valued references on line 44 still changes the required wiring. Offline
replay checks the recorded trace against local goals and audits the Rust
source without running the supplied code.

### Program and proof boundaries

Before each business compilation, the pinned language auditor checks the
emitted Rust against the source edges, independent goals and a runtime prefix
from a manifest-checked program. This covers the main program, selector, affine program and
three segments in each generation. It assumes an isolated workspace with
stable files. The offline receiver checks the delivered bytes, targets and
proofs. It does not rebuild the compiler or run the selector Rust.

The [mask checker](crates/omega64mmx-core/src/claims.rs) proves with Verus
that a witness lies inside the nonempty domain and no allowed address has
unequal output bits on acceptance. It reports the first disagreement.
The fixed graph, file parsing, generation of the expected masks, and replay
control are independently reviewed Rust outside that proof. Each MM0
theorem requires its fixed board premise. These checks do not establish the
semantics of all generated Rust or the correctness of rustc.

Production checks 729 legal planes, 60 CRT triples, 2,016 Euclidean pairs
and all 64 cell and shadow inputs. Each of six additional batches uses one
active lane, x in 0..511 inclusive, and add and need in {0,1}. Overflow,
a guard bit and a miss in another lane are checked separately. Other packed
words have no exhaustive claim. The selector checks row 39, including
the literal operands of `minus 512 343 0`. For three independent uniform
six-bit indices, group histories by the first index below eight. This
gives 8×64×64 + 56×8×64 + 56×56×8 = 86,528 of 262,144, equal to the
row result times 512. An independent test enumerates all triples.
Morton interleaving sends the two-block address 56 to 42 and 42 to 38.
Thus row 59 at the interleaved address selects the original 56, while
row 74 at the original address selects the one that interleaves to 38.

The `--finite-check` exit codes distinguish verified evidence (0), invalid
evidence (1), usage errors (2), an empty required singleton (3), missing
evidence or incomplete coverage (4), an out-of-domain point or oversized
file (5) and a differing mask bit (6). A contradictory domain expected to
be empty can pass. The timed tool runner preserves exit 124 on timeout.
Only exit 0 accepts the checked batch.

The producer calls `--finite-inputs` and later `--finite-check` on the
3,026-row batch. The receiver fixes the function, operands and output rows.
It requires all 64 addresses exactly once, with bit zero first. Applying the
four constraints B0=0, B0=0, B1=0, B0=1 retains 32, 32, 16, 0 points.
An empty intersection cannot certify a nonempty claim. Recompiling a
constant-false violation predicate can give a valid certificate for a
different question. The receiver rejects that substitution at row 3001.
The 48-point example excludes low bits 11. The size formula 2^(6-k) applies
to consistent affine systems of rank k.

Each `tick` row in `program.nodes` appends the ordinary remainders through
zero to its existing twelve fields. The verifier resolves references from
the receiver's source and goals, checks physical line, ordinal, opcode and
operands, then verifies every remainder, strict divisor decrease, invariant
GCD and termination at zero. `--finite-check` consumes the compiler's
`finite.nodes` with the finite source, goals and observed output. It checks
all 2,016 inputs and 6,404 steps. Only `(55,34)` takes eight steps. Offline
replay checks the delivered main graph's nodes 25 and 26, including node
25's reference to node 24 and all nine steps. The trace check is an
independent Rust replay of these concrete inputs. On the selector graph,
nodes 54 and 73 return the same word. Node 74 must reference 73.
Substituting 54 or changing the final remainder on node 95 fails replay.

The [language proof](https://github.com/the-omega-institute/omega64lang/blob/7858a4a4253aaa1d85840c19c81b51987e6adfba/crates/omega64lang-core/src/native_proof.rs)
covers the generated domain checks and evaluation for all 33 word operations.
For B and C, the production auditor binds the verified runtime bytes and
canonical statements of the main program, selector and three segments to
independent sources and checked goals before compiling the same bytes. The
graph proof composes verified rows along prior references under that binding.
The [entry proof](https://github.com/the-omega-institute/omega64lang/blob/7858a4a4253aaa1d85840c19c81b51987e6adfba/crates/omega64lang-core/src/business_render.rs)
proves that the complete Rust file consists of the receiver's prefix up to
the unique entry in the reference file and the exact statements for the
parsed operands. Every parse in the accepted entry grammar has the same
row count, operation codes and literal or reference operands in all three
slots. After the language's closure check, the receiver independently verifies the
projected graph and goals using the generated guard, arity and evaluator.
The proof shows this check accepts exactly closed graphs and constructs
the numeric trace from the checked operands. The auditor checks the layout of each
reference and reports the first incompatible slot. It also reconstructs the runtime from the pinned `.o64` predicates, machine and
row wrapper, then compares it with both the generated Rust and the verified
implementation. A second read of the source and goal bytes binds unique nodes
and observations to execution for a fixed mnemonic table. The production
[business verdict](https://github.com/the-omega-institute/omega64lang/blob/7858a4a4253aaa1d85840c19c81b51987e6adfba/crates/omega64lang-core/src/business_verdict.rs)
accepts exactly when the source and goals parse, the graph is closed,
the operand layouts agree, the reference has a unique entry, and the Rust
bytes equal its prefix followed by the canonical statements. On success
a complete normal trace exists and every complete normal
trace of the decoded entry agrees with the goals row by row. Equivalence to the
frozen parser, compilation of all valid inputs, runtime reconstruction and
extraction, printing and external tools remain outside that proof.
For a successful
ranked step the local core proves the six lane equations, header preservation
and strict decrease of their sum. A miss decreases the remaining scan length.
The independent replay and closure checks bind this measure to the actual trace.

## Two selectors for 42

The research checker keeps all 75 rows and their reference indices from the book
program. The 23 extra cases include dynamic masks, signed arithmetic, reverse
selection of 21, word boundaries and guarded lane updates. A false hit after
the first step or a wrong intermediate borrow must fail. It checks all 98 goals and recorded
outputs. The eight selector files carry source, goals, output, nodes, Rust, MM0, MM1 and
stripped MMB. The Rust checker reconstructs the statement from the source
and goals and verifies the MMB. The C checker checks it against the same
MM0. Both routes yield bit 42 under a fixed board premise. Omitting the
direction leaves bits 21 and 42. Production replay rejects that larger
target and a proof for different wiring with identical values.

## Verdicts

Run `sh replay.sh --k3 NEW_DIR` for 16,384 distinct single-byte substitutions.
Both B and C produce the four-row plane, meet and union control. The actual
program pair is checked directly. Repeated terms share binary references.
To exercise all 256 positions, [name_columns](checks/verdict.sh) gives
each sound column its own binary definition over the exact emitted operator
and leaves its two actual arguments and the witness unchanged. The two
generations must agree on the raw and named MM0 and MMB. Their MMB hashes
are pinned in [comparison.sh](checks/comparison.sh).

The named control uses IDs 129 through 384. Within each ID width, replace
one result by an opposite-valued result. The two groups contribute
2 × 63 × 64 and 2 × 65 × 64 ordered pairs. Rust must report expression
mismatch with exit 1. C must report the exact UTerm and offset with exit
255. Restore each byte and compare the complete control after replay.
Default replay covers both ends of each row. Separate tests on the raw
production file exercise a missing hypothesis, stale reference, false
reflexivity and missing proof.

### Six families of receiver errors

The [receiver test](crates/omega64mmx-cli/src/bin/omega64mmx-question.rs)
`native_k3_preserves_six_rejection_families` runs during workspace checks.
For each s from 0 to 63 it independently constructs the two declarations
per row for `plus(s,0)`, `plus(64,0)`, `plus(0,s)`, `plus($0,$1)`.
The last operand is literal zero throughout. It checks the four-row
control first. Indices start at zero except for source lines and slots.

| Change for each seed | Count | First rejection |
|---|---:|---|
| Flip bit b in the raw x of both row 0 names | 4,096 | Row 0 name |
| Change both the source and row 3 names to reference 3+b | 4,096 | Line 4, operand 1 |
| Flip bit b in the requested result and both result columns | 4,096 | Arithmetic at row 3, and witness mismatch against the source |
| Flip only witness bits b and (b+1) mod 64 | 4,096 | Row 3 witness, first bit 0 when b=63 |
| Replace $0 with equal-valued $2 | 64 | Row 3 name |
| Replace addition by subtraction and regenerate the result | 64 | Row 3 name |

For each of the 16,512 targets the test locates the first differing
MM0 byte. For a forward reference, parsing stops before comparison.
All other byte mismatches must report that exact position. Each seed
retains a distinct third row. Within a seed the test compares complete
declarations for uniqueness under the same genesis.

The production `--k3` run also builds the original and both valid
alternatives for all 64 seeds in B and C. Each must pass its own
Rust binding and both proof checkers. The original source must then
reject the alternate target and, independently, the alternate Rust
paired with the original proof. Equal-valued rewiring preserves the MMB.
For each generation the [replay driver](tests/receiver.rs) checks the
generated declarations against the [same six families](tests/native.rs)
and submits every changed target to the production byte adapter and
receiver library. The first four families reuse the original MMB and Rust.
The other two supply the alternative MMB and Rust against the original
source. Expect a row 0 name error, a source error, two MMB expression
mismatches and two row 3 name errors respectively. The `native-verdicts`
file records the seed, family, index within the family, first differing
MM0 byte and actual rejection. Both generations must agree on all 16,512
records. The 16,384 binary changes remain a separate count.

The 98-row selector also tests the following changes on the original binary.

| Change | Byte offset | C instruction |
| --- | --- | --- |
| Row 74 bit 21 selects meet11 instead of meet10 | 76780 | 12BEB UTerm 8 |
| Row 84 changes the initial addition | 81499 | 13E5A UTerm 117 |
| Row 84 changes the final reference | 81635 | 13EE2 URef 1 |
| Row 20 changes the borrow at bit 3 | 49446 | C125 UTerm 125 |

At row 74 a rewire from row 73 to equal-valued row 54 preserves the stripped
binary. The original question rejects the changed target at zero-based byte 214700
and the changed Rust at row 74. Removing or reversing direction changes
the proof as well. Each alternative must pass on its own first. A weaker
mask admits 40 alongside 42 while the shifted result stays one. The first
changed row is 41. Changing the first diagonal bit together with the
selected term can yield a valid conversion for the wrong calculation.
The original source and the independent goal check must each reject it.
Timeouts, unexpected errors and crashes cannot count as correct rejections.

### Ordered trajectory

The [rules](tests/ordered.rules) for 3 × 2^256 try divisors 3, 2 and 4
in order. Packed boundary states are 1280, 129, 1 and 0. The three
parts have 383, 384 and 6 rows, with 766, 768 and 12 theorems.
The final scan must exhaust all three rules. The independent receiver
checks local edges and 773 observations across the boundaries.
Changing the final divisor to 8 leaves both the final state and the
stripped MMB unchanged. The target, Rust and original trajectory must
reject substitution. A high-lane miss also changes the proof, which
both checkers reject under the original target.

## Independent arithmetic questions

Build the receiver's checker with
`cargo build --locked --release --bin omega64mmx-question`.
Call it with a receiver-selected genesis, the receiver's ordered request file,
and the submitted MM0 target.

```sh
target/release/omega64mmx-question RECEIVER_GENESIS.mm0 spec/arithmetic.requests TARGET.mm0
```

Each request line has five fields in the order `name add|sub left right result`.
Names start with a lowercase ASCII letter and use lowercase ASCII letters,
digits or underscores. Each name is unique. The three unsigned decimal words
cover the full u64 range. Operands are ordered. The reference request file
selects four cases, including carry and borrow out of the most significant bit.
Acquire the genesis and requests independently of the submitted bundle.

The checker reconstructs both the witness and sound theorem for every request.
It visits all 64 columns from low to high, starts with carry or borrow zero,
and checks the requested result. It compares the complete MM0 byte sequence,
including the selected genesis, fixed `board(64*ok)` premise, declaration
order and end of file. Each column has a single `ok` slot. Exit 0 establishes
this question binding. Exit 1 reports a rejection and exit 2 reports usage.
Requests and genesis each have a 512 KiB limit, with at most 4,096 requests and
a 16 MiB target limit.

The receiver then gives the identical target bytes and corresponding MMB to
the pure MM0 verifier, using the same receiver-selected genesis when its
interface requires it. Keep the inputs stable across both checks. The
verified [match_target](crates/omega64mmx-core/src/arithmetic_question.rs)
consumes a nonempty list of parsed questions. Success establishes the exact
genesis prefix, then one witness and one sound line per question in order,
ending at the last target byte. The lines share a checked name, 64 literal
ok arguments in the premise and the same connected sequence of 64 columns.
The witness selects the result bit. The sound line selects that bit and the
outgoing carry or borrow. Byte comparison does not validate a proof or
authenticate the receiver's choice of genesis. Whole-graph selection and
archive integration are tracked in [#42](https://github.com/the-omega-institute/omega64mmX/issues/42).

### Arithmetic graph input

Explicitly select graph mode with the receiver's original source file.

```sh
target/release/omega64mmx-question --o64 RECEIVER_GENESIS.mm0 RECEIVER_SOURCE.o64 TARGET.mm0
```

Graph mode accepts 1 through 4,096 rows of `plus`, `minus`, `neg`, `meet`,
`and`, `or`, `xor`, `shl`, `shr`, `plane`, `no11`, `pinch`, `coherence`, `transpose`,
`zoom`, `cell`, `conj`, `shadow`, `count`, `eyes`, `shell`, `quot`, `rem`, `div`, `mod`,
`times`, `tick`, `crt`, `dot`, `spin`, `mulq`, `step` and `hit`.
Each row has three ordered slots. Operands can be unsigned decimal words,
`0x` hexadecimal words or decimal references such as `$0` to earlier rows.
Blank lines and `#` comments consume no row index. Unused slots must contain
literal zero. Source and target byte limits are the same as in request mode.

The receiver computes each row independently from the source and resolves
references using the earlier rows it computed. It preserves each raw slot
and its reference bit in the required
`row{row}op{opcode}ref{mask}x{x}y{y}z{z}_{witness|sound}` theorem name.
Each row's witness precedes its sound theorem. `plus`, `minus` and `neg` use
22, 24 and 32. `meet`, `and`, `or` and `xor` use 21, 25, 26 and 27.
`shl` and `shr` use 28 and 29. The distance must resolve to a word below 64.
`meet` and `and` share the bit table and have distinct names. Neg keeps the original `x,0,0` slots in the name and
uses `0 - x` in the arithmetic columns. The bit mask uses bit 0 for the first
slot and numbers both rows and references from zero.

Pair graph-mode acceptance with pure verification of the MMB against the
same MM0 bytes. The verified core preserves the raw operand identity,
checks earlier-row resolution and computes the wrapping word result.
`crt`, `spin`, `mulq`, `step` and `hit` use the third slot. For other operations the
third slot must be literal zero. The reference mask has weights 1, 2 and 4.
Verus proves that equal names from `graph_name` imply equal row numbers,
operations and all three original operands, including each reference tag.

In graph mode the CLI validates UTF-8 and passes the original source bytes
to [check_graph](crates/omega64mmx-core/src/arithmetic_source.rs). Verus
proves that success accounts for every source line and matches exactly
the supplied genesis and all ordered theorem pairs through EOF. Blank lines
and comments contribute no results. The source relation checks each numeric
token against its mathematical value, resolves references from earlier
results and requires every unused slot to be a literal zero. The
`recover_questions` theorem shows that any valid parse of the same
source bytes yields the same row count, names, operations, inputs and
results for the matching target. The receiver checks padding in operand
order before reporting extra fields.

### Verify the same target and its proof

```sh
target/release/omega64mmx-question --verify-o64 RECEIVER_GENESIS.mm0 RECEIVER_SOURCE.o64 TARGET.mm0 PROOF.mmb
```

Use the independently selected source and the genesis of the
[pinned MM0 verifier](https://github.com/the-omega-institute/omega64mm0/commit/dff407b0dd02a31917eb22912208b707689fd3e5).
The two earlier modes only compare the question. This mode also requires
the compiled MMB (up to 32 MiB). Both proof modes run `graph_views` on
the source slots. For example, `meet $0 0 0` rejects a reference to a
`plus` output even if its value is zero. The CLI reads the target once.
[The adapter](crates/omega64mmx-cli/src/joint.rs) passes that slice to both
checks. Only the receiver sees the program. The pure checker sees genesis,
target and proof. Exit 0 requires both to succeed and the proof to have
exactly two theorems per source row.

The registered core check proves the success equivalence of `pair_results`.
[verify.sh](verify.sh) reads the source and rlib paths from one
locked Cargo release artifact. It links the upstream genesis reference
test to that rlib, then requires the exact test to run and pass. This checks
the fixed tables with an independent meet proof for this build. A missing,
ignored or renamed test fails the check. Verus verifies the three libraries
and imports their contracts to check the joint assertion on the returned
verdict. This establishes
`bound_graph` and `checked` for the same target and the compiled genesis.
For every valid parse of those source bytes, one sequence of strictly
increasing offsets partitions the target after genesis into consecutive
witness and sound pairs, all the way to EOF. Each pair uses the same
64 columns. The receiver's bit shifts agree with the kernel's successive
division by two. For arithmetic, the 65 flags start at zero and connect each column to
the next. The input and output slots satisfy the kernel's column equations.
The receiver also proves the spelling and delimiter conditions for
both declarations. Starting after the 126 definitions in genesis, each
ordered pair identifies the actual theorem names and restored conclusions
in the kernel's accepted layout. The final suffix is empty.

The reference check also verifies the 16 combined arithmetic names and
12 bitwise definitions. For bitwise rows both theorems use the same board.
Each operand bit pair selects a definition with two complementary slots.
`logic_from_checked` establishes the whole 64-bit result from the checked
sound theorem. For arithmetic, given reference success on this build,
`from_joined` proves that each sound row
spells the kernel's request for that source row. It calls `from_checked`
on the accepted target and proof. The 64-bit result and all 65 carry or
borrow flags equal the kernel's canonical word. This includes negation as
subtraction from zero. The joint assertion is checked at the adapter's
return. The fixed reference is a separate build premise.

### Multiplication and Euclidean steps

For `times x y 0` (23), the receiver splits `y` into two 32-bit parts
without moving the high part. It checks the sum of the two partial products
modulo 2^64. The theorem name and Rust call keep the original operands.

The transition operations `step x y z` (7) and `hit x y z` (8) use six
10-bit lanes with values from 0 to 511. Only `x` may carry a four-bit header.
Each reference must point to a previous Prime result. Invalid input bits
reject the row. If any lane of `x` is below the corresponding lane of `z`,
the state stays at `x` and `hit` returns 0 even if adding `y` elsewhere
would overflow. Otherwise each updated lane must fit and `hit` returns 1.
The MM0 inputs for `step` are `x, 0` on a miss or `x - z, y` on a hit.
For `hit`, the inputs to bitwise AND report sufficiency of the low three
and high three lanes. A single row alone cannot establish termination.

The four signed 16-bit components of each input run from high to low.
`mulq` (33) selects component `z < 4` of the Hamilton product.
`spin` (10) conjugates the left input first. `dot` (9) returns the scalar
component of that conjugated product and requires a literal zero in slot 3.
The two MM0 addends sum the contributions from left components 0 and 1,
then 2 and 3, retaining their signs and positions. The signed result lies
between −4294967296 and 4294967296. A `Signed` result can feed `times`.
A reference in a `crt` slot requires a `Word`, even when both values are zero.

For `crt x y z` (13), each operand is a literal or a previous Word result.
The residues must satisfy `x < 3`, `y < 4` and `z < 5`. With
`s = 40*x + 45*y + 36*z`, both theorems check the subtraction
`s - (s / 60) * 60` using integer division. The result is below 60
and has the three requested residues. For example, `crt 0 0 1` returns 36.

For `tick x y 0` (14), `y` must be positive. The two addends are one
and the number of Euclidean divisions left after the first remainder.
The divisor strictly decreases, and the last division counts even when
its remainder is zero. For example, `tick 64 8 0` gives 1.
The row checks the operands and step count. Checking the sequence of
remainders in `program.nodes` is a separate obligation.

### Quotients and remainders

Both conventions require a nonzero divisor `y` and a literal zero in
slot three. The first two operands may refer to earlier Word results.

| Operations | Dividend | Adjusted dividend t | Remainder | Pair for x = 8, y = 4 |
| --- | --- | --- | --- | --- |
| 11 quot, 12 rem | x > 0 | x - 1 | 1 through y | (1, 4) |
| 30 div, 31 mod | Any word | x | 0 through y - 1 | (2, 0) |

For a quotient, let `h = t / 2` with integer division. The receiver checks
the sum of `2 * (h / y)` and the bit indicating `2 * (h % y) + t % 2 >= y`.
For a remainder it checks the difference `x - (t / y) * y`.
`checked_division` recovers the exact integer value from the checked word.
The intermediate products fit in a word, including when `x` is maximal.

### Counting bits and empty slots

The second and third operands must be literal zero. The receiver derives
the two arithmetic inputs independently from the first operand. It checks
the sum or difference and the carry or borrow in the MM0 columns.
`checked_count` proves that the integer result lies between 0 and 64,
so the checked word also gives the exact count.

| Operation | First operand | Arithmetic checked |
| --- | --- | --- |
| 4 count | A literal or a Board or Matrix reference | For `w = x`, add the low bit to the number of ones in `w >> 1`. |
| 17 shell | A literal or a Cell reference below 64 | Apply the same split to `w = x >> 3`. |
| 6 eyes | A literal or a Slots reference | Subtract the number of nonzero two-bit groups in bits 0 to 59 from 30. Bits 60 to 63 do not contribute. |

### Cells and frame slots

The receiver rebuilds both inputs of each column from the source operands.
It checks the same inputs in the witness and sound theorems. For a reference,
the type in the table must match the earlier result. Each unused slot must
be literal zero.

| Operation | Operand limits and reference types | Column operation and inputs |
| --- | --- | --- |
| 5 zoom | `x` Slots, `y` Word below 64 | XOR of `(x & 0xf000000000000000) \| ((x & 0x003fffffffffffff) << 6)` and `0x8000000000000000 \| y` |
| 16 cell | Both Word values below 8 | XOR of `x \| (x << 3)` and `y << 3` |
| 18 conj | `x` Cell below 64 | XOR of `x` and `x >> 3` |
| 20 shadow | `x` Slots | AND of `x` and `0x0e38e38e38e38e38` |

`zoom` discards bits 54 through 59. Its theorem name and Rust call still
bind the original operand, including these bits.

### Matrix operations

The receiver treats a board as an 8 by 8 matrix. Address `i` has row
`i / 8` and column `i % 8`. All three operations require two literal zero
padding slots. The first slot accepts a matrix literal or a reference to a
prior result of type `Matrix`. A `Word` or `Board` reference fails the type
check even when the bits agree. For example, `plane` returns a `Board`.

| Opcode | First input of the MM0 meet | Second input |
| --- | --- | --- |
| 1 pinch | Original word | Diagonal mask |
| 2 coherence | Original word | Complement of the diagonal mask |
| 3 transpose | Source bit at `8 * (i % 8) + i / 8` | All ones |

`checked_matrix` derives the result at every address from the checked
columns. For example, transposing bit 7 moves it to bit 56. The receiver
uses the `ref` delimiter to distinguish single-digit opcodes from longer
ones in theorem names.

### Address sets

Each column is one address `i` from 0 through 63. Both theorems use a
`meet` cell whose inputs the receiver reconstructs from the address.

* `plane x y 0` (15) requires six-bit words with `x & y == y`.
  The two selectors compare `i & x` to `y` on masks 7 and 56 respectively.
* `no11 0 0 0` (19) requires three literal zeros. The selectors test that
  `i & (i << 1)` vanishes on masks 14 and 48. The first includes the pair
  spanning bits 2 and 3, so address 12 fails.

`checked_board` derives membership and nonmembership from the accepted
board and these inputs. A test of one bit alone cannot certify a singleton.
For example, intersecting `plane 61 40 0` with `no11` gives both 40 and 42,
even though shifting the result right by 42 gives 1.

### Two paths in §38.25

With the same-build reference, `joint::from_joined` proves that the received
source has a parse and that every parse satisfies the board equations.
`joint::section_38_25` uses that evidence, a parse of the same source, and
an address below 64. Each conclusion depends on its own exact opcode,
literal and reference pattern in [claims.rs](crates/omega64mmx-core/src/claims.rs).
The proof works at any valid starting row. The table gives zero-based
positions in the chapter and its selector extension.

| Pattern | Required rows | Exact result set |
| --- | --- | --- |
| Three interleaved digits equal to 2 | 49 through 59 | {42} |
| Complementary blocks, no adjacent ones | 60 through 72 | {21, 42} |
| Same blocks, high block larger | preceding pattern and 73, 74 | {42} |
| Same blocks, low block larger | complementary pattern and 79, 80 | {21} |

The selector checks `book_source` on the 75 original rows and the 98-row
extension. The check uses the production parser and fixes the raw slots
at 40 through 46, 49 through 74 and, for the extension, 79 and 80.
It requires `count $43 0 0` at 44 and the strong plane (42,42) at 41.
The weaker (40,40) adds address 40 while the right shift still returns 1.

Given that check on the same source, the public success contract of
[`consume`](checks/rows/receive.rs) supplies the exact words above at every
address below 64. The general receiver can still verify other programs
against their own premises. File selection, serialization, independent
enumeration and the comparison with actual execution remain separate.

### Shifts

For distance `d` and output position `i`, the two inputs of the MM0
`meet` definition are the routed input bit and a mask bit.

| Operation | Source bit | Keep when |
| --- | --- | --- |
| shl | (i + 64 - d) mod 64 | i >= d |
| shr | (i + d) mod 64 | i + d < 64 |

A masked position still records the source bit. Changing that bit changes
the question even when the result stays zero. The stem and the Rust call
retain the original operand and distance slots. `checked_shift` derives
the result from the checked board and this wiring for every valid distance.

## Checking the generated Rust file

```sh
target/release/omega64mmx-question --verify-rust RECEIVER_GENESIS.mm0 RECEIVER_SOURCE.o64 TARGET.mm0 PROOF.mmb PROGRAM.rs
```

This mode requires the same proof checks and a complete Rust file of at most
16 MiB. The receiver derives the runtime from the locked language library's
`native_proof.rs` with `business_runtime::proved_prefix` and appends only
the entry marker to the reference. A supplied program cannot select this
prefix. Runtime extraction, including removal of proof annotations and
the external print, remains a host assumption.

The receiver parses the source once. For every valid parse, `rust_bound`
requires the same original opcode, all three raw operands or reference indices,
and all three reference flags. The imported
`check_program` contract gives byte equality through EOF and unique decoding
of the canonical calls. A reference to an earlier zero and the literal zero
remain distinct. For every row, `parsed_row` identifies the earlier results.
The decoded call satisfies `args_match` on those results, including the
single input of negation on the right side of subtraction from zero.
For the thirty-three supported operations, `exact_execution` derives each row
guard and a full trace from the parsed operands and the corresponding
arithmetic or bitwise equations. The language library's `checked_trace` and `graph_equivalence`
show that the expected sequence is a run and every complete normal run
has those arguments and results in order. A truncated prefix cannot be
a full run. With the same-build reference premise, `paired_execution`
matches every complete run to a single accepted layout for this target
and proof. Each event has the requested operands and result, including
the reversed position of the input for subtraction from zero.
This concerns the straight-line statement semantics. Ordered
rules, natural termination and the serialized clock trace have separate obligations.

The receiver checks the Rust file without executing it.
The assertion covers the adapter's successful return. It does not certify
the Rust compiler, printing, or execution of the full runtime.

File selection, the producer's parser and emitter, compilation of every
valid input, process semantics and final independent adoption remain open. The
candidate pin grants no freeze status.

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

For an independent handoff, run `sh replay.sh --export NEW_DIR` at the producer.
After both generations pass, this publishes C in the 48-file bundle layout.
The verifier obtains this repository and [manifest](spec/replay.sha256) separately.
Run `sh replay.sh --tools NEW_BIN` in that trusted checkout to build the four
checkers, including `omega64-audit` from the pinned language source. This step
builds the auditor only from that source. Keep the checkers outside the bundle.
Keep the local `checker.receipt` from that build alongside the executables.
For an older directory, rebuild with `--tools` in a fresh
directory. Place NEW_BIN first on PATH and run `sh replay.sh --offline BUNDLE`
from the checkout. The receiver locates omega64mm0-cli once and invokes all
four checkers from its directory. Before and after replay it compares the
pinned versions, local Rust inputs and four executable SHA-256 hashes with
the receipt and requires both observations to agree. This detects stale or
mixed tools. The receiver controls the checkout, build, directory and PATH.
The local receipt cannot authenticate simultaneous replacement of the build
and its record. Keep the tools and bundle stable and read-only. Replay checks
the 48 regular files, original targets, proof and recorded outputs. The
language auditor also checks the delivered main and three segment Rust files
against their checked sources and goals. For the selector, the bundle carries
the source, goals, recorded output and proof. Only production compiles and
executes the generated Rust. Retain one export
until the receiving revision finishes validation. The owner can then remove it.

```text
ch38.o64 -> compiler -> independent structural audit -> Rust execution -> compare all lines with ch38.goal
ch38.o64 + ch38.goal -> MM0 + native proof -> K1 closed checker
ch38.goal + MM0 -> conditional conversion with an open hypothesis per row
                     -> MM1 -> MMB + same MM0 -> mm0-c
```

The native checker receives a separate source and ordered goals. It checks
the raw reference edges and 33 fixed rules without using the producer evaluator.
Both compiler and business Rust compile as single files. The compiler uses
Linux libc renameat2 with RENAME_NOREPLACE to publish a directory. Its
runtime and the 33 word operations come from .o64. The business program
recomputes rows from literals and prior results using the same word source.
Independent goals, the frozen checker and finite enumerations catch shared
errors. See the [adoption record](https://github.com/the-omega-institute/omega64mmX/issues/19). The MM0 theorems are conditional
bit conversions. Verus checks the byte comparator. The host template follows
omegamm0 at 35e5fed with digest checked downloads. See the [host guide](.chrono-harness/USAGE.md).

## What a successful replay establishes

Before each business compilation, the pinned language auditor checks the
emitted Rust against the source edges, independent goals and a runtime prefix
from a manifest-checked program. This covers the main program, selector and
three segments in each generation. It assumes an isolated workspace with
stable files. The offline receiver checks the delivered bytes, targets and
proofs. It does not rebuild the compiler or run the selector Rust.

The [mask checker](crates/omega64mmx-core/src/claims.rs) proves with Verus
that a witness lies inside the nonempty domain and no allowed address has
unequal output bits on acceptance. It reports the first disagreement.
The fixed graph, file parsing, generation of the expected masks, and replay
control are independently reviewed Rust outside that proof. The frozen
theorem still requires its fixed board. These checks do not establish the
semantics of all generated Rust or the correctness of rustc.

Production checks 729 legal planes, 60 CRT triples, 2,016 Euclidean pairs
and all 64 cell and shadow inputs. Each of six additional batches uses one
active lane, x in 0..511 inclusive, and add and need in {0,1}. Overflow,
a guard bit and a miss in another lane are checked separately. Other packed
words have no exhaustive claim. The count 86,528/262,144 in the independent
history test assumes three equally weighted six-bit indices. An address
in two three-bit blocks changes under Morton interleaving (56 maps to 42,
42 maps to 38).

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
independent Rust replay of these concrete inputs.

The [language proof](https://github.com/the-omega-institute/omega64lang/blob/7f3702f4a5c2f3a9562af04a3ee3b12b4d515e7e/crates/omega64lang-core/src/native_proof.rs)
covers the generated domain checks and evaluation for all 33 word operations.
For B and C, the production auditor binds the verified runtime bytes and
canonical statements of the main program, selector and three segments to
independent sources and checked goals before compiling the same bytes. The
graph proof composes verified rows along prior references under that binding.
The [entry proof](https://github.com/the-omega-institute/omega64lang/blob/7f3702f4a5c2f3a9562af04a3ee3b12b4d515e7e/crates/omega64lang-core/src/business_render.rs)
proves that the complete Rust file consists of the receiver's prefix up to
the unique entry in the reference file and the exact statements for the
parsed operands. Every parse in the accepted entry grammar has the same
row count, operation codes and literal or reference operands in all three
slots. After the frozen K5 check, the receiver independently verifies the
projected graph and goals using the generated guard, arity and evaluator.
The proof shows this check accepts exactly closed graphs and constructs
the numeric trace from the checked operands. The auditor checks the layout of each
reference and reports the first incompatible slot. It also reconstructs the runtime from the pinned `.o64` predicates, machine and
row wrapper, then compares it with both the generated Rust and the verified
implementation. A second read of the source and goal bytes binds unique nodes
and observations to execution for a fixed mnemonic table. Equivalence to the
frozen parser, compilation of all valid inputs, runtime reconstruction and
extraction, printing and external tools remain outside that proof.
For a successful
ranked step the local core proves the six lane equations, header preservation
and strict decrease of their sum. A miss decreases the remaining scan length.
The independent replay and frozen checks bind this measure to the actual trace.

## Two selectors for 42

The research checker keeps all 75 rows and their reference indices from the book
program. The 23 extra cases include dynamic masks, signed arithmetic, reverse
selection of 21, word boundaries and guarded lane updates. A false hit after
the first step or a wrong intermediate borrow must fail. It checks all 98 goals and recorded
outputs. The six selector files carry source, goals, output, MM0, MM1 and
stripped MMB. The Rust checker reconstructs the statement from the source
and goals and verifies the MMB. The C checker checks it against the same
MM0. Both routes yield bit 42 under a fixed board premise. Omitting the
direction leaves bits 21 and 42. Production replay rejects that larger
target and a proof for different wiring with identical values.

## Verdicts

Run `sh replay.sh --k3 NEW_DIR` to check 16,384 single-byte MMB mutations
against both independent checkers. Both compiler generations produce the
control. The full matrix runs once after the MM0 and MMB controls match.
The directory receives the pinned versions,
four-row control and verdicts with the first changed byte and both diagnostics.
Default replay checks the first and last positions of each row. The K3
corpus exercises result-term binding in the binary declaration stream.
It is separate from native errors, other command classes and performance tests.

Four additional cases use the same selector control. End the first declaration
before its hypothesis, read an unallocated proof slot, claim reflexivity for
distinct boards, or omit the first MM1 proof. The last case checks the binary
left by a failed strict compilation. Rust and C must both reject each case.
The C diagnostic must identify the expected instruction or statement.

The manifest pins a separate 98-row binary. Change one proof operand at a
time, keeping the original MM0 and goal. Rust must report an MMB expression
mismatch and exit 1. C must fail unification at the specified UTerm and exit
255. Byte offsets start at zero. C instruction addresses are hexadecimal.

| Change | Byte offset | C address and term |
|---|---|---|
| Row 74 bit 21 reads row 54 in place of the equal-valued row 73 | 1645041 | E8933, 17167 |
| Row 84 bit 63 reads carry 61 in place of carry 62 | 1726440 | 1163B8, 21765 |
| Row 19 trial 64 minus 1 uses sub100 for sub010 at bit 0, changing only the borrow output | 1882223 | 357F0, 93 |

Recompile three complete programs as positive controls. Reusing row 54
selects only 42, intersecting row 72 with itself selects 21 and 42, and
reversing the direction in row 73 selects only 21. Each must pass both
checkers on its own. Rust rejects a substituted MM0 and MMB against the
original program. With only the MMB replaced both checkers must reject.
C must identify E849B term 15930, E849B term 17082 and E7A98 term 17,
respectively. All six cases appear separately in the production output.

The default replay and export use sed, GNU timeout and dd for
[production comparisons](checks/comparison.sh). Four substituted MM0
statements go to both checkers with the original target and original MMB.
Compare the exact row and failure class. The weaker program also has to pass
on its own, including its independent numerical target. Its extra bit 40
disappears on shifting by 42. A false observation with a matching change mask
can satisfy both conditional checks and still fail the closed arithmetic rule.

Keep the two MM1 failures, the two MMB-specific failures and native graph
and arithmetic failures separate. Mock tests check process classification
and never run the real tools. A timeout, a missing tool or a crash cannot
establish rejection. See the [counts and inputs](README.zh-CN.md#判决对照).

The bundle includes three ordered parts for [3 × 2^256](tests/ordered.rules).
The rules divide by 3, 2 and 4 in order of priority. The independently
computed exponent states are 1280, 129, 1 and 0 at the four boundaries.
Part lengths are 383, 384 and 6 rows. The final scan tries all three rules.
The research checker compares the index, local references, node records
and 773 recorded observations before using them as native and selector goals.
For each part the producer checks that the selector compiler emits the same
nodes, Rust source and native certificate. The bundle adds three files per
part, named `partN.selector.mm0`, `partN.selector.mm1` and `partN.selector.mmb`.
Both receivers check the 764, 765 and 9 selector conversions under the fixed
board premise with Rust and standard C. The trajectory checker supplies the
cross-part link by checking both boundaries against the ordered rules.
Replacing the last divisor 4 with 8 preserves the final state. Its proofs
must pass against its own target and fail against the original. Offline
replay also rejects a missing or swapped part proof.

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
[MM0 candidate](https://github.com/the-omega-institute/omega64mm0/commit/d3a424595574eda50ce776bdfe8d350abb42733c).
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

The reverse pattern needs the extension. The shift example at 40 through
46 allows an unrelated row at 44. Changing the second plane from (42,42)
to (40,40) adds address 40 while the final right shift still returns 1.
The call verifies the joint assertion internally. A public success contract
for the executable adapter and replay of the complete chapter on this
protocol remain open.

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
valid input, other operations and archive adoption remain open. The
candidate pin grants no freeze status.

# Shared checks run only with the already built and pinned tools of replay.sh.
genesis="$work/omega64mm0/spec/genesis.mm0"

# Use the same valid proof package for every receiver identity check.
(
    local_bin="$work/swapped-checkers"
    cp -R "$tools" "$local_bin"
    PATH="$local_bin:$PATH"
    mv "$local_bin/checker.receipt" "$work/original.receipt"
    expect_failure no-receipt 1 'missing local checker receipt' sh replay.sh --offline "$out"
    sed '1s/^kernel /kernel old-/' "$work/original.receipt" > "$local_bin/checker.receipt"
    expect_failure stale-receipt 1 'local checker identity mismatch' sh replay.sh --offline "$out"
    cp "$work/original.receipt" "$local_bin/checker.receipt"
    cp "$tools/mm0-c" "$local_bin/omega64mm0-cli"
    expect_failure swapped-checker 1 'local checker identity mismatch' sh replay.sh --offline "$out"
)

# Each mutation changes one low ID byte in the theorem unifier. The hash
# binds the exact table layout, offsets, command widths and control body.
run_rewire() {
    printf 'offset %s term %s to %s\n' "$1" "$2" "$3"
    printf "\\$(printf '%03o' "$(($3%256))")" | dd of="$changed" bs=1 seek="$1" conv=notrunc status=none || return 1
    expect_failure rust 1 'MMB expression mismatch' omega64mm0-cli --selectors \
        "$control.o64" "$control.goal" "$control/program.mm0" "$changed" || return 1
    instruction=$(printf 'ucmd: %X: UTerm %s\n\nunify failure at term' "$(($1-1))" "$3")
    report=$(expect_failure c 255 "$instruction" mm0-c "$changed" < "$control/program.mm0") || {
        printf '%s\n' "$report"
        return 1
    }
    printf '%s\n' "${report%%unify failure at term*}unify failure at term"
    printf "\\$(printf '%03o' "$(($2%256))")" | dd of="$changed" bs=1 seek="$1" conv=notrunc status=none || return 1
    checked=$((checked+1))
}
control="$work/planes"
printf '%s\n' 'plane 1 0 0' 'plane 1 1 0' 'meet $0 $1 0' 'or $0 $1 0' > "$control.o64"
printf '%s\n' 'plane 1 0 0 6148914691236517205' 'plane 1 1 0 12297829382473034410' 'meet 6148914691236517205 12297829382473034410 0 0' 'or 6148914691236517205 12297829382473034410 0 18446744073709551615' > "$control.goal"
"$compiler_cli" --selectors "$control.o64" "$tables" "$control"
"$mm1" compile -W -s "$control/program.mm1" "$control/program.mmb"
printf '%s  %s\n' '68f376bd034ce7dce79ec4e04f69ae95e61d943885a23841a690c1bbc184de3a' "$control/program.mmb" | sha256sum -c -
omega64mm0-cli --selectors "$control.o64" "$control.goal" "$control/program.mm0" "$control/program.mmb"
mm0-c "$control/program.mmb" < "$control/program.mm0"
changed="$work/rewired.mmb"
cp "$control/program.mmb" "$changed"
checked=0
if [ "${1-}" = --k3 ]; then
    mkdir -- "$2"
    versions > "$2/versions"
    cp "$control.o64" "$control.goal" "$control/program.mm0" "$control/program.mmb" "$2/"
    rewire_cases full run_rewire > "$2/verdicts"
    [ "$checked" = 16384 ]
else
    rewire_cases sample run_rewire
    [ "$checked" = 8 ]
fi
cmp "$control/program.mmb" "$changed"
printf 'paired MMB rejections %s\n' "$checked"

# Exercise the premise and the proof separately from the 16,384 result edits.
# The four-row digest above fixes both instruction streams and their offsets.
reject_selector_proof() {
    expect_failure "$1-rust" 1 "$2" omega64mm0-cli --selectors \
        "$control.o64" "$control.goal" "$control/program.mm0" "$changed"
    expect_failure "$1-c" "$3" "$4" mm0-c "$changed" < "$control/program.mm0"
}
change_instruction() {
    cp "$control/program.mmb" "$changed"
    printf '%b' "$2" | dd of="$changed" bs=1 seek="$1" conv=notrunc status=none
}
# End the first unifier before UHyp, refer past the proof heap, then
# replace Cong with Refl on two distinct boards. Each starts from the control.
change_instruction 52466 '\000'
reject_selector_proof absent-hyp 'invalid MMB command' 255 'ucmd: CCF2: End

unfinished hypothesis stack'
change_instruction 60113 '\004'
reject_selector_proof stale-ref 'MMB stale reference' 255 'cmd: EAD0: Ref 4

bad ref step'
change_instruction 60431 '\030'
reject_selector_proof false-refl 'MMB expression mismatch' 255 'cmd: EC0F: Refl

Refl unify failure'

# A missing MM1 proof can leave a binary behind even when -W fails.
sed "/^pub theorem row0op15ref0x1y0z0 /s/ = 'h;/;/" "$control/program.mm1" > "$work/unproved.mm1"
changed="$work/unproved.mmb"
expect_failure unproved-compile 1 'theorem declaration missing value' \
    "$mm1" compile -W -s "$work/unproved.mm1" "$changed"
reject_selector_proof unproved 'invalid MMB command' 3 'at EA84: stmt uses sorry
error: some theorems used sorry'

# Output 56 of the transpose must select input 7. Change the fixed projection
# while keeping the actual 128 -> 2^56 -> 128 goals and all applications.
for ext in mm0 mm1; do
    sed '/^def transpose56 /s/_b6 b7/b6 _b7/; /^def transpose56 /s/\$ b7 /$ b6 /' "$out/selector.$ext" > "$work/swapped.$ext"
done
expect_failure transpose-compile 1 'failed to unify' "$mm1" compile -W -s "$work/swapped.mm1" "$work/swapped.mmb"
expect_failure transpose-rust 1 'selector MM0 mismatch' omega64mm0-cli --selectors \
    "$out/selector.o64" "$out/selector.goal" "$work/swapped.mm0" "$out/selector.mmb"
expect_failure transpose-c 255 'expression mismatch' mm0-c "$out/selector.mmb" < "$work/swapped.mm0"

# Row 10 reads row 9. A miss must suppress writes across all lanes.
sed '11s/ 0$/ 1/' "$out/selector.goal" > "$work/false-hit.goal"
expect_failure false-hit 1 'selector MM0 mismatch' omega64mm0-cli --selectors \
    "$out/selector.o64" "$work/false-hit.goal" "$out/selector.mm0" "$out/selector.mmb"

# Trial 64 - 1 must borrow from the next column. Leave all row results intact.
for ext in mm0 mm1; do
    sed '/theorem calc19n0subx64y1v63[: ]/s/sub010 bad bad bad ok/sub010 bad bad ok bad/' "$out/selector.$ext" > "$work/borrow.$ext"
done
expect_failure borrow-compile 1 'failed to unify' "$mm1" compile -W -s "$work/borrow.mm1" "$work/borrow.mmb"
expect_failure borrow-rust 1 'selector MM0 mismatch' omega64mm0-cli --selectors \
    "$out/selector.o64" "$out/selector.goal" "$work/borrow.mm0" "$out/selector.mmb"
expect_failure borrow-c 255 'expression mismatch' mm0-c "$out/selector.mmb" < "$work/borrow.mm0"

# The subtract must read the wrapped result, even though it equals zero.
pair="$work/carry"
printf '%s\n' 'plus 18446744073709551615 1 0' 'minus $0 1 0' > "$pair.o64"
printf '%s\n' 'plus 18446744073709551615 1 0 0' 'minus 0 1 0 18446744073709551615' > "$pair.goal"
"$compiler_cli" --selectors "$pair.o64" "$tables" "$pair"
rustc --edition=2021 -D warnings "$pair/program.rs" -o "$pair.exe"
"$pair.exe" > "$pair.actual"
cmp "$pair.goal" "$pair.actual"
"$mm1" compile -W -s "$pair/program.mm1" "$pair.mmb"
omega64mm0-cli --selectors "$pair.o64" "$pair.goal" "$pair/program.mm0" "$pair.mmb"
mm0-c "$pair.mmb" < "$pair/program.mm0"
sed '2s/18446744073709551615$/0/' "$pair.goal" > "$pair.wrong"
expect_failure carry-wrong 1 'selector MM0 mismatch' omega64mm0-cli --selectors \
    "$pair.o64" "$pair.wrong" "$pair/program.mm0" "$pair.mmb"
sed '2s/\$0/0/' "$pair.o64" > "$pair.literal"
expect_failure carry-literal 1 'selector MM0 mismatch' omega64mm0-cli --selectors \
    "$pair.literal" "$pair.goal" "$pair/program.mm0" "$pair.mmb"

# The manifest already pins the 98-row control. Keep its MM0 fixed and
# require the first C unification failure at the specified instruction.
reject_binary() {
    expect_failure "$1-rust" 1 'MMB expression mismatch' omega64mm0-cli --selectors \
        "$out/selector.o64" "$out/selector.goal" "$out/selector.mm0" "$2"
    expect_failure "$1-c" 255 "ucmd: $3: UTerm $4

unify failure at term" mm0-c "$2" < "$out/selector.mm0"
}
edit_body() {
    cp "$out/selector.mmb" "$work/body.mmb"
    printf '%b' "$3" | dd of="$work/body.mmb" bs=1 seek="$2" conv=notrunc status=none
    reject_binary "$1" "$work/body.mmb" "$4" "$5"
}
# r74w21 reads r54w21 in place of r73w21. r84w63 reads carry 61
# instead of 62. Trial 64 - 1 uses sub100 instead of sub010 at bit 0.
edit_body body-link   1645041 '\0117\076' E8933 17167
edit_body body-carry  1726440 '\002'      1163B8 21765
edit_body body-borrow 1882223 '\0175'     357F0 93

# Prove each alternative on its own, then submit both the replacement
# statement and the binary alone against the original source and goal.
compare_direction() {
    alt="$work/$1"
    "$compiler_cli" --selectors "$alt.o64" "$tables" "$alt"
    "$mm1" compile -W -s "$alt/program.mm1" "$alt.mmb"
    omega64mm0-cli --selectors "$alt.o64" "$alt.goal" "$alt/program.mm0" "$alt.mmb"
    mm0-c "$alt.mmb" < "$alt/program.mm0"
    expect_failure "selector-$1" 1 'selector MM0 mismatch' omega64mm0-cli --selectors \
        "$out/selector.o64" "$out/selector.goal" "$alt/program.mm0" "$alt.mmb"
    reject_binary "binary-$1" "$alt.mmb" "$2" "$3"
}
sed '75s/^meet \$72 \$73 0$/meet $72 $54 0/' "$out/selector.o64" > "$work/rewired.o64"
cp "$out/selector.goal" "$work/rewired.goal"
compare_direction rewired E849B 15930

sed '75s/^meet \$72 \$73 0$/meet $72 $72 0/' "$out/selector.o64" > "$work/undirected.o64"
sed '75c\
meet 4398048608256 4398048608256 0 4398048608256' "$out/selector.goal" > "$work/undirected.goal"
compare_direction undirected E849B 17082

sed '74s/^plane 32 32 0$/plane 32 0 0/' "$out/selector.o64" > "$work/reverse.o64"
sed '74c\
plane 32 0 0 4294967295
75c\
meet 4398048608256 4294967295 0 2097152' "$out/selector.goal" > "$work/reverse.goal"
compare_direction reverse E7A98 17

sed '75s/4398046511104$/4398048608256/' "$out/selector.goal" > "$work/no-direction.goal"
expect_failure selector-extra-bit 1 'selector MM0 mismatch' omega64mm0-cli --selectors \
    "$out/selector.o64" "$work/no-direction.goal" "$out/selector.mm0" "$out/selector.mmb"

# Drop bit 1 from the mask at index 41. Both complete words now contain 40 and 42.
sed 's/^plane 42 42 0$/plane 40 40 0/' tests/ch38.o64 > "$work/weak.o64"
sed '42c\
plane 40 40 0 18374966855136706560
43c\
meet 5519032976645 18374966855136706560 0 5497558138880
46c\
meet 5497558138880 7932808202039 0 5497558138880
47c\
shr 5497558138880 42 0 1' tests/ch38.goal > "$work/weak.goal"
weak="$work/weak"
"$compiler_cli" "$work/weak.o64" "$genesis" "$weak"
"$mm1" compile -W "$weak/program.mm1" "$weak/program.mmb"
omega64mm0-cli --closed "$work/weak.o64" "$work/weak.goal" "$weak/program.mm0" "$weak/program.o64p"
omega64mm0-cli --conditional "$work/weak.goal" "$weak/program.mm0"
mm0-c "$weak/program.mmb" < "$weak/program.mm0"
rustc --edition=2021 -D warnings "$weak/program.rs" -o "$work/weak-rust"
"$work/weak-rust" > "$weak/actual"
cmp "$weak/actual" "$work/weak.goal"
expect_failure weak-integer 1 'unexpected observation at line 42,' omega64mmx-cli "$weak/actual"
expect_failure weak-graph 1 'closed proof rejected Graph(41)' omega64mm0-cli --closed \
    tests/ch38.o64 tests/ch38.goal "$weak/program.mm0" "$weak/program.o64p"

# Both selector statements use the original 75 rows. Keep the suffix
# length identical so only the changed plane can cause the first mismatch.
weaker="$work/weak-selectors"
original="$work/original-selectors"
"$compiler_cli" --selectors "$work/weak.o64" "$tables" "$weaker"
"$compiler_cli" --selectors tests/ch38.o64 "$tables" "$original"
"$mm1" compile -W -s "$weaker/program.mm1" "$weaker/program.mmb"
omega64mm0-cli --selectors "$work/weak.o64" "$work/weak.goal" "$weaker/program.mm0" "$weaker/program.mmb"
mm0-c "$weaker/program.mmb" < "$weaker/program.mm0"
expect_failure weak-selector-rust 1 'selector MM0 mismatch' omega64mm0-cli --selectors \
    tests/ch38.o64 tests/ch38.goal "$weaker/program.mm0" "$weaker/program.mmb"
failure=$(expect_failure weak-selector-c 255 'unify failure at term' mm0-c "$weaker/program.mmb" < "$original/program.mm0") || {
    printf '%s\n' "$failure"
    exit 1
}
printf '%s\n' "$failure"
case "$failure" in
    *'def r41w0 (f t: bit)'*) ;;
    *) exit 1 ;;
esac

# Same submitted MM0 statement, checked against the original goal and MMB.
compare_statement() {
    expect_failure "$1-rust" 1 "MM0 target mismatch at row $2" \
        omega64mm0-cli --conditional tests/ch38.goal "$3"
    expect_failure "$1-c" 255 "at row$2: unify failure at term" mm0-c "$out/program.mmb" < "$3"
}
compare_statement weak 41 "$weak/program.mm0"
sed '/^theorem row0:/s/observe ( hi ( lo/observe ( hi ( hi/g' "$out/program.mm0" > "$work/op.mm0"
compare_statement op 0 "$work/op.mm0"
sed '/^theorem row0:/s/d10/d11/' "$out/program.mm0" > "$work/delta.mm0"
compare_statement delta 0 "$work/delta.mm0"

# In the first row, clear bit zero of the claimed diagonal and flip its
# change bit too. The hypothesis and conversion still agree with each other.
sed '1s/9241421688590303745$/9241421688590303744/' tests/ch38.goal > "$work/false.goal"
for ext in mm0 mm1; do
    sed '/row0[: ]/ {
        s/) ( hi (/) ( lo (/2
        s/d10/d11/
    }' "$out/program.$ext" > "$work/false.$ext"
done
cp "$out/program.o64p" "$work/false.o64p"
printf '\377' | dd of="$work/false.o64p" bs=1 seek=56 conv=notrunc status=none
"$mm1" compile -W "$work/false.mm1" "$work/false.mmb"
omega64mm0-cli --conditional "$work/false.goal" "$work/false.mm0"
mm0-c "$work/false.mmb" < "$work/false.mm0"
compare_statement coordinated 0 "$work/false.mm0"
expect_failure arithmetic 1 'closed proof rejected Rule(0)' omega64mm0-cli --closed \
    tests/ch38.o64 "$work/false.goal" "$work/false.mm0" "$work/false.o64p"

# A pending goal is an error. A declaration without a proof is a warning.
sed "/^pub theorem row0 /s/= 'h;/= '?;/" "$out/program.mm1" > "$work/open.mm1"
expect_failure hole-mm1 1 '|- (observe' "$mm1" compile -W "$work/open.mm1" "$work/hole.mmb"
sed "/^pub theorem row0 /s/ = 'h;/;/" "$out/program.mm1" > "$work/warn.mm1"
expect_failure warning-mm1 1 'theorem declaration missing value' "$mm1" compile -W "$work/warn.mm1" "$work/open.mmb"
expect_failure open-mmb 3 'error: some theorems used sorry' mm0-c "$work/open.mmb" < "$out/program.mm0"
cp "$out/program.mmb" "$work/version.mmb"
printf '\000' | dd of="$work/version.mmb" bs=1 seek=4 conv=notrunc status=none
expect_failure mmb-version 255 'Wrong version' mm0-c "$work/version.mmb" < "$out/program.mm0"

# Submit corruptions to the independent trajectory checker directly so that
# a manifest mismatch cannot hide a missing semantic check.
damaged="$work/damaged"
cp -R "$out" "$damaged"
reject_trace() {
    expect_failure "$1" 1 "unexpected $damaged/$2 at byte" omega64mmx-cli --trajectory "$damaged"
}
for variant in missing repeat swap state cutoff; do
    case "$variant" in
        missing) sed '2d' "$out/trajectory" ;;
        repeat) sed '2p' "$out/trajectory" ;;
        swap) sed -n '1p; 2h; 3{p; x; p;}' "$out/trajectory" ;;
        state) sed '2s/129 1/128 1/' "$out/trajectory" ;;
        cutoff) sed '2s/continue/halt/' "$out/trajectory" ;;
    esac > "$damaged/trajectory"
    reject_trace "$variant" trajectory
done
cp "$out/trajectory" "$damaged/trajectory"
sed '3s/ 0$/ 1/' "$out/part2.actual" > "$damaged/part2.actual"
reject_trace conclusion part2.actual
cp "$out/part2.actual" "$damaged/part2.actual"
sed '1d' "$out/part1.o64" > "$damaged/part1.o64"
reject_trace guard part1.o64
sed -n '1h; 2{p; x; p;}; 3,$p' "$out/part1.o64" > "$damaged/part1.o64"
reject_trace order part1.o64
cp "$out/part1.o64" "$damaged/part1.o64"

# An alternative last denominator still misses and produces the same
# terminal state. Its own closed and conditional proofs must pass.
sed 's/^0 2$/0 3/' tests/ordered.rules > "$work/other.rules"
"$compiler_cli" --ordered "$work/other.rules" "$genesis" "$work/other"
cmp "$work/other/trajectory" "$out/trajectory"
rustc --edition=2021 -D warnings "$work/other/part2.rs" -o "$work/alternate"
"$work/alternate" > "$work/other/part2.actual"
"$mm1" compile -W "$work/other/part2.mm1" "$work/other/part2.mmb"
omega64mm0-cli --closed "$work/other/part2.o64" "$work/other/part2.actual" \
    "$work/other/part2.mm0" "$work/other/part2.o64p"
mm0-c "$work/other/part2.mmb" < "$work/other/part2.mm0"
build_part_selectors "$work/other/part2" "$work/other-selectors"
verify_part_selectors "$work/other/part2"
expect_failure foreign-selector-target 1 'selector MM0 mismatch' omega64mm0-cli --selectors \
    "$out/part2.o64" "$out/part2.actual" "$work/other/part2.selector.mm0" "$work/other/part2.selector.mmb"
expect_failure foreign-selector-proof 1 'MMB expression mismatch' omega64mm0-cli --selectors \
    "$out/part2.o64" "$out/part2.actual" "$out/part2.selector.mm0" "$work/other/part2.selector.mmb"
expect_failure foreign-selector-c 255 'ucmd: D6B2: UTerm 3

unify failure at term' mm0-c "$work/other/part2.selector.mmb" < "$out/part2.selector.mm0"
cp "$work/other/part2."* "$damaged/"
reject_trace same-name part2.o64
expect_failure foreign-part 1 'part2.o64: FAILED' sh replay.sh --offline "$damaged"
cp "$out/part2."* "$damaged/"
cp "$out/part0.selector.mmb" "$damaged/part1.selector.mmb"
expect_failure swapped-selector 1 'part1.selector.mmb: FAILED' sh replay.sh --offline "$damaged"
mv "$damaged/part1.selector.mmb" "$work/swapped-proof"
expect_failure missing-selector 1 'expected 48 regular files, got 47' sh replay.sh --offline "$damaged"
cp "$out/part1.selector.mmb" "$damaged/"
cp "$damaged/part1.o64p" "$damaged/.extra"
expect_failure undeclared 1 'expected 48 regular files, got 49' sh replay.sh --offline "$damaged"
mv "$damaged/.extra" "$work/extra"
mv "$damaged/part1.o64p" "$work/missing"
expect_failure absent-proof 1 'expected 48 regular files, got 47' sh replay.sh --offline "$damaged"

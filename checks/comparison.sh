# Shared checks run only with the already built and pinned tools of replay.sh.

# Use the same valid proof package for every receiver identity check.
(
    local_bin="$work/swapped-checkers"
    cp -R "$tools" "$local_bin"
    PATH="$local_bin:$PATH"
    tools=$local_bin
    mv "$local_bin/checker.receipt" "$work/original.receipt"
    expect_receiver_failure no-receipt 'missing local checker receipt' "$out"
    sed '1s/^kernel /kernel old-/' "$work/original.receipt" > "$local_bin/checker.receipt"
    expect_receiver_failure stale-receipt 'local checker identity mismatch' "$out"
    cp "$work/original.receipt" "$local_bin/checker.receipt"
    cp "$tools/mm0-c" "$local_bin/omega64mm0-cli"
    expect_receiver_failure swapped-checker 'local checker identity mismatch' "$out"
)

# Check the actual four-row pair, then expose each sound bit to the
# original 16,384 same-width, opposite-value substitutions.
control="$work/planes"
printf '%s\n' 'plane 1 0 0' 'plane 1 1 0' 'meet $0 $1 0' 'or $0 $1 0' > "$control.o64"
printf '%s\n' 'plane 1 0 0 6148914691236517205' 'plane 1 1 0 12297829382473034410' 'meet 6148914691236517205 12297829382473034410 0 0' 'or 6148914691236517205 12297829382473034410 0 18446744073709551615' > "$control.goal"
compile_input --selectors "$control.o64" "$genesis" "$control"
"$mm1" compile -W -s "$control/program.mm1" "$control/program.mmb"
printf '%s  %s\n' 'eea88e866da70ea50599fa0d5e217d56c1244a190d33933abeb436efb7b637ff' "$control/program.mmb" | sha256sum -c -
verify_business "$control.o64" "$control/program"
audit_business "$business_audit" "$control.o64" "$control.goal" "$control/program.rs" "$trusted_program"
for ext in mm0 mm1; do
    name_columns < "$control/program.$ext" > "$control/columns.$ext"
done
"$mm1" compile -W -s "$control/columns.mm1" "$control/columns.mmb"
printf '%s  %s\n' '26f1dd2ba7230b8bbdd66dfea00e9fe4da854097e425efb0836c9c5851feeb90' "$control/columns.mmb" | sha256sum -c -
omega64mm0-cli verify --genesis "$genesis" --target "$control/columns.mm0" --proof "$control/columns.mmb" --require-witness
mm0-c "$control/columns.mmb" < "$control/columns.mm0"
changed="$work/rewired.mmb"
cp "$control/columns.mmb" "$changed"
checked=0
rewire_cases sample run_rewire
[ "$checked" = 8 ]
cmp "$control/columns.mmb" "$changed"
printf 'paired MMB rejections %s\n' "$checked"

# Structural errors use the unmodified production layout.
reject_proof() {
    expect_failure "$1-rust" 1 "$2" omega64mm0-cli verify --genesis "$genesis" \
        --target "$3" --proof "$4" --require-witness
    expect_failure "$1-c" "$5" "$6" mm0-c "$4" < "$3"
}
change_instruction() {
    cp "$control/program.mmb" "$changed"
    printf '%b' "$2" | dd of="$changed" bs=1 seek="$1" conv=notrunc status=none
}
change_instruction 37946 '\000'
reject_proof absent-hyp 'invalid MMB command' "$control/program.mm0" "$changed" 255 'ucmd: 943A: End

unfinished hypothesis stack'
change_instruction 40781 '\004'
reject_proof stale-ref 'MMB stale reference' "$control/program.mm0" "$changed" 255 'cmd: 9F4C: Ref 4

bad ref step'
change_instruction 40913 '\030'
reject_proof false-refl 'MMB expression mismatch' "$control/program.mm0" "$changed" 255 'cmd: 9FD1: Refl

Refl unify failure'
sed "/^pub theorem row0op15ref0x1y0z0_witness /s/ = 'h;/;/" "$control/program.mm1" > "$work/unproved.mm1"
expect_failure unproved-compile 1 'theorem declaration missing value' \
    "$mm1" compile -W -s "$work/unproved.mm1" "$work/unproved.mmb"
reject_proof unproved 'invalid MMB command' "$control/program.mm0" "$work/unproved.mmb" 3 'at 9F00: stmt uses sorry
error: some theorems used sorry'

# Both alternative proofs must succeed on their own source before any
# cross-check. For equal values even the stripped MMB stays unchanged.
if [ "$mode" = --k3 ]; then
    (
        seed=0
        while [ "$seed" -lt 64 ]; do
            for variant in original rewire subtract; do
                case "$variant" in
                    original) last='plus $0 $1 0' ;;
                    rewire) last='plus $2 $1 0' ;;
                    subtract) last='minus $0 $1 0' ;;
                esac
                case_dir="$work/native-$seed-$variant"
                printf '%s\n' "plus $seed 0 0" 'plus 64 0 0' "plus 0 $seed 0" "$last" > "$case_dir.o64"
                compile_input "$case_dir.o64" "$genesis" "$case_dir"
                bounded_run "$mm1" compile -W -s "$case_dir/program.mm1" "$case_dir/program.mmb"
                verify_business "$case_dir.o64" "$case_dir/program"
                printf '%s seed=%s %s accepted\n' "$generation" "$seed" "$variant"
                if [ "$variant" = original ]; then
                    original=$case_dir
                    continue
                fi
                if [ "$variant" = rewire ]; then
                    cmp "$original/program.mmb" "$case_dir/program.mmb"
                fi
                expect_failure "$generation-$seed-$variant-target" 1 'Name(3)' \
                    omega64mmx-receive "$genesis" "$original.o64" \
                    "$case_dir/program.mm0" "$case_dir/program.mmb" "$case_dir/program.rs"
                expect_failure "$generation-$seed-$variant-rust" 1 'Row(3)' \
                    omega64mmx-receive "$genesis" "$original.o64" \
                    "$original/program.mm0" "$original/program.mmb" "$case_dir/program.rs"
            done
            bounded_run "$scratch/native-k3" "$seed" >> "$work/native-verdicts"
            seed=$((seed+1))
        done
        [ "$(wc -l < "$work/native-verdicts")" -eq 16512 ]
    )
fi

# Changed goals must reach the independent business judgment directly.
reject_goal() {
    expect_failure "$1" 1 "business goal row $2: K5 Rule($2)" \
        "$business_audit" --business "$3" "$4" "$5" "$trusted_program"
}
sed '11s/ 0$/ 1/' "$out/selector.goal" > "$work/false-hit.goal"
reject_goal false-hit 10 "$out/selector.o64" "$work/false-hit.goal" "$out/selector.rs"
sed '75s/4398046511104$/4398048608256/' "$out/selector.goal" > "$work/no-direction.goal"
reject_goal selector-extra-bit 74 "$out/selector.o64" "$work/no-direction.goal" "$out/selector.rs"

# Reject the fixed transpose projection even if a caller changes both inputs.
for ext in mm0 mm1; do
    sed '/^def transpose56 /s/_b6 b7/b6 _b7/; /^def transpose56 /s/\$ b7 /$ b6 /' "$out/selector.$ext" > "$work/swapped.$ext"
done
expect_failure transpose-rust 1 'MMB expression mismatch' omega64mm0-cli verify --genesis "$genesis" \
    --target "$work/swapped.mm0" --proof "$out/selector.mmb" --require-witness
expect_failure transpose-c 255 'expression mismatch' mm0-c "$out/selector.mmb" < "$work/swapped.mm0"

# Row 20 uses sub010 in the positive remainder proof. Flip its outgoing borrow.
for ext in mm0 mm1; do
    sed '/theorem row20op12ref0x64y8z0_sound/s/sub010 bad bad bad ok/sub010 bad bad ok bad/' "$out/selector.$ext" > "$work/borrow.$ext"
done
expect_failure borrow-compile 1 'failed to unify' "$mm1" compile -W -s "$work/borrow.mm1" "$work/borrow.mmb"
expect_failure borrow-rust 1 'Proof("MMB expression mismatch")' omega64mmx-receive \
    "$genesis" "$out/selector.o64" "$work/borrow.mm0" "$out/selector.mmb" "$out/selector.rs"
expect_failure borrow-c 255 'ucmd: BFB2: URef 1' mm0-c "$out/selector.mmb" < "$work/borrow.mm0"

pair="$work/carry"
printf '%s\n' 'plus 18446744073709551615 1 0' 'minus $0 1 0' > "$pair.o64"
printf '%s\n' 'plus 18446744073709551615 1 0 0' 'minus 0 1 0 18446744073709551615' > "$pair.goal"
compile_input --selectors "$pair.o64" "$genesis" "$pair"
compile_rust "$pair/program.rs" "$pair.exe" "$pair.o64" "$pair.goal"
run_rust "$pair.exe" > "$pair.actual"
cmp "$pair.goal" "$pair.actual"
"$mm1" compile -W -s "$pair/program.mm1" "$pair/program.mmb"
verify_business "$pair.o64" "$pair/program"
sed '2s/18446744073709551615$/0/' "$pair.goal" > "$pair.wrong"
reject_goal carry-wrong 1 "$pair.o64" "$pair.wrong" "$pair/program.rs"
sed '2s/\$0/0/' "$pair.o64" > "$pair.literal"
expect_failure carry-literal 1 'Name(1)' omega64mmx-receive \
    "$genesis" "$pair.literal" "$pair/program.mm0" "$pair/program.mmb" "$pair/program.rs"

# 42 + 0 yields the word of 6 * 7 and contains no multiplication. Rename the
# accepted addition to the product's row. Both proof checkers still accept
# it with unchanged MMB bytes. The receiver has to notice the missing product.
product="$work/product"
sum="$work/sum"
printf '%s\n' 'times 6 7 0' > "$product.o64"
printf '%s\n' 'plus 42 0 0' > "$sum.o64"
for base in "$product" "$sum"; do
    compile_input "$base.o64" "$genesis" "$base"
    "$mm1" compile -W -s "$base/program.mm1" "$base/program.mmb"
    verify_business "$base.o64" "$base/program"
done
for ext in mm0 mm1; do
    sed 's/row0op22ref0x42y0z0/row0op23ref0x6y7z0/' "$sum/program.$ext" > "$work/shortcut.$ext"
done
"$mm1" compile -W -s "$work/shortcut.mm1" "$work/shortcut.mmb"
cmp "$sum/program.mmb" "$work/shortcut.mmb"
omega64mm0-cli verify --genesis "$genesis" --target "$work/shortcut.mm0" --proof "$work/shortcut.mmb" --require-witness
mm0-c "$work/shortcut.mmb" < "$work/shortcut.mm0"
expect_failure product-shortcut 1 'Slots(0)' omega64mmx-receive \
    "$genesis" "$product.o64" "$work/shortcut.mm0" "$work/shortcut.mmb" "$product/program.rs"

# The manifest fixes the exact 98-row binary. Check the active instruction.
edit_body() {
    cp "$out/selector.mmb" "$work/body.mmb"
    printf '%b' "$3" | dd of="$work/body.mmb" bs=1 seek="$2" conv=notrunc status=none
    reject_proof "$1" 'MMB expression mismatch' "$out/selector.mm0" "$work/body.mmb" 255 "ucmd: $4"
}
edit_body body-link 75844 '\010' '12843: UTerm 8'
edit_body body-carry 80395 '\165' '13A0A: UTerm 117'
edit_body body-last 80531 '\001' '13A92: URef 1'
edit_body body-borrow 49069 '\175' 'BFAC: UTerm 125'

# Compare positions independently of the receiver's row diagnostic.
first_change() {
    offset=$(cmp -l "$1" "$2" | awk 'NR == 1 {print $1-1}')
    [ "$offset" = "$3" ]
}
compare_direction() {
    alt="$work/$1"
    compile_input --selectors "$alt.o64" "$genesis" "$alt"
    "$mm1" compile -W -s "$alt/program.mm1" "$alt/program.mmb"
    verify_business "$alt.o64" "$alt/program"
    audit_business "$business_audit" "$alt.o64" "$alt.goal" "$alt/program.rs" "$trusted_program"
    first_change "$out/selector.mm0" "$alt/program.mm0" "$2"
    expect_failure "selector-$1" 1 "Name($3)" omega64mmx-receive \
        "$genesis" "$out/selector.o64" "$alt/program.mm0" "$alt/program.mmb" "$alt/program.rs"
    if [ "$1" = rewired ]; then
        cmp "$out/selector.mmb" "$alt/program.mmb"
        expect_failure rewired-rust 1 'Row(74)' omega64mmx-receive \
            "$genesis" "$out/selector.o64" "$out/selector.mm0" "$out/selector.mmb" "$alt/program.rs"
    else
        reject_proof "binary-$1" 'MMB expression mismatch' "$out/selector.mm0" "$alt/program.mmb" 255 "ucmd: $4"
    fi
}
sed '75s/^meet \$72 \$73 0$/meet $72 $54 0/' "$out/selector.o64" > "$work/rewired.o64"
cp "$out/selector.goal" "$work/rewired.goal"
compare_direction rewired 214700 74

sed '75s/^meet \$72 \$73 0$/meet $72 $72 0/' "$out/selector.o64" > "$work/undirected.o64"
sed '75c\
meet 4398048608256 4398048608256 0 4398048608256' "$out/selector.goal" > "$work/undirected.goal"
compare_direction undirected 214701 74 '1274B: UTerm 8'

sed '74s/^plane 32 32 0$/plane 32 0 0/' "$out/selector.o64" > "$work/reverse.o64"
sed '74c\
plane 32 0 0 4294967295
75c\
meet 4398048608256 4294967295 0 2097152' "$out/selector.goal" > "$work/reverse.goal"
compare_direction reverse 211890 73 '12552: UTerm 8'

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
compile_input "$work/weak.o64" "$genesis" "$weak"
"$mm1" compile -W -s "$weak/program.mm1" "$weak/program.mmb"
verify_business "$work/weak.o64" "$weak/program"
compile_rust "$weak/program.rs" "$work/weak-rust" "$work/weak.o64" "$work/weak.goal"
run_rust "$work/weak-rust" > "$weak/actual"
cmp "$weak/actual" "$work/weak.goal"
expect_failure weak-integer 1 'unexpected observation at line 42,' omega64mmx-cli "$weak/actual"
expect_failure weak-graph 1 'Name(41)' omega64mmx-receive \
    "$genesis" tests/ch38.o64 "$weak/program.mm0" "$weak/program.mmb" "$weak/program.rs"
compile_input --selectors "$work/weak.o64" "$genesis" "$work/weak-selectors"
for ext in mm0 mm1 nodes rs; do
    cmp "$weak/program.$ext" "$work/weak-selectors/program.$ext"
done
reject_proof weak-selector 'MMB expression mismatch' "$out/program.mm0" "$weak/program.mmb" 255 'ucmd: E3C2: UTerm 7'
reject_proof weak-statement 'MMB expression mismatch' "$weak/program.mm0" "$out/program.mmb" 255 'ucmd: E3C2: UTerm 5'

# The first diagonal bit is one. Changing the selected input as well
# as the asserted value gives a valid conversion of the wrong statement.
sed '1s/9241421688590303745$/9241421688590303744/' tests/ch38.goal > "$work/false.goal"
for ext in mm0 mm1; do
    sed '/theorem row0op1ref0x/s/meet11 bad ok/meet10 ok bad/' "$out/program.$ext" > "$work/false.$ext"
done
"$mm1" compile -W -s "$work/false.mm1" "$work/false.mmb"
omega64mm0-cli verify --genesis "$genesis" --target "$work/false.mm0" --proof "$work/false.mmb" --require-witness
mm0-c "$work/false.mmb" < "$work/false.mm0"
reject_goal arithmetic 0 tests/ch38.o64 "$work/false.goal" "$out/program.rs"
expect_failure coordinated 1 'Wiring(0)' omega64mmx-receive \
    "$genesis" tests/ch38.o64 "$work/false.mm0" "$work/false.mmb" "$out/program.rs"
sed '/theorem row0op1ref0x/s/meet11 bad ok/meet10 bad ok/' "$out/program.mm0" > "$work/op.mm0"
sed '/theorem row0op1ref0x/s/meet11 bad ok/meet11 ok bad/' "$out/program.mm0" > "$work/delta.mm0"
for variant in op delta false; do
    case $variant in
        delta) site='9844: UTerm 1' ;;
        op|false) site='9842: UTerm 8' ;;
    esac
    reject_proof "$variant" 'MMB expression mismatch' "$work/$variant.mm0" "$out/program.mmb" 255 "ucmd: $site"
done

sed "/^pub theorem row0op1ref0x.*_witness /s/= 'h;/= '?;/" "$out/program.mm1" > "$work/open.mm1"
expect_failure hole-mm1 1 '|- (board' "$mm1" compile -W -s "$work/open.mm1" "$work/hole.mmb"
sed "/^pub theorem row0op1ref0x.*_witness /s/ = 'h;/;/" "$out/program.mm1" > "$work/warn.mm1"
expect_failure warning-mm1 1 'theorem declaration missing value' "$mm1" compile -W -s "$work/warn.mm1" "$work/open.mmb"
reject_proof open-mmb 'invalid MMB command' "$out/program.mm0" "$work/open.mmb" 3 'error: some theorems used sorry'
cp "$out/program.mmb" "$work/version.mmb"
printf '\000' | dd of="$work/version.mmb" bs=1 seek=4 conv=notrunc status=none
expect_failure mmb-version 255 'Wrong version' mm0-c "$work/version.mmb" < "$out/program.mm0"

# Submit corruptions to the independent trajectory checker directly so that
# a manifest mismatch cannot hide a missing semantic check.
damaged="$work/damaged"
cp -R "$out" "$damaged"

# The receiver keeps both the request and the expected observations. Even a
# valid proof for a different connection cannot establish this request.
(
    question="$repo/tests/axis.o64"
    goal="$repo/tests/axis.goal"
    original="$out/axis"
    other="$work/axis-other"
    sed '44s/\$41 /$16 /' "$question" > "$work/axis-equal.o64"
    expect_failure axis-equal 1 'Name(43)' omega64mmx-receive \
        "$genesis" "$work/axis-equal.o64" "$original.mm0" "$original.mmb" "$original.rs"
    sed '196s/\$193 /$190 /' "$question" > "$other.o64"
    compile_input "$other.o64" "$genesis" "$other"
    "$mm1" compile -W -s "$other/program.mm1" "$other/program.mmb"
    verify_business "$other.o64" "$other/program"
    expect_failure axis-rewired 1 'Name(195)' omega64mmx-receive \
        "$genesis" "$question" "$other/program.mm0" "$other/program.mmb" "$other/program.rs"
    expect_failure axis-foreign-rust 1 'Row(195)' omega64mmx-receive \
        "$genesis" "$question" "$original.mm0" "$original.mmb" "$other/program.rs"
    expect_failure axis-original-source 1 'business Rust row 195: line 1058, byte 26883:' \
        "$business_audit" --business "$question" "$goal" "$other/program.rs" "$trusted_program"
    expect_failure axis-original-goal 1 'Premise(195)' "$business_audit" --business \
        "$other.o64" "$goal" "$other/program.rs" "$trusted_program"
    sed '225s/ 0$/ 1/' "$original.actual" > "$damaged/axis.actual"
    reject_goal axis-false-result 224 "$question" "$damaged/axis.actual" "$original.rs"
    expect_receiver_failure axis-execution 'axis.actual: FAILED' "$damaged"
    cp "$original.actual" "$damaged/"
    mv "$damaged/axis.mmb" "$work/absent-axis.mmb"
    expect_receiver_failure axis-absent 'expected 43 regular files, got 42' "$damaged"
    mv "$work/absent-axis.mmb" "$damaged/axis.mmb"
    verify_bundle "$damaged"
)
# Nodes 54 and 73 have equal values. Only the original reference is valid.
sed 's/^74 75 meet board64 3 72 73 /74 75 meet board64 3 72 54 /' "$out/selector.nodes" > "$damaged/selector.nodes"
expect_failure selector-rewire 1 'node 74 source line 75: reference bits or raw operands differ' omega64mmx-cli --selectors "$damaged"
sed '/^95 96 tick /s/ 0$/ 1/' "$out/selector.nodes" > "$damaged/selector.nodes"
expect_failure selector-remainder 1 'node 95 source line 96: step 1: expected remainder 0, got 1' omega64mmx-cli --selectors "$damaged"
cp "$out/selector.nodes" "$damaged/selector.nodes"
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

# Both low-lane substitutions end at the same state. Only 4 preserves
# the exact MMB with the table of used slots in this proof format.
for alternative in 3 4; do
    other="$work/other-$alternative"
    sed "s/^0 2$/0 $alternative/" tests/ordered.rules > "$other.rules"
    compile_input --ordered "$other.rules" "$genesis" "$other"
    cmp "$other/trajectory" "$out/trajectory"
    sed "s/^hit 0 0 2 0$/hit 0 0 $alternative 0/" "$work/part2.goal" > "$other.goal"
    compile_rust "$other/part2.rs" "$other/native" "$other/part2.o64" "$other.goal"
    run_rust "$other/native" > "$other/part2.actual"
    cmp "$other.goal" "$other/part2.actual"
    "$mm1" compile -W -s "$other/part2.mm1" "$other/part2.mmb"
    verify_business "$other/part2.o64" "$other/part2"
    if [ "$alternative" = 4 ]; then
        cmp "$out/part2.mmb" "$other/part2.mmb"
    else
        reject_proof low-selector-proof 'MMB expression mismatch' "$out/part2.mm0" "$other/part2.mmb" 255 'ucmd: 9CED: UTerm 124'
    fi
    first_change "$out/part2.mm0" "$other/part2.mm0" 36020
    expect_failure "foreign-selector-target-$alternative" 1 'Name(5)' omega64mmx-receive \
        "$genesis" "$out/part2.o64" "$other/part2.mm0" "$other/part2.mmb" "$other/part2.rs"
    expect_failure "foreign-selector-rust-$alternative" 1 'Row(5)' omega64mmx-receive \
        "$genesis" "$out/part2.o64" "$out/part2.mm0" "$out/part2.mmb" "$other/part2.rs"
done

# Moving the miss to the high half changes the proof as well.
sed 's/^0 2$/0 1073741824/' tests/ordered.rules > "$work/high.rules"
compile_input --ordered "$work/high.rules" "$genesis" "$work/high"
cmp "$work/high/trajectory" "$out/trajectory"
"$mm1" compile -W -s "$work/high/part2.mm1" "$work/high/part2.mmb"
verify_business "$work/high/part2.o64" "$work/high/part2"
reject_proof foreign-selector-proof 'MMB expression mismatch' "$out/part2.mm0" "$work/high/part2.mmb" 255 'ucmd: 9D02: UTerm 9'
cp "$work/other-3/part2."* "$damaged/"
reject_trace same-name part2.o64
expect_receiver_failure foreign-part 'part2.o64: FAILED' "$damaged"
cp "$out/part2."* "$damaged/"
cp "$out/part0.mmb" "$damaged/part1.mmb"
expect_receiver_failure swapped-selector 'part1.mmb: FAILED' "$damaged"
mv "$damaged/part1.mmb" "$work/swapped-proof"
expect_receiver_failure missing-selector 'expected 43 regular files, got 42' "$damaged"
cp "$out/part1.mmb" "$damaged/"
cp "$damaged/part1.mm0" "$damaged/.extra"
expect_receiver_failure undeclared 'expected 43 regular files, got 44' "$damaged"
mv "$damaged/.extra" "$work/extra"
mv "$damaged/part1.mm0" "$work/missing"
expect_receiver_failure absent-proof 'expected 43 regular files, got 42' "$damaged"

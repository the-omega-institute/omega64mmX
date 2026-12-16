# Shared checks run only with the already built and pinned tools of replay.sh.
. ./checks/verdict.sh
compiler_cli="$work/omega64lang/target/release/omega64lang-cli"
genesis="$work/omega64mm0/spec/genesis.mm0"
mm1="$work/reference/debug/mm0-rs"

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

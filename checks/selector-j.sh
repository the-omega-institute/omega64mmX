#!/bin/sh
# Actual production compiler/proof/receiver invocation for the WO-0006 fixtures.
# Args: verified B/C compiler, independently built checker directory, mm0-rs,
# fresh output directory. The caller supplies these pinned tools, never a PATH
# search or compiler-generated expected trace. Exits at the first failed gate.
set -eu
[ "$#" = 4 ] || exit 2
compiler=$1 checkers=$2 mm1=$3 out=$4
case "$out" in /*) ;; *) printf 'expected absolute output directory\n' >&2; exit 2 ;; esac
[ ! -e "$out" ] || exit 2
mkdir "$out"
sha256sum "$compiler" "$checkers/omega64mmx-receive" "$checkers/mm0-c" \
    "$checkers/omega64mm0-cli" "$checkers/genesis.mm0" "$mm1"
for name in forward inverse forward-inverse inverse-forward equal-outgoing \
    full-forward full-inverse full-forward-inverse full-inverse-forward; do
    source="$PWD/tests/selector-j-$name.o64"
    goal="$PWD/tests/selector-j-$name.goal"
    generated="$out/$name"
    sha256sum "$source" "$goal"
    env -i LC_ALL=C PATH= "$compiler" "$source" "$checkers/genesis.mm0" "$generated"
    "$mm1" compile -W -s "$generated/program.mm1" "$generated/program.mmb"
    "$checkers/omega64mmx-receive" "$checkers/genesis.mm0" "$source" \
        "$generated/program.mm0" "$generated/program.mmb" "$generated/program.rs"
    "$checkers/omega64mm0-cli" verify --genesis "$checkers/genesis.mm0" \
        --target "$generated/program.mm0" --proof "$generated/program.mmb" --require-witness
    "$checkers/mm0-c" "$generated/program.mmb" < "$generated/program.mm0"
    rustc --edition=2021 -O "$generated/program.rs" -o "$generated/native"
    "$generated/native" > "$generated/actual"
    cmp "$goal" "$generated/actual"
    sha256sum "$generated/program.rs" "$generated/program.mm0" \
        "$generated/program.mm1" "$generated/program.mmb" "$generated/actual"
    printf '%s compiler/proof/receiver/native-output PASS\n' "$name"
done

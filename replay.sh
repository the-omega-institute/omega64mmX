#!/bin/sh
set -eu
. ./checks/verdict.sh
kernel=beb259655fe3ecd7259184fc938723ee43d8bd7c
compiler=a6a2659695e8e760bffcb8661b4434264517a0ab
reference=f5e4a27485eb932f4321b7d71fed8462958ebe7c
digest=2be833469879688ffff787477dc9c373ad28040511205726aa972f8d90c6ea6b
versions() {
    printf 'kernel %s\ncompiler %s\nreference %s\n' "$kernel" "$compiler" "$reference"
}

prepare_checkers() {
    mkdir -- "$1"
    cp -- "$bin/omega64mm0-cli" "$work/mm0-c" target/release/omega64mmx-cli "$1/"
    checker_record "$1" > "$1/checker.receipt"
}

# The consumer supplies this checkout, its manifest and its own checker binaries.
verify_bundle() {
    [ -d "$1" ] && [ ! -L "$1" ] || return 2
    check_local_tools "$tools"
    before=$record
    root=$(pwd -P)
    (
        CDPATH='' cd -P "$1"
        count=0
        for f in * .[!.]* ..?*; do
            if [ -L "$f" ]; then
                printf 'unexpected link %s\n' "$f" >&2
                exit 1
            fi
            if [ ! -e "$f" ]; then continue; fi
            [ -f "$f" ] || exit 1
            count=$((count+1))
        done
        if [ "$count" != 48 ]; then
            printf 'expected 48 regular files, got %s\n' "$count" >&2
            exit 1
        fi
        versions | cmp - versions
        sha256sum --strict -c "$root/spec/replay.sha256"
    )
    "$tools/omega64mm0-cli" --closed tests/ch38.o64 tests/ch38.goal "$1/program.mm0" "$1/program.o64p"
    "$tools/omega64mm0-cli" --conditional tests/ch38.goal "$1/program.mm0"
    "$tools/mm0-c" "$1/program.mmb" < "$1/program.mm0"
    "$tools/omega64mmx-cli" "$1/actual"
    "$tools/omega64mmx-cli" --selectors "$1"
    "$tools/omega64mm0-cli" --selectors "$1/selector.o64" "$1/selector.goal" "$1/selector.mm0" "$1/selector.mmb"
    "$tools/mm0-c" "$1/selector.mmb" < "$1/selector.mm0"
    "$tools/omega64mmx-cli" --trajectory "$1"
    for segment in part0 part1 part2; do
        base="$1/$segment"
        "$tools/omega64mm0-cli" --closed "$base.o64" "$base.actual" "$base.mm0" "$base.o64p"
        "$tools/omega64mm0-cli" --conditional "$base.actual" "$base.mm0"
        "$tools/mm0-c" "$base.mmb" < "$base.mm0"
        verify_part_selectors "$base"
    done
    check_local_tools "$tools"
    if [ "$before" != "$record" ]; then
        printf 'checker identity changed during replay\n' >&2
        return 1
    fi
    printf '%s\n' "$record"
    sha256sum tests/ordered.rules tests/ch38.o64 tests/ch38.goal spec/catalog.json spec/replay.sha256
}

# The trajectory checker binds source and actual before the receiver uses them.
verify_part_selectors() {
    "$tools/omega64mm0-cli" --selectors "$1.o64" "$1.actual" "$1.selector.mm0" "$1.selector.mmb"
    "$tools/mm0-c" "$1.selector.mmb" < "$1.selector.mm0"
}

build_part_selectors() {
    "$compiler_cli" --selectors "$1.o64" "$tables" "$2"
    for ext in nodes rs o64p; do
        cmp "$1.$ext" "$2/program.$ext"
    done
    mv "$2/program.mm0" "$1.selector.mm0"
    mv "$2/program.mm1" "$1.selector.mm1"
    "$mm1" compile -W -s "$1.selector.mm1" "$1.selector.mmb"
}

case "$#:${1-}" in
    2:--offline)
        case "$2" in /*) bundle=$2 ;; *) bundle=./$2 ;; esac
        checker=$(command -v omega64mm0-cli) || exit 1
        case "$checker" in /*) ;; *) checker=./$checker ;; esac
        tools=${checker%/*}
        verify_bundle "$bundle"
        printf 'verified offline evidence against independent inputs\n'
        exit 0 ;;
    0:) ;;
    2:--export|2:--tools|2:--k3)
        [ -n "$2" ] && [ ! -e "$2" ] && [ ! -L "$2" ] || exit 2 ;;
    *) printf 'usage: sh replay.sh [--tools NEW_DIR | --export NEW_DIR | --k3 NEW_DIR | --offline BUNDLE]\n' >&2; exit 2 ;;
esac

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
fetch_source() {
    mkdir "$work/$1"
    git -C "$work/$1" init -q
    git -C "$work/$1" fetch -q --depth=1 "https://github.com/the-omega-institute/$1.git" "$2"
    git -C "$work/$1" checkout -q --detach "$2"
    cargo build --locked --release --manifest-path "$work/$1/Cargo.toml"
}
unset CARGO_TARGET_DIR
fetch_source omega64mm0 "$kernel"
(cd "$work/omega64mm0" && sha256sum -c spec/K0.sha256)
cargo build --locked --release
bin="$work/omega64mm0/target/release"
curl -fsSL "https://codeload.github.com/the-omega-institute/mm0/tar.gz/$reference" -o "$work/mm0.tar.gz"
printf '%s  %s\n' "$digest" "$work/mm0.tar.gz" | sha256sum -c -
tar -xzf "$work/mm0.tar.gz" -C "$work"
src="$work/mm0-$reference"
gcc -O2 "$src/mm0-c/main.c" -o "$work/mm0-c"
if [ "${1-}" = --tools ]; then
    case "$2" in /*) tools=$2 ;; *) tools=./$2 ;; esac
    prepare_checkers "$tools"
    check_local_tools "$tools"
    printf 'checker sources %s %s\n' "$kernel" "$reference"
    printf '%s\n' "$record"
    exit 0
fi
fetch_source omega64lang "$compiler"
compiler_cli="$work/omega64lang/target/release/omega64lang-cli"
mm1="$work/reference/debug/mm0-rs"
grep -Fx "source = \"git+https://github.com/the-omega-institute/omega64mm0?rev=$kernel#$kernel\"" "$work/omega64lang/Cargo.lock"
out="$work/observations"
"$compiler_cli" tests/ch38.o64 "$work/omega64mm0/spec/genesis.mm0" "$out"
rustc --version
rustc --edition=2021 -D warnings "$out/program.rs" -o "$work/native"
printf 'standalone Rust compiled\n'
"$work/native" > "$out/actual"

CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked --quiet --manifest-path "$src/mm0-rs/Cargo.toml" --target-dir "$work/reference" --no-default-features --bin mm0-rs
"$mm1" compile -W "$out/program.mm1" "$out/program.mmb"
target/release/omega64mmx-cli --selector-inputs "$out"
tables="$work/omega64mm0/spec/selectors.mm0"
selected="$work/selected"
"$compiler_cli" --selectors "$out/selector.o64" "$tables" "$selected"
rustc --edition=2021 -D warnings "$selected/program.rs" -o "$work/selected-native"
"$work/selected-native" > "$out/selector.actual"
mv "$selected/program.mm0" "$out/selector.mm0"
mv "$selected/program.mm1" "$out/selector.mm1"
"$mm1" compile -W -s "$out/selector.mm1" "$out/selector.mmb"
trace="$work/ordered"
"$compiler_cli" --ordered tests/ordered.rules "$work/omega64mm0/spec/genesis.mm0" "$trace"
for part in part0 part1 part2; do
    rustc --edition=2021 -D warnings "$trace/$part.rs" -o "$work/$part"
    "$work/$part" > "$trace/$part.actual"
    "$mm1" compile -W "$trace/$part.mm1" "$trace/$part.mmb"
    build_part_selectors "$trace/$part" "$work/$part-selectors"
done
mv "$trace"/* "$out/"
versions > "$out/versions"
tools="$work/checkers"
prepare_checkers "$tools"
PATH="$tools:$PATH"
verify_bundle "$out"
. ./checks/comparison.sh
if [ "${1-}" = --export ]; then
    mkdir -- "$2"
    cp -- "$out"/* "$2/"
fi
printf 'verified production bundle against independent inputs\n'

#!/bin/sh
set -eu
kernel=7c9ba32dce394837b7baa8e90f552ea255fc823a
compiler=18ffbe26d20fb2ab4a42056afa31829a7dea9a88
reference=f5e4a27485eb932f4321b7d71fed8462958ebe7c
digest=2be833469879688ffff787477dc9c373ad28040511205726aa972f8d90c6ea6b
versions() {
    printf 'kernel %s\ncompiler %s\nreference %s\n' "$kernel" "$compiler" "$reference"
}

# The consumer supplies this checkout, its manifest and its own checker binaries.
verify_bundle() {
    [ -d "$1" ] && [ ! -L "$1" ] || return 2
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
        if [ "$count" != 33 ]; then
            printf 'expected 33 regular files, got %s\n' "$count" >&2
            exit 1
        fi
        versions | cmp - versions
        sha256sum --strict -c "$root/spec/replay.sha256"
    )
    omega64mm0-cli --closed tests/ch38.o64 tests/ch38.goal "$1/program.mm0" "$1/program.o64p"
    omega64mm0-cli --conditional tests/ch38.goal "$1/program.mm0"
    mm0-c "$1/program.mmb" < "$1/program.mm0"
    omega64mmx-cli "$1/actual"
    omega64mmx-cli --trajectory "$1"
    for segment in part0 part1 part2; do
        base="$1/$segment"
        omega64mm0-cli --closed "$base.o64" "$base.actual" "$base.mm0" "$base.o64p"
        omega64mm0-cli --conditional "$base.actual" "$base.mm0"
        mm0-c "$base.mmb" < "$base.mm0"
    done
    versions
    sha256sum tests/ordered.rules tests/ch38.o64 tests/ch38.goal spec/catalog.json spec/replay.sha256
}

case "$#:${1-}" in
    2:--offline)
        case "$2" in /*) bundle=$2 ;; *) bundle=./$2 ;; esac
        verify_bundle "$bundle"
        printf 'verified offline evidence against independent inputs\n'
        exit 0 ;;
    0:) ;;
    2:--export|2:--tools)
        [ -n "$2" ] && [ ! -e "$2" ] && [ ! -L "$2" ] || exit 2 ;;
    *) printf 'usage: sh replay.sh [--tools NEW_DIR | --export NEW_DIR | --offline BUNDLE]\n' >&2; exit 2 ;;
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
    mkdir -- "$2"
    cp -- "$bin/omega64mm0-cli" "$work/mm0-c" target/release/omega64mmx-cli "$2/"
    printf 'checker sources %s %s\n' "$kernel" "$reference"
    sha256sum -- "$2/omega64mm0-cli" "$2/mm0-c" "$2/omega64mmx-cli"
    exit 0
fi
fetch_source omega64lang "$compiler"
out="$work/observations"
"$work/omega64lang/target/release/omega64lang-cli" tests/ch38.o64 "$work/omega64mm0/spec/genesis.mm0" "$out"
rustc --version
rustc --edition=2021 -D warnings "$out/program.rs" -o "$work/native"
printf 'standalone Rust compiled\n'
"$work/native" > "$out/actual"

CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked --quiet --manifest-path "$src/mm0-rs/Cargo.toml" --target-dir "$work/reference" --no-default-features --bin mm0-rs
"$work/reference/debug/mm0-rs" compile -W "$out/program.mm1" "$out/program.mmb"
trace="$work/ordered"
"$work/omega64lang/target/release/omega64lang-cli" --ordered tests/ordered.rules "$work/omega64mm0/spec/genesis.mm0" "$trace"
for part in part0 part1 part2; do
    rustc --edition=2021 -D warnings "$trace/$part.rs" -o "$work/$part"
    "$work/$part" > "$trace/$part.actual"
    "$work/reference/debug/mm0-rs" compile -W "$trace/$part.mm1" "$trace/$part.mmb"
done
mv "$trace"/* "$out/"
versions > "$out/versions"
PATH="$bin:$work:$(pwd -P)/target/release:$PATH"
verify_bundle "$out"
(CDPATH='' cd "$out" && sha256sum trajectory part*)
. ./checks/comparison.sh
if [ "$#" = 2 ]; then
    mkdir -- "$2"
    cp -- "$out"/* "$2/"
fi
printf 'verified production bundle against independent inputs\n'

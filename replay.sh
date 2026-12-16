#!/bin/sh
set -eu
# Every build gets its own output and reads immutable upstream source snapshots.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
kernel=4d4d83550b84ce282ac4b01a09e9dccea3d8145a
compiler=d75fb79434b70c4d72bdd45f256148d3303c45c8
reference=f5e4a27485eb932f4321b7d71fed8462958ebe7c
digest=2be833469879688ffff787477dc9c373ad28040511205726aa972f8d90c6ea6b
fetch_source() {
    mkdir "$work/$1"
    git -C "$work/$1" init -q
    git -C "$work/$1" fetch -q --depth=1 "https://github.com/the-omega-institute/$1.git" "$2"
    git -C "$work/$1" checkout -q --detach "$2"
    cargo build --locked --release --manifest-path "$work/$1/Cargo.toml"
}
unset CARGO_TARGET_DIR
fetch_source omega64mm0 "$kernel"
fetch_source omega64lang "$compiler"
cargo build --locked --release
bin="$work/omega64mm0/target/release"
out="$work/observations"
"$work/omega64lang/target/release/omega64lang-cli" tests/ch38.o64 "$work/omega64mm0/spec/genesis.mm0" "$out"
"$bin/omega64mm0-cli" tests/ch38.goal "$out/program.mm0" "$out/program.o64p"
rustc --edition=2021 --extern "omega64mm0_core=$bin/libomega64mm0_core.rlib" "$out/program.rs" -o "$work/native"
"$work/native" > "$work/actual"
target/release/omega64mmx-cli "$work/actual"

curl -fsSL "https://codeload.github.com/the-omega-institute/mm0/tar.gz/$reference" -o "$work/mm0.tar.gz"
printf '%s  %s\n' "$digest" "$work/mm0.tar.gz" | sha256sum -c -
tar -xzf "$work/mm0.tar.gz" -C "$work"
src="$work/mm0-$reference"
gcc -O2 "$src/mm0-c/main.c" -o "$work/mm0-c"
CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked --quiet --manifest-path "$src/mm0-rs/Cargo.toml" --target-dir "$work/reference" --no-default-features --bin mm0-rs
"$work/reference/debug/mm0-rs" compile -W "$out/program.mm1" "$work/program.mmb"
"$work/mm0-c" "$work/program.mmb" < "$out/program.mm0"
sha256sum tests/ch38.goal "$out/program.mm0" "$out/program.o64p" "$work/program.mmb"

#!/bin/sh
set -eu
# Every build gets its own output and reads immutable upstream source snapshots.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
kernel=26b2a574c333c776a60af796955f7d7079e31cdb
compiler=eb881f24569cec0293d4e9b86b2130491126f9a1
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
(cd "$work/omega64mm0" && sha256sum -c spec/K0.sha256)
fetch_source omega64lang "$compiler"
cargo build --locked --release
bin="$work/omega64mm0/target/release"
out="$work/observations"
"$work/omega64lang/target/release/omega64lang-cli" tests/ch38.o64 "$work/omega64mm0/spec/genesis.mm0" "$out"
"$bin/omega64mm0-cli" --closed tests/ch38.o64 tests/ch38.goal "$out/program.mm0" "$out/program.o64p"
"$bin/omega64mm0-cli" --conditional tests/ch38.goal "$out/program.mm0"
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
printf 'kernel %s\ncompiler %s\nreference %s\n' "$kernel" "$compiler" "$reference"
sha256sum tests/ch38.o64 tests/ch38.goal spec/catalog.json
(cd "$out" && sha256sum program.nodes program.rs program.mm0 program.mm1 program.o64p)
(cd "$work" && sha256sum program.mmb actual)

#!/bin/sh
set -eu
case "$#:${1-}" in
    1:--version) echo 'omega-verify 1'; exit 0 ;;
    0:|1:--verify-only) ;;
    *) exit 2 ;;
esac
sh tests/verdict.sh
cargo test --locked --workspace
cargo build --release --locked --workspace
# Export both actual libraries for the protocol call. The standalone core
# check has no --export, and its rlib alone does not carry Verus contracts.
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cargo metadata --locked --format-version 1 > "$dir/metadata.json"
kernel=$(jq -er '
    [.packages[] | select(.name == "omega64mm0-core") | .targets[]
     | select(.kind == ["lib"]) | .src_path]
    | if length == 1 then .[0] else error("expected one MM0 library") end
' "$dir/metadata.json")
prove() {
    .chrono-harness/bin/verus --crate-type=lib --edition=2021 --no-cheating \
        --no-external-by-default --num-threads 2 --compile "$@"
}
prove --crate-name omega64mm0_core --export "$dir/kernel.vir" \
    "$kernel" -o "$dir/libomega64mm0_core.rlib"
prove --crate-name omega64mmx_core --export "$dir/receiver.vir" \
    crates/omega64mmx-core/src/lib.rs -o "$dir/libomega64mmx_core.rlib"
prove --extern "omega64mm0_core=$dir/libomega64mm0_core.rlib" \
    --import "omega64mm0_core=$dir/kernel.vir" \
    --extern "omega64mmx_core=$dir/libomega64mmx_core.rlib" \
    --import "omega64mmx_core=$dir/receiver.vir" \
    crates/omega64mmx-cli/src/joint.rs -o "$dir/libjoint.rlib"
if [ "$#" = 0 ]; then
    sh replay.sh
fi

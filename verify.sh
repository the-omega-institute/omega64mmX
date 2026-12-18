#!/bin/sh
set -eu
case "$#:${1-}" in
    1:--version) echo 'omega-verify 1'; exit 0 ;;
    0:|1:--verify-only) ;;
    *) exit 2 ;;
esac
sh tests/verdict.sh
cargo test --locked --workspace
# Export all three actual libraries for the protocol call. The standalone core
# check has no --export, and its rlib alone does not carry Verus contracts.
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
. ./checks/verdict.sh
cargo build --release --locked --workspace --message-format=json-render-diagnostics > "$dir/release.json"
artifact() {
    jq -ser --arg field "$1" --arg name "$2" '
        [.[] | select(.reason == "compiler-artifact" and
            .target.name == $name and .target.kind == ["lib"])]
        | if length == 1 then .[0] else error("expected one built library for \($name)") end
        | if $field == "source" then .target.src_path else
            [.filenames[] | select(endswith(".rlib"))]
            | if length == 1 then .[0] else error("expected one rlib for \($name)") end end
    ' "$dir/release.json"
}
kernel=$(artifact source omega64mm0_core)
library=$(artifact library omega64mm0_core)
language=$(artifact source omega64lang_core)
# Link the independent meet proof to the receiver's release artifact.
rustc --edition=2021 --test "${kernel%/src/lib.rs}/tests/cases.rs" \
    --extern "omega64mm0_core=$library" -o "$dir/reference"
check_genesis_reference "$dir/reference"
prove() {
    .chrono-harness/bin/verus --crate-type=lib --edition=2021 --no-cheating \
        --no-external-by-default --num-threads 2 --compile "$@"
}
prove --crate-name omega64mm0_core --export "$dir/kernel.vir" \
    "$kernel" -o "$dir/libomega64mm0_core.rlib"
prove --crate-name omega64lang_core --export "$dir/language.vir" \
    "$language" -o "$dir/libomega64lang_core.rlib"
prove --crate-name omega64mmx_core --export "$dir/receiver.vir" \
    crates/omega64mmx-core/src/lib.rs -o "$dir/libomega64mmx_core.rlib"
prove --extern "omega64mm0_core=$dir/libomega64mm0_core.rlib" \
    --import "omega64mm0_core=$dir/kernel.vir" \
    --extern "omega64mmx_core=$dir/libomega64mmx_core.rlib" \
    --import "omega64mmx_core=$dir/receiver.vir" \
    --extern "omega64lang_core=$dir/libomega64lang_core.rlib" \
    --import "omega64lang_core=$dir/language.vir" \
    crates/omega64mmx-cli/src/joint.rs -o "$dir/libjoint.rlib"
if [ "$#" = 0 ]; then
    sh replay.sh
fi

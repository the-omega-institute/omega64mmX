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
build_receiver "$dir"
if [ "$#" = 0 ]; then
    sh replay.sh
fi

#!/bin/sh
set -eu
case "$#:${1-}" in
    1:--version) echo 'omega-verify 1'; exit 0 ;;
    0:|1:--verify-only) ;;
    *) exit 2 ;;
esac
sh tests/verdict.sh
cargo test --locked --workspace
# A full replay builds and verifies its own receiver from the locked libraries.
# Only the standalone check needs a separate build here.
if [ "$#" = 0 ]; then
    exec sh replay.sh
fi
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
. ./checks/verdict.sh
cargo build --release --locked --workspace --message-format=json-render-diagnostics > "$dir/release.json"
build_receiver "$dir"

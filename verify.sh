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
if [ "$#" = 0 ]; then
    sh replay.sh
fi

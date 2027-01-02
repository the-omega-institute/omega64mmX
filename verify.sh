#!/bin/sh
set -eu
case "$#:${1-}" in
    1:--version) echo 'omega-verify 1'; exit 0 ;;
    1:--k3)
        [ -n "${CHRONO_ARTIFACT_DIRECTORY-}" ] && [ -d "$CHRONO_ARTIFACT_DIRECTORY" ] || exit 2
        exec mise exec -- sh replay.sh --k3 "$CHRONO_ARTIFACT_DIRECTORY/result" ;;
    0:|1:--verify-only|1:--project-tests) ;;
    *) exit 2 ;;
esac
# The Verus reports name the checked functions and library contracts. Name the
# unproved host functions too. rust-contracts rejects any that lack this mark.
git grep -nE '^ *// verus-boundary [0-9a-f]{64} ' -- '*.rs'
sh tests/verdict.sh
sh tests/macos-host.sh
cargo test --locked --workspace
# The registered plan already ran replay in verify.omega-rows.
if [ "${1-}" = --project-tests ]; then exit 0; fi
if [ "$#" = 0 ]; then
    exec sh replay.sh
fi
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
. ./checks/verdict.sh
cargo build --release --locked --workspace --message-format=json-render-diagnostics > "$dir/release.json"
build_receiver "$dir"

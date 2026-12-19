#!/bin/sh
# Omega64 host driver. Only the receiver imports the three locked libraries.
set -eu
if [ "${9-}" != checks/rows/receive.rs ]; then
    exec .chrono-harness/bin/verus "$@"
fi
. ./checks/verdict.sh
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
registered_rows "$dir" "$@"

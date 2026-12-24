#!/bin/sh
# Omega64 host driver. Only the receiver imports the three locked libraries.
set -eu
if [ "${9-}" != checks/rows/receive.rs ]; then
    exec .chrono-harness/bin/verus "$@"
fi
# Keep stdout exclusively for the original Verus report. Replay owns the
# private build directory and consumes the library before removing it.
exec sh replay.sh --registered-rows "$@" 3>&1 >&2

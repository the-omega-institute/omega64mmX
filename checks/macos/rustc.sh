#!/bin/sh
# Task-private rustc launcher. Verify the actual compiler and ABI library on
# every invocation, including --version; retain normal source and diagnostics.
set -eu
self_dir=${0%/*}
IFS= read -r real_rustc < "$self_dir/rustc-path"
IFS= read -r checksum < "$self_dir/sha256sum-path"
"$checksum" -c "$self_dir/rustc-inputs.sha256" > /dev/null
IFS= read -r SDKROOT < "$self_dir/sdk-path"
export SDKROOT
# A native .o64 business program has no renameat2 reference, so the archive's
# object is unused there. The generated bootstrap compiler resolves its FFI
# symbol from this archive. Source and MM0 bytes are never patched.
exec "$real_rustc" -C "link-arg=$self_dir/librenameat2.a" "$@"

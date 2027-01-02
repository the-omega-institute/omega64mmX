# Sourced by replay.sh after its private scratch directory exists.
# Link a host ABI implementation; never rewrite generated compiler Rust.
prepare_macos_host() {
    [ "$(uname -s)" = Darwin ] || return 0
    host_bin="$scratch/host-bin"
    mkdir "$host_bin"
    host_rustc=$(command -v rustc) || return 1
    host_rustup=$(command -v rustup || :)
    if [ -n "$host_rustup" ] && [ "$host_rustc" -ef "$host_rustup" ]; then
        host_rustc=$("$host_rustup" which rustc) || return 1
    fi
    case "$host_rustc" in /*) ;; *) return 1 ;; esac
    if [ ! -r "${SDKROOT:-/nonexistent}/usr/lib/libSystem.tbd" ]; then
        SDKROOT=/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk
    fi
    [ -r "$SDKROOT/usr/lib/libSystem.tbd" ] || {
        printf 'macOS SDK with libSystem is required\n' >&2; return 1;
    }
    export SDKROOT
    "$host_rustc" --edition=2024 --test checks/macos/renameat2.rs -o "$host_bin/rename-test" || return $?
    "$host_bin/rename-test" || return $?
    "$host_rustc" --edition=2024 --crate-type staticlib checks/macos/renameat2.rs \
        -o "$host_bin/librenameat2.a" || return $?
    printf '%s\n' "$host_rustc" > "$host_bin/rustc-path"
    printf '%s\n' "$SDKROOT" > "$host_bin/sdk-path"
    host_sha256sum=$(command -v sha256sum) || return 1
    printf '%s\n' "$host_sha256sum" > "$host_bin/sha256sum-path"
    "$host_sha256sum" "$host_rustc" "$host_bin/librenameat2.a" "$host_sha256sum" > "$host_bin/rustc-inputs.sha256" || return $?
    cp checks/macos/rustc.sh "$host_bin/rustc" || return $?
    chmod +x "$host_bin/rustc" || return $?
    for utility in mv date; do
        case "$utility" in mv) gnu=$(command -v gmv) ;; date) gnu=$(command -v gdate) ;; esac || return 1
        [ -x "$gnu" ] || return 1
        ln -s "$gnu" "$host_bin/$utility" || return $?
    done
    sha256sum checks/macos/setup.sh checks/macos/renameat2.rs checks/macos/rustc.sh \
        "$host_bin/rustc" "$host_bin/rustc-inputs.sha256" "$host_bin/rustc-path" "$host_bin/sdk-path" || return $?
    cat "$host_bin/rustc-inputs.sha256" || return $?
    printf 'macOS host SDK %s; compiler source, MM0, proof scripts unchanged\n' "$SDKROOT"
    PATH="$host_bin:$PATH"
    export PATH
}

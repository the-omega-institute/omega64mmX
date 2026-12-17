#!/bin/sh
set -eu
. ./checks/verdict.sh
repo=$(pwd -P)
kernel=beb259655fe3ecd7259184fc938723ee43d8bd7c
compiler=a6a2659695e8e760bffcb8661b4434264517a0ab
reference=f5e4a27485eb932f4321b7d71fed8462958ebe7c
digest=2be833469879688ffff787477dc9c373ad28040511205726aa972f8d90c6ea6b
versions() {
    printf 'kernel %s\ncompiler %s\nreference %s\n' "$kernel" "$compiler" "$reference"
}

bundle_versions() {
    if [ -z "${generation:-}" ]; then
        versions
    else
        printf 'kernel %s\nreference %s\ngeneration %s\ncompiler %s\n' \
            "$kernel" "$reference" "$generation" "$boot_digest"
    fi
}

select_bootstrap_compiler() {
    boot_compiler="$handoff/$generation/compiler"
    case "$generation" in
        B) boot_digest=$boot_digest_b ;;
        C) boot_digest=$boot_digest_c ;;
    esac
}

prepare_checkers() {
    mkdir -- "$1"
    cp -- "$bin/omega64mm0-cli" "$work/mm0-c" target/release/omega64mmx-cli "$1/"
    checker_record "$1" > "$1/checker.receipt"
}

# The consumer supplies this checkout, its manifest and its own checker binaries.
verify_bundle() {
    [ -d "$1" ] && [ ! -L "$1" ] || return 2
    check_local_tools "$tools" || return 1
    before=$record
    (
        CDPATH='' cd -P "$1" || exit 1
        count=0
        for f in * .[!.]* ..?*; do
            if [ -L "$f" ]; then
                printf 'unexpected link %s\n' "$f" >&2
                exit 1
            fi
            if [ ! -e "$f" ]; then continue; fi
            [ -f "$f" ] || exit 1
            count=$((count+1))
        done
        if [ "$count" != 48 ]; then
            printf 'expected 48 regular files, got %s\n' "$count" >&2
            exit 1
        fi
        bundle_versions | cmp - versions || exit 1
        sha256sum --strict -c "${bundle_manifest:-$repo/spec/replay.sha256}"
    ) || return 1
    "$tools/omega64mm0-cli" --closed tests/ch38.o64 tests/ch38.goal "$1/program.mm0" "$1/program.o64p" || return 1
    "$tools/omega64mm0-cli" --conditional tests/ch38.goal "$1/program.mm0" || return 1
    "$tools/mm0-c" "$1/program.mmb" < "$1/program.mm0" || return 1
    "$tools/omega64mmx-cli" "$1/actual" || return 1
    "$tools/omega64mmx-cli" --selectors "$1" || return 1
    "$tools/omega64mm0-cli" --selectors "$1/selector.o64" "$1/selector.goal" "$1/selector.mm0" "$1/selector.mmb" || return 1
    "$tools/mm0-c" "$1/selector.mmb" < "$1/selector.mm0" || return 1
    "$tools/omega64mmx-cli" --trajectory "$1" || return 1
    for segment in part0 part1 part2; do
        base="$1/$segment"
        "$tools/omega64mm0-cli" --closed "$base.o64" "$base.actual" "$base.mm0" "$base.o64p" || return 1
        "$tools/omega64mm0-cli" --conditional "$base.actual" "$base.mm0" || return 1
        "$tools/mm0-c" "$base.mmb" < "$base.mm0" || return 1
        verify_part_selectors "$base" || return 1
    done
    check_local_tools "$tools" || return 1
    if [ "$before" != "$record" ]; then
        printf 'checker identity changed during replay\n' >&2
        return 1
    fi
    printf '%s\n' "$record"
    sha256sum tests/ordered.rules tests/ch38.o64 tests/ch38.goal spec/catalog.json spec/replay.sha256
}

# The trajectory checker binds source and actual before the receiver uses them.
verify_part_selectors() {
    "$tools/omega64mm0-cli" --selectors "$1.o64" "$1.actual" "$1.selector.mm0" "$1.selector.mmb" || return 1
    "$tools/mm0-c" "$1.selector.mmb" < "$1.selector.mm0"
}

build_part_selectors() {
    compile_input --selectors "$1.o64" "$tables" "$2"
    for ext in nodes rs o64p; do
        cmp "$1.$ext" "$2/program.$ext"
    done
    mv "$2/program.mm0" "$1.selector.mm0"
    mv "$2/program.mm1" "$1.selector.mm1"
    "$mm1" compile -W -s "$1.selector.mm1" "$1.selector.mmb"
}

expect_receiver_failure() {
    if [ -z "${generation:-}" ]; then
        expect_failure "$1" 1 "$2" sh replay.sh --offline "$3"
        return $?
    fi
    status=0
    report=$(verify_bundle "$3" 2>&1) || status=$?
    printf '%s exit=%s\n%s\n' "$1" "$status" "$report"
    [ "$status" = 1 ] || return 1
    case "$report" in *"$2"*) ;; *) return 1 ;; esac
}

produce_bundle() {
    compile_input "$repo/tests/ch38.o64" "$genesis" "$out"
    compile_rust "$out/program.rs" "$work/native"
    run_rust "$work/native" > "$out/actual"
    if [ -n "${generation:-}" ]; then
        check_remainders "$repo/tests/ch38.goal" < "$out/actual"
    fi
    printf 'standalone Rust compiled\n'
    "$mm1" compile -W "$out/program.mm1" "$out/program.mmb"
    "$tools/omega64mmx-cli" --selector-inputs "$out"
    selected="$work/selected"
    compile_input --selectors "$out/selector.o64" "$tables" "$selected"
    compile_rust "$selected/program.rs" "$work/selected-native"
    run_rust "$work/selected-native" > "$out/selector.actual"
    mv "$selected/program.mm0" "$out/selector.mm0"
    mv "$selected/program.mm1" "$out/selector.mm1"
    "$mm1" compile -W -s "$out/selector.mm1" "$out/selector.mmb"
    trace="$work/ordered"
    compile_input --ordered "$repo/tests/ordered.rules" "$genesis" "$trace"
    for part in part0 part1 part2; do
        compile_rust "$trace/$part.rs" "$work/$part"
        run_rust "$work/$part" > "$trace/$part.actual"
        "$mm1" compile -W "$trace/$part.mm1" "$trace/$part.mmb"
        build_part_selectors "$trace/$part" "$work/$part-selectors"
    done
    mv "$trace"/* "$out/"
    bundle_versions > "$out/versions"
}

replay_generation() {
    generation=$1
    result="$destination/$generation"
    mkdir -- "$result"
    work="$scratch/$generation"
    mkdir -- "$work"
    out="$result/bundle"
    select_bootstrap_compiler
    boot_log="$result/processes"
    bundle_manifest="$result/SHA256SUMS"
    (
        printf 'rustc %s %s\n' "$boot_rustc_digest" "$boot_rustc"
        sha256sum "$handoff/provenance" "$handoff/SHA256SUMS"
    ) > "$boot_log"
    produce_bundle
    (
        cd "$out"
        # Reuse the declared bundle members. The goals and verifiers are
        # independently fixed. These sums identify this generation's bytes.
        set -- versions
        while read -r _ file; do set -- "$@" "$file"; done < "$repo/spec/replay.sha256"
        sha256sum -- "$@"
    ) > "$bundle_manifest"
    verify_bundle "$out"
    bootstrap_rejections
    . ./checks/comparison.sh
    cp -- "$selected/program.rs" "$result/selector.rs"
    sha256sum "$result/selector.rs" >> "$boot_log"
}

generation=
bundle_manifest=
case "$#:${1-}" in
    2:--offline)
        case "$2" in /*) bundle=$2 ;; *) bundle=./$2 ;; esac
        checker=$(command -v omega64mm0-cli) || exit 1
        case "$checker" in /*) ;; *) checker=./$checker ;; esac
        tools=${checker%/*}
        verify_bundle "$bundle"
        printf 'verified offline evidence against independent inputs\n'
        exit 0 ;;
    0:) ;;
    3:--bootstrap)
        case "$2" in /*) delivery=$2 ;; *) delivery=$repo/$2 ;; esac
        case "$3" in /*) destination=$3 ;; *) destination=$repo/$3 ;; esac
        [ -n "$2" ] && [ -n "$3" ] && [ ! -e "$destination" ] && [ ! -L "$destination" ] || exit 2 ;;
    2:--export|2:--tools|2:--k3)
        [ -n "$2" ] && [ ! -e "$2" ] && [ ! -L "$2" ] || exit 2 ;;
    *) printf 'usage: sh replay.sh [--tools NEW_DIR | --export NEW_DIR | --k3 NEW_DIR | --offline BUNDLE | --bootstrap B1_DELIVERY NEW_DIR]\n' >&2; exit 2 ;;
esac

work=$(mktemp -d)
scratch=$work
trap 'rm -rf "$scratch"' EXIT
trap 'exit 1' HUP INT TERM
if [ "${1-}" = --bootstrap ]; then
    handoff="$work/b1"
    stage_delivery "$delivery" "$handoff"
    boot_digest_b=$(bootstrap_executable_digest "$handoff/B/compiler")
    boot_digest_c=$(bootstrap_executable_digest "$handoff/C/compiler")
    boot_source_digest=$(bootstrap_digest "$handoff/compiler.o64")
    boot_rustc=$(command -v rustc)
    rustup=$(command -v rustup || :)
    if [ -n "$rustup" ] && [ "$boot_rustc" -ef "$rustup" ]; then
        boot_rustc=$("$rustup" which rustc)
    fi
    case "$boot_rustc" in /*) ;; *) bootstrap_error 'rustc must resolve to an absolute path'; exit 1 ;; esac
    boot_rustc_digest=$(bootstrap_digest "$boot_rustc")
    boot_rust_version=$("$boot_rustc" --version)
    bootstrap_provenance "$boot_source_digest" "$boot_rust_version" < "$handoff/provenance" ||
        { bootstrap_error 'B1 provenance does not match the frozen kernel, source or rustc'; exit 1; }
fi
fetch_source() {
    mkdir "$work/$1"
    git -C "$work/$1" init -q
    git -C "$work/$1" fetch -q --depth=1 "https://github.com/the-omega-institute/$1.git" "$2"
    git -C "$work/$1" checkout -q --detach "$2"
    cargo build --locked --release --manifest-path "$work/$1/Cargo.toml"
}
unset CARGO_TARGET_DIR
fetch_source omega64mm0 "$kernel"
(cd "$work/omega64mm0" && sha256sum -c spec/K0.sha256)
cargo build --locked --release
bin="$work/omega64mm0/target/release"
curl -fsSL "https://codeload.github.com/the-omega-institute/mm0/tar.gz/$reference" -o "$work/mm0.tar.gz"
printf '%s  %s\n' "$digest" "$work/mm0.tar.gz" | sha256sum -c -
tar -xzf "$work/mm0.tar.gz" -C "$work"
src="$work/mm0-$reference"
gcc -O2 "$src/mm0-c/main.c" -o "$work/mm0-c"
if [ "${1-}" = --tools ]; then
    case "$2" in /*) tools=$2 ;; *) tools=./$2 ;; esac
    prepare_checkers "$tools"
    check_local_tools "$tools"
    printf 'checker sources %s %s\n' "$kernel" "$reference"
    printf '%s\n' "$record"
    exit 0
fi
mm1="$work/reference/debug/mm0-rs"
CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked --quiet --manifest-path "$src/mm0-rs/Cargo.toml" --target-dir "$work/reference" --no-default-features --bin mm0-rs
genesis="$work/omega64mm0/spec/genesis.mm0"
tables="$work/omega64mm0/spec/selectors.mm0"
tools="$work/checkers"
prepare_checkers "$tools"
PATH="$tools:$PATH"
if [ "${1-}" = --bootstrap ]; then
    mkdir -- "$destination"
    cp -- "$handoff/provenance" "$destination/provenance"
    cp -- "$handoff/SHA256SUMS" "$destination/B1.SHA256SUMS"
    cp -- "$tools/checker.receipt" "$destination/checker.receipt"
    run_bootstrap_pair replay_generation > "$destination/status" 2>&1
    [ "$pair_status" = 0 ] || { cat "$destination/status" >&2; exit 1; }
    (
        for generation in B C; do
            case "$generation" in B) other=C ;; C) other=B ;; esac
            select_bootstrap_compiler
            bundle_manifest="$destination/$generation/SHA256SUMS"
            expect_receiver_failure "$generation-receives-$other" 'versions differ' "$destination/$other/bundle" || exit 1
        done
    ) >> "$destination/status" 2>&1 || { cat "$destination/status" >&2; exit 1; }
    (cd "$destination" && sha256sum provenance B1.SHA256SUMS checker.receipt status \
        B/SHA256SUMS C/SHA256SUMS B/processes C/processes B/selector.rs C/selector.rs) > "$destination/receipt.pending"
    mv -- "$destination/receipt.pending" "$destination/replay.receipt"
    cat "$destination/status"
    exit 0
fi
fetch_source omega64lang "$compiler"
compiler_cli="$work/omega64lang/target/release/omega64lang-cli"
grep -Fx "source = \"git+https://github.com/the-omega-institute/omega64mm0?rev=$kernel#$kernel\"" "$work/omega64lang/Cargo.lock"
rustc --version
out="$work/observations"
produce_bundle
verify_bundle "$out"
. ./checks/comparison.sh
if [ "${1-}" = --export ]; then
    mkdir -- "$2"
    cp -- "$out"/* "$2/"
fi
printf 'verified production bundle against independent inputs\n'

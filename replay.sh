#!/bin/sh
set -eu
. ./checks/verdict.sh
repo=$(pwd -P)
kernel=beb259655fe3ecd7259184fc938723ee43d8bd7c
compiler=0b77ea65e30b2b141f7178de4ca7603cae7f5491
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
    cp -- "$bin/omega64mm0-cli" "$work/mm0-c" target/release/omega64mmx-cli "$business_audit" "$1/"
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
        sha256sum --strict -c "$repo/spec/replay.sha256"
    ) || return 1
    "$tools/omega64mm0-cli" --closed tests/ch38.o64 tests/ch38.goal "$1/program.mm0" "$1/program.o64p" || return 1
    "$tools/omega64mmx-cli" --tick-check "$1/program.nodes" || return 1
    "$tools/omega64mm0-cli" --conditional tests/ch38.goal "$1/program.mm0" || return 1
    "$tools/mm0-c" "$1/program.mmb" < "$1/program.mm0" || return 1
    "$tools/omega64mmx-cli" "$1/actual" || return 1
    addresses=$("$tools/omega64mmx-cli" --selectors "$1") || return 1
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
    if [ "$mode" = --offline ]; then
        verify_delivered_rust "$1" || return $?
    fi
    check_local_tools "$tools" || return 1
    if [ "$before" != "$record" ]; then
        printf 'checker identity changed during replay\n' >&2
        return 1
    fi
    printf '%s\n' 'Section 38.25, fixed board premise, 64/64 addresses. No11 has 21 members, maximum 42.' "$addresses" \
        'Interleaved node 59 = {42}. Complement with No11 node 72 = {21,42}. Forward node 74 = {42}. Reverse selector node 80 = {21}.'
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
    status=0
    report=$(verify_bundle "$3" 2>&1) || status=$?
    printf '%s exit=%s\n%s\n' "$1" "$status" "$report"
    [ "$status" = 1 ] || return 1
    case "$report" in *"$2"*) ;; *) return 1 ;; esac
}

produce_bundle() {
    compile_input "$repo/tests/ch38.o64" "$genesis" "$out"
    # The independently selected manifest pins the entire reference,
    # including the bytes before main. A local trial cannot override this pin.
    trusted_program="$work/reference.rs"
    trusted_digest=$(awk '$2=="program.rs"{ print $1 }' "$repo/spec/replay.sha256")
    bootstrap_digest_text "$trusted_digest"
    cp -- "$out/program.rs" "$trusted_program"
    compile_rust "$out/program.rs" "$work/native" "$repo/tests/ch38.o64" "$repo/tests/ch38.goal"
    run_rust "$work/native" > "$out/actual"
    check_remainders "$repo/tests/ch38.goal" < "$out/actual"
    printf 'standalone Rust compiled\n'
    "$mm1" compile -W "$out/program.mm1" "$out/program.mmb"
    "$tools/omega64mmx-cli" --selector-inputs "$out"
    selected="$work/selected"
    compile_input --selectors "$out/selector.o64" "$tables" "$selected"
    compile_rust "$selected/program.rs" "$work/selected-native" "$out/selector.o64" "$out/selector.goal"
    run_rust "$work/selected-native" > "$out/selector.actual"
    mv "$selected/program.mm0" "$out/selector.mm0"
    mv "$selected/program.mm1" "$out/selector.mm1"
    "$mm1" compile -W -s "$out/selector.mm1" "$out/selector.mmb"
    trace="$work/ordered"
    compile_input --ordered "$repo/tests/ordered.rules" "$genesis" "$trace"
    "$tools/omega64mmx-cli" --trajectory-inputs "$trace"
    for part in part0 part1 part2; do
        mv -- "$trace/$part.goal" "$work/$part.goal"
        compile_rust "$trace/$part.rs" "$work/$part" "$trace/$part.o64" "$work/$part.goal"
        run_rust "$work/$part" > "$trace/$part.actual"
        "$mm1" compile -W "$trace/$part.mm1" "$trace/$part.mmb"
        build_part_selectors "$trace/$part" "$work/$part-selectors"
    done
    mv "$trace"/* "$out/"
    bundle_versions > "$out/versions"
}

# Exercise real applications under the same per-command caps. These inputs
# and expected words are built by the receiver, outside the business bundle.
finite_cases() (
    corpus="$work/finite"
    mkdir "$corpus"
    "$tools/omega64mmx-cli" --finite-inputs "$corpus"
    for batch in finite lane0 lane1 lane2 lane3 lane4 lane5; do
        input="$corpus/$batch.o64"
        expected="$corpus/$batch.goal"
        output="$corpus/$batch"
        compile_input "$input" "$genesis" "$output"
        "$tools/omega64mm0-cli" --closed "$input" "$expected" "$output/program.mm0" "$output/program.o64p"
        compile_rust "$output/program.rs" "$output/native" "$input" "$expected"
        run_rust "$output/native" > "$output/actual"
        if [ "$batch" = finite ]; then
            mv "$output/actual" "$corpus/finite.actual"
            mv "$output/program.nodes" "$corpus/finite.nodes"
            "$tools/omega64mmx-cli" --finite-check "$corpus"
            cmp "$expected" "$corpus/finite.actual"
        else
            cmp "$expected" "$output/actual"
        fi
        printf '%s checked %s\n' "$generation" "$batch"
    done
    for lane in 0 1 2 3 4 5; do
        for op in hit step; do
            for fault in overflow guard; do
                case_id="$fault-$op-$lane"
                expect_compiler_rejection "$case_id" "invalid $op operands 1..3 on line 1" "$corpus/$case_id.o64"
            done
        done
    done
)

replay_generation() {
    generation=$1
    started=$(date +%s%N)
    result="$destination/$generation"
    mkdir -- "$result"
    work="$scratch/$generation"
    mkdir -- "$work"
    out="$result/bundle"
    select_bootstrap_compiler
    boot_log="$result/processes"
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
    ) > "$result/SHA256SUMS"
    verify_bundle "$out"
    bootstrap_rejections
    finite_cases
    . ./checks/comparison.sh
    cp -- "$selected/program.rs" "$result/selector.rs"
    sha256sum "$result/selector.rs" >> "$boot_log"
    finished=$(date +%s%N)
    printf '%s wall_ns %s\n' "$generation" "$((finished-started))"
}

clone_language() {
    language="$scratch/omega64lang"
    git init -q "$language"
    git -C "$language" fetch -q --depth=1 https://github.com/the-omega-institute/omega64lang.git "$compiler"
    checkout_language_revision "$language" "$compiler"
    tree=$(git -C "$language" rev-parse 'HEAD^{tree}')
    printf 'omega64lang commit %s tree %s\n' "$compiler" "$tree"
    (cd "$language" && cargo build --release --locked --bin omega64-audit)
    business_audit="$language/target/release/omega64-audit"
    audit_digest=$(bootstrap_digest "$business_audit")
}

prepare_bootstrap() {
    boot_rustc=$(command -v rustc) || return 1
    rustup=$(command -v rustup || :)
    if [ -n "$rustup" ] && [ "$boot_rustc" -ef "$rustup" ]; then
        boot_rustc=$("$rustup" which rustc) || return 1
    fi
    case "$boot_rustc" in /*) ;; *) bootstrap_error 'rustc must resolve to an absolute path'; return 1 ;; esac
    boot_rustc_digest=$(bootstrap_digest "$boot_rustc") || return 1
    boot_rust_version=$("$boot_rustc" --version) || return 1
    if [ "$mode" != --bootstrap ]; then
        delivery="$scratch/language-delivery"
        (
            cd "$language"
            PATH="${boot_rustc%/*}:$PATH" sh verify.sh --bootstrap "$delivery"
        )
    fi
    handoff="$scratch/b1"
    stage_delivery "$delivery" "$handoff" || return 1
    boot_digest_b=$(bootstrap_executable_digest "$handoff/B/compiler") || return 1
    boot_digest_c=$(bootstrap_executable_digest "$handoff/C/compiler") || return 1
    boot_source_digest=$(bootstrap_digest "$handoff/compiler.o64") || return 1
    bootstrap_provenance "$boot_source_digest" "$boot_rust_version" < "$handoff/provenance" ||
        { bootstrap_error 'B1 provenance does not match the frozen kernel, source or rustc'; return 1; }
}

check_pair() {
    run_bootstrap_pair replay_generation > "$destination/status" 2>&1
    [ "$pair_status" = 0 ] || { cat "$destination/status" >&2; return 1; }
    (
        for generation in B C; do
            case "$generation" in B) other=C ;; C) other=B ;; esac
            select_bootstrap_compiler
            expect_receiver_failure "$generation-receives-$other" 'versions differ' "$destination/$other/bundle" || exit 1
        done
    ) >> "$destination/status" 2>&1 || { cat "$destination/status" >&2; return 1; }
    cat "$destination/status"
}

publish_result() {
    # Rename from within the destination's filesystem after the checks pass.
    publish_dir=$(mktemp -d -- "$(dirname -- "$2")/.omega64-replay.XXXXXXXX")
    cp -- "$1/"* "$publish_dir/"
    mv -T -n -- "$publish_dir" "$2"
    [ ! -e "$publish_dir" ] || bootstrap_error 'output path already exists'
}

generation=
mode=${1-}
case "$#:${1-}" in
    2:--offline)
        require_language_pin "$compiler"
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

require_language_pin "$compiler"
work=$(mktemp -d)
scratch=$work
publish_dir=
trap 'rm -rf "$scratch"; if [ -n "$publish_dir" ]; then rm -rf -- "$publish_dir"; fi' EXIT
trap 'exit 1' HUP INT TERM
unset CARGO_TARGET_DIR
clone_language
if [ "$mode" != --tools ]; then prepare_bootstrap; fi
git init -q "$work/omega64mm0"
git -C "$work/omega64mm0" fetch -q --depth=1 https://github.com/the-omega-institute/omega64mm0.git "$kernel"
git -C "$work/omega64mm0" checkout -q --detach "$kernel"
cargo build --locked --release --manifest-path "$work/omega64mm0/Cargo.toml"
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
    printf 'checker sources %s %s %s\n' "$kernel" "$reference" "$compiler"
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
if [ "$mode" != --bootstrap ]; then destination="$scratch/results"; fi
mkdir -- "$destination"
cp -- "$handoff/provenance" "$destination/provenance"
cp -- "$handoff/SHA256SUMS" "$destination/B1.SHA256SUMS"
cp -- "$tools/checker.receipt" "$destination/checker.receipt"
check_pair
generation=
case "$mode" in
--bootstrap)
    (cd "$destination" && sha256sum provenance B1.SHA256SUMS checker.receipt status \
        B/SHA256SUMS C/SHA256SUMS B/processes C/processes B/selector.rs C/selector.rs) > "$destination/receipt.pending"
    mv -- "$destination/receipt.pending" "$destination/replay.receipt"
    ;;
--export)
    out="$destination/C/bundle"
    versions > "$out/versions"
    publish_result "$out" "$2"
    ;;
--k3)
    for file in program.mm0 program.mmb; do cmp "$scratch/B/planes/$file" "$scratch/C/planes/$file"; done
    control="$scratch/C/planes"
    changed="$scratch/rewired.mmb"
    cp -- "$control/program.mmb" "$changed"
    k3="$scratch/k3"
    mkdir -- "$k3"
    versions > "$k3/versions"
    cp -- "$scratch/C/planes.o64" "$scratch/C/planes.goal" "$control/program.mm0" "$control/program.mmb" "$k3/"
    checked=0
    rewire_cases full run_rewire > "$k3/verdicts"
    [ "$checked" = 16384 ]
    cmp "$control/program.mmb" "$changed"
    publish_result "$k3" "$2"
    ;;
esac
if [ "$mode" != --bootstrap ]; then
    cat "$destination/provenance" "$destination/B1.SHA256SUMS" "$destination/B/processes" "$destination/C/processes"
fi
printf 'verified production bundle against independent inputs\n'

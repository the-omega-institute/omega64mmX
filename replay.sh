#!/bin/sh
set -eu
. ./checks/verdict.sh
. ./checks/throat42.sh
. ./checks/agency_gain.sh
. ./checks/agency_boundary.sh
repo=$(pwd -P)
genesis_digest=2a56278cb75031f40e541793fa6b6903673329f955861870e1b3c7fce7b849f1
compiler_source=e1f90da4fbf869e28145534b46885de216e939e0410f855e1789e440fc9977dd
reference=f5e4a27485eb932f4321b7d71fed8462958ebe7c
digest=2be833469879688ffff787477dc9c373ad28040511205726aa972f8d90c6ea6b
bundle_artifacts='program.nodes program.rs program.mm0 program.mm1 program.mmb actual trajectory
part0.actual part0.mm0 part0.mm1 part0.mmb part0.nodes part0.o64 part0.rs
part1.actual part1.mm0 part1.mm1 part1.mmb part1.nodes part1.o64 part1.rs
part2.actual part2.mm0 part2.mm1 part2.mmb part2.nodes part2.o64 part2.rs
selector.o64 selector.goal selector.mm0 selector.mm1 selector.mmb selector.actual selector.nodes selector.rs
axis.mm0 axis.mm1 axis.mmb axis.actual axis.nodes axis.rs'
versions() {
    printf 'kernel %s\ncompiler %s\nreference %s\n' "$kernel" "$compiler" "$reference"
}

bundle_versions() {
    versions || return 1
    if [ -z "${generation:-}" ]; then
        printf 'generation C\n'
    else
        printf 'generation %s\ncompiler-executable %s\n' "$generation" "$boot_digest"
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
    cp -- "$bin/omega64mm0-cli" "$work/mm0-c" \
        "$work/receiver-target/release/omega64mmx-cli" \
        "$work/omega64mmx-receive" "$business_audit" "$work/genesis-reference" "$1/"
    cp -- "$work/omega64mm0/spec/genesis.mm0" "$1/"
    checker_record "$1" > "$1/checker.receipt"
}

bundle_checksums() (
    CDPATH='' cd -P "$1" || return 1
    sha256sum -- $bundle_artifacts
)

verify_business() (
    source=$1 base=$2
    "$tools/omega64mmx-receive" "$genesis" "$source" \
        "$base.mm0" "$base.mmb" "$base.rs" || return $?
    "$tools/mm0-c" "$base.mmb" < "$base.mm0"
)

# The consumer supplies this checkout, its manifest and its own checker binaries.
verify_bundle() {
    [ -d "$1" ] && [ ! -L "$1" ] || return 2
    check_local_tools "$tools" || return 1
    before=$record
    check_genesis_reference "$tools/genesis-reference" || return 1
    (
        CDPATH='' cd -P "$1" || exit 1
        set -- versions $bundle_artifacts
        expected=$#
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
        if [ "$count" != "$expected" ]; then
            printf 'expected %s regular files, got %s\n' "$expected" "$count" >&2
            exit 1
        fi
        for f do
            [ -f "$f" ] || { printf 'missing archive member %s\n' "$f" >&2; exit 1; }
        done
        bundle_versions | cmp - versions || exit 1
        manifest_members=$(awk '{ print $2 }' "$repo/spec/replay.sha256") || exit 1
        [ "$manifest_members" = "$(printf '%s\n' $bundle_artifacts)" ] ||
            { printf '%s\n' 'archive manifest members differ' >&2; exit 1; }
        sha256sum --strict -c "$repo/spec/replay.sha256"
    ) || return 1
    claim source "$1/program.rs" verify_business "$repo/tests/ch38.o64" "$1/program" || return 1
    "$tools/omega64mmx-cli" --tick-check "$1/program.nodes" || return 1
    "$tools/omega64mmx-cli" "$1/actual" || return 1
    addresses=$("$tools/omega64mmx-cli" --selectors "$1") || return 1
    claim source "$1/selector.rs" verify_business "$1/selector.o64" "$1/selector" || return 1
    # Bind the independent question, not the producer's description of it.
    claim source "$1/axis.rs" verify_business "$repo/tests/axis.o64" "$1/axis" || return 1
    "$tools/omega64mm0-cli" verify --genesis "$genesis" --target "$1/axis.mm0" \
        --proof "$1/axis.mmb" --require-witness || return 1
    cmp "$repo/tests/axis.goal" "$1/axis.actual" || return 1
    "$tools/omega64mmx-cli" --trajectory "$1" || return 1
    for segment in part0 part1 part2; do
        base="$1/$segment"
        claim source "$base.rs" verify_business "$base.o64" "$base" || return 1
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
    sha256sum tests/ordered.rules tests/ch38.o64 tests/ch38.goal tests/axis.o64 tests/axis.goal spec/catalog.json spec/replay.sha256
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
    claim output-part "$out/program.rs" run_rust "$work/native" > "$out/actual"
    claim output-part "$out/program.rs" check_remainders "$repo/tests/ch38.goal" < "$out/actual"
    claim output "$out/program.rs" cmp "$repo/tests/ch38.goal" "$out/actual"
    printf 'standalone Rust compiled\n'
    "$mm1" compile -W -s "$out/program.mm1" "$out/program.mmb"
    "$tools/omega64mmx-cli" --selector-inputs "$out"
    selected="$work/selected"
    compile_input --selectors "$out/selector.o64" "$genesis" "$selected"
    compile_rust "$selected/program.rs" "$work/selected-native" "$out/selector.o64" "$out/selector.goal"
    claim output-part "$selected/program.rs" run_rust "$work/selected-native" > "$out/selector.actual"
    claim output "$selected/program.rs" cmp "$out/selector.goal" "$out/selector.actual"
    for ext in mm0 mm1 nodes rs; do
        cp "$selected/program.$ext" "$out/selector.$ext"
    done
    "$mm1" compile -W -s "$out/selector.mm1" "$out/selector.mmb"
    trace="$work/ordered"
    compile_input --ordered "$repo/tests/ordered.rules" "$genesis" "$trace"
    "$tools/omega64mmx-cli" --trajectory-inputs "$trace"
    for part in part0 part1 part2; do
        mv -- "$trace/$part.goal" "$work/$part.goal"
        compile_rust "$trace/$part.rs" "$work/$part" "$trace/$part.o64" "$work/$part.goal"
        claim output-part "$trace/$part.rs" run_rust "$work/$part" > "$trace/$part.actual"
        claim output "$trace/$part.rs" cmp "$work/$part.goal" "$trace/$part.actual"
        "$mm1" compile -W -s "$trace/$part.mm1" "$trace/$part.mmb"
    done
    mv "$trace"/* "$out/"
    # Sixteen batches of 64 independent F4 cases, with two differences per batch.
    axis="$work/axis"
    compile_input "$repo/tests/axis.o64" "$genesis" "$axis"
    compile_rust "$axis/program.rs" "$work/axis-native" "$repo/tests/axis.o64" "$repo/tests/axis.goal"
    claim output-part "$axis/program.rs" run_rust "$work/axis-native" > "$out/axis.actual"
    claim output "$axis/program.rs" cmp "$repo/tests/axis.goal" "$out/axis.actual"
    for ext in mm0 mm1 nodes rs; do
        mv -- "$axis/program.$ext" "$out/axis.$ext"
    done
    "$mm1" compile -W -s "$out/axis.mm1" "$out/axis.mmb"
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
        "$mm1" compile -W -s "$output/program.mm1" "$output/program.mmb"
        verify_business "$input" "$output/program"
        compile_rust "$output/program.rs" "$output/native" "$input" "$expected"
        run_rust "$output/native" > "$output/actual"
        if [ "$batch" = finite ]; then
            mv "$output/actual" "$corpus/finite.actual"
            mv "$output/program.nodes" "$corpus/finite.nodes"
            bounded_run "$tools/omega64mmx-cli" --finite-check "$corpus"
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
    produce_throat42
    produce_agency_gain
    produce_agency_boundary
    { bundle_checksums "$out" && (cd "$out" && sha256sum -- versions); } > "$result/SHA256SUMS"
    verify_bundle "$out"
    bootstrap_rejections
    finite_cases
    . ./checks/comparison.sh
    sh replay.sh --offline "$out" "$generation" "$boot_digest"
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
    (cd "$language" && cargo build --release --locked \
        --target-dir "$language/target" --bin omega64-audit)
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
    [ "$boot_source_digest" = "$compiler_source" ] ||
        { bootstrap_error 'B1 source differs from pinned omega64lang compiler'; return 1; }
    canonical_provenance=$(bootstrap_provenance "$boot_source_digest" "$boot_rust_version" < "$handoff/provenance") &&
        printf '%s\n' "$canonical_provenance" | cmp -s - "$handoff/provenance" ||
        { bootstrap_error 'B1 provenance does not match source, seed digest or rustc'; return 1; }
    cmp "$handoff/B/compiler" "$handoff/C/compiler" &&
        cmp "$handoff/B/program.rs" "$handoff/C/program.rs" &&
        cmp "$handoff/B/program.nodes" "$handoff/C/program.nodes" ||
        { bootstrap_error 'B1 B/C fixed point differs'; return 1; }
}

check_pair() {
    run_bootstrap_pair replay_generation > "$destination/status" 2>&1
    # A failed check still reports what the others established. A pair that
    # exited 0 passes only with every claim about every Rust file.
    for generation in B C; do
        rust_evidence "$generation" || [ "$pair_status" != 0 ] || pair_status=1
    done >> "$destination/status" 2>&1
    # Keep a deadline (124) apart from a wrong answer for the caller too.
    [ "$pair_status" = 0 ] || { cat "$destination/status" >&2; return "$pair_status"; }
    (
        for generation in B C; do
            case "$generation" in B) other=C ;; C) other=B ;; esac
            select_bootstrap_compiler
            expect_receiver_failure "$generation-receives-$other" 'versions differ' "$destination/$other/bundle" || exit 1
            expect_failure "$generation-offline-receives-$other" 1 'versions differ' \
                sh replay.sh --offline "$destination/$other/bundle" "$generation" "$boot_digest" || exit 1
            expect_failure "$generation-offline-wrong-digest" 1 'versions differ' \
                sh replay.sh --offline "$destination/$generation/bundle" "$generation" "$boot_source_digest" || exit 1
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
# Only a generation's own replay keeps its process log.
boot_log=/dev/null
mode=${1-}
require_revision omega64lang "$compiler"
require_revision omega64mm0 "$kernel"
case "$#:${1-}" in
    2:--offline|4:--offline|5:--throat42-offline|5:--agency-gain-offline|5:--agency-boundary-offline)
        case "$2" in /*) bundle=$2 ;; *) bundle=./$2 ;; esac
        if [ "$#" = 5 ]; then
            reference_program=$5
            set -- "$1" "$2" "$3" "$4"
        fi
        shift 2
        offline_identity "$@" || exit 2
        checker=$(command -v omega64mm0-cli) ||
            { bootstrap_error 'omega64mm0-cli not found on PATH, build it with --tools'; exit 1; }
        case "$checker" in /*) ;; *) checker=./$checker ;; esac
        tools=${checker%/*}
        genesis="$tools/genesis.mm0"
        if [ "$mode" = --throat42-offline ]; then
            verify_throat42 "$bundle" "$reference_program"
        elif [ "$mode" = --agency-gain-offline ]; then
            verify_agency_gain "$bundle" "$reference_program"
        elif [ "$mode" = --agency-boundary-offline ]; then
            verify_agency_boundary "$bundle" "$reference_program"
        else
            verify_bundle "$bundle"
        fi
        printf 'verified offline evidence against independent inputs\n'
        exit 0 ;;
    0:) ;;
    13:--registered-rows)
        shift
        [ "$9" = checks/rows/receive.rs ] && [ "${10}" = -o ] && [ -n "${11}" ] || exit 2 ;;
    3:--bootstrap)
        case "$2" in /*) delivery=$2 ;; *) delivery=$repo/$2 ;; esac
        case "$3" in /*) destination=$3 ;; *) destination=$repo/$3 ;; esac
        [ -n "$2" ] && [ -n "$3" ] && [ ! -e "$destination" ] && [ ! -L "$destination" ] || exit 2 ;;
    2:--export|2:--tools|2:--k3)
        [ -n "$2" ] && [ ! -e "$2" ] && [ ! -L "$2" ] || exit 2 ;;
    *) printf 'usage: sh replay.sh [--tools NEW_DIR | --export NEW_DIR | --k3 NEW_DIR | --offline BUNDLE [GENERATION EXECUTABLE_SHA256] | --throat42-offline DIR GENERATION EXECUTABLE_SHA256 REFERENCE_RS | --agency-gain-offline DIR GENERATION EXECUTABLE_SHA256 REFERENCE_RS | --agency-boundary-offline DIR GENERATION EXECUTABLE_SHA256 REFERENCE_RS | --bootstrap B1_DELIVERY NEW_DIR]\n' >&2; exit 2 ;;
esac

work=$(mktemp -d)
scratch=$work
publish_dir=
trap 'rm -rf "$scratch"; if [ -n "$publish_dir" ]; then rm -rf -- "$publish_dir"; fi' EXIT
trap 'exit 1' HUP INT TERM
unset CARGO_TARGET_DIR
. ./checks/macos/setup.sh
prepare_macos_host
clone_language
if [ "$mode" != --tools ]; then prepare_bootstrap; fi
git init -q "$work/omega64mm0"
git -C "$work/omega64mm0" fetch -q --depth=1 https://github.com/the-omega-institute/omega64mm0.git "$kernel"
git -C "$work/omega64mm0" checkout -q --detach "$kernel"
# Keep every installed executable in this replay's private build directories.
cargo build --locked --release --manifest-path "$work/omega64mm0/Cargo.toml" \
    --target-dir "$work/omega64mm0/target"
(cd "$work/omega64mm0" && sha256sum -c spec/K0.sha256)
if [ "$mode" = --registered-rows ]; then
    cargo build --locked --release --workspace --target-dir "$work/receiver-target" \
        --message-format=json-render-diagnostics > "$work/release.json"
    build_receiver "$work" "$@"
else
    cargo build --locked --release --bin omega64mmx-cli --target-dir "$work/receiver-target" \
        --message-format=json-render-diagnostics > "$work/release.json"
    build_receiver "$work"
fi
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
tools="$work/checkers"
prepare_checkers "$tools"
genesis="$tools/genesis.mm0"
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
    bundle_versions > "$out/versions"
    publish_result "$out" "$2"
    ;;
--k3)
    for file in program.mm0 program.mmb columns.mm0 columns.mmb; do
        cmp "$scratch/B/planes/$file" "$scratch/C/planes/$file"
    done
    control="$scratch/C/planes"
    changed="$scratch/rewired.mmb"
    cp -- "$control/columns.mmb" "$changed"
    k3="$scratch/k3"
    mkdir -- "$k3"
    versions > "$k3/versions"
    cmp "$scratch/B/native-verdicts" "$scratch/C/native-verdicts"
    cp -- "$scratch/C/native-verdicts" "$k3/"
    cp -- "$scratch/C/planes.o64" "$scratch/C/planes.goal" "$control/program.mm0" "$control/program.mmb" \
        "$control/columns.mm0" "$control/columns.mmb" "$k3/"
    checked=0
    rewire_cases full run_rewire > "$k3/verdicts"
    [ "$checked" = 16384 ]
    cmp "$control/columns.mmb" "$changed"
    publish_result "$k3" "$2"
    ;;
esac
if [ "$mode" != --bootstrap ]; then
    cat "$destination/provenance" "$destination/B1.SHA256SUMS" "$destination/B/processes" "$destination/C/processes"
fi
printf 'verified production bundle against independent inputs\n'

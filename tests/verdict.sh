#!/bin/sh
set -eu
. ./checks/verdict.sh

# Only the receiver selects the generation and executable identity.
(
    digest=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
    for expected in B C; do
        offline_identity "$expected" "$digest"
        [ "$generation" = "$expected" ] && [ "$boot_digest" = "$digest" ] || exit 1
    done
    offline_identity
    [ -z "$generation" ] && [ -z "$boot_digest" ] || exit 1
    invalid() {
        rc=0
        offline_identity "$@" || rc=$?
        [ "$rc" = 2 ]
    }
    invalid B
    invalid D "$digest"
    invalid "" "$digest"
    invalid C "${digest%?}"
    invalid B "${digest%?}F"
    invalid C "$digest" extra
)

# Every import must bind both the source and the rlib to one pinned artifact.
# A failed import must stop the consumer even in a caller testing its status.
(
    kernel=1111111111111111111111111111111111111111
    compiler=2222222222222222222222222222222222222222
    jq() {
        [ "$#" = 6 ] && [ "$1 $2 $3" = '-r --arg name' ] &&
            [ "$6" = '/work dir/release.json' ] || return 98
        case "$4" in
            omega64mm0_core) repo=omega64mm0 rev=1111111111111111111111111111111111111111 ;;
            omega64lang_core) repo=omega64lang rev=2222222222222222222222222222222222222222 ;;
            *) return 98 ;;
        esac
        fault=
        if [ "$4" = "$target" ]; then fault=$scenario; fi
        case "$fault" in
            missing) return 0 ;;
            revision) rev=${rev%?}3 ;;
            longer) rev=${rev}a ;;
            abbreviated) rev=${rev%?} ;;
            origin) repo=other ;;
        esac
        printf 'git+https://github.com/the-omega-institute/%s.git?rev=%s#%s-core@0.1.0\n' "$repo" "$rev" "${4%_core}"
        printf '/locked dir/%s/src/lib.rs\n' "$4"
        [ "$fault" != no_library ] || return 0
        printf '/built dir/lib%s.rlib\n' "$4"
        case "$fault" in
            duplicate) printf 'other package\n/other/src/lib.rs\n/other.rlib\n' ;;
            two_libraries) printf '/other.rlib\n' ;;
            command) printf 'read failed\n' >&2; return 5 ;;
        esac
    }
    rustc() {
        if [ "$2" = --test ]; then
            [ "$#" = 7 ] && [ "$3" = '/locked dir/omega64mm0_core/tests/cases.rs' ] &&
                [ "$4" = --extern ] && [ "$5" = 'omega64mm0_core=/built dir/libomega64mm0_core.rlib' ] &&
                [ "$7" = '/work dir/genesis-reference' ] || return 97
            printf 'reference\n'
        else
            [ "$#" = 6 ] && [ "$2" = checks/rows/prefix.rs ] && [ "$3" = --extern ] &&
                [ "$4" = 'omega64lang_core=/built dir/libomega64lang_core.rlib' ] &&
                [ "$6" = '/work dir/prefix' ] || return 97
            printf 'prefix\n'
            return 123
        fi
    }
    check_genesis_reference() { [ "$1" = '/work dir/genesis-reference' ]; }
    run_verus() {
        [ "$#" = 14 ] && [ "$1 $2 $3 $4 $5 $6 $7 $8" = '--crate-type=lib --edition=2021 --no-cheating --no-external-by-default --num-threads 2 --compile --crate-name' ] || return 98
        case "$9" in
            omega64mm0_core|omega64lang_core) [ "${12}" = "/locked dir/$9/src/lib.rs" ] || return 96 ;;
            omega64mmx_core) [ "${12}" = crates/omega64mmx-core/src/lib.rs ] || return 96 ;;
            *) return 96 ;;
        esac
        printf '%s\n' "$9"
        if [ "$9" = omega64lang_core ]; then return "$verus_status"; fi
    }
    sha256sum() {
        [ "$#" = 2 ] && [ "$1" = -- ] || return 95
        case "$2" in
            '/built dir/libomega64mm0_core.rlib')
                digest=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa ;;
            '/built dir/libomega64lang_core.rlib')
                [ "$digest_status" = 0 ] || return "$digest_status"
                digest=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb ;;
            *) return 95 ;;
        esac
        printf '%s  %s\n' "$digest" "$2"
    }
    cmp() { return 94; }
    check_import() {
        status=0
        report=$(prepare_imports '/work dir' 2>&1) || status=$?
        [ "$status" = "$1" ] && [ "$report" = "$2" ] || {
            printf '%s %s: expected %s %s, got %s %s\n' "$target" "$scenario" "$1" "$2" "$status" "$report" >&2
            exit 1
        }
    }
    verus_status=0
    for target in omega64lang_core omega64mm0_core; do
        for scenario in revision longer origin; do
            check_import 1 "$target: unexpected Cargo package"
        done
        for scenario in missing duplicate no_library two_libraries; do
            check_import 1 "$target: expected one source and one rlib"
        done
        scenario=command
        check_import 5 'read failed'
        (
            scenario=abbreviated
            case "$target" in
                omega64mm0_core) kernel=${kernel%?} ;;
                omega64lang_core) compiler=${compiler%?} ;;
            esac
            check_import 1 "expected a pinned ${target%_core} commit"
        )
    done
    scenario=valid
    digest_status=0
    kernel_input='Cargo link input <git+https://github.com/the-omega-institute/omega64mm0.git?rev=1111111111111111111111111111111111111111#omega64mm0-core@0.1.0> source </locked dir/omega64mm0_core/src/lib.rs>
aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa  /built dir/libomega64mm0_core.rlib'
    language_input='Cargo link input <git+https://github.com/the-omega-institute/omega64lang.git?rev=2222222222222222222222222222222222222222#omega64lang-core@0.1.0> source </locked dir/omega64lang_core/src/lib.rs>'
    inputs="$kernel_input
$language_input
bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb  /built dir/libomega64lang_core.rlib"
    check_import 123 "$inputs
reference
omega64mm0_core
omega64lang_core
omega64mmx_core
prefix"
    verus_status=124
    check_import 124 "$inputs
reference
omega64mm0_core
omega64lang_core"
    digest_status=5
    check_import 5 "$kernel_input
$language_input"
)
(
    sha256sum() {
        [ "$*" = '-c -' ] && IFS= read -r expected &&
            [ "$expected" = '10b3ea571f0ce699dc4d7f1cf081e4882185eaaad0fdbbc5f23da85c14b0d434  /work dir/runtime' ] || return 98
        return "$digest_exit"
    }
    cmp() {
        [ "$#" = 2 ] && [ "$1" = '/work dir/runtime' ] && [ "$2" = checks/rows/runtime.prefix ] || return 99
        return "$prefix_exit"
    }
    for code in 0 1 124; do
        status=0 digest_exit=0 prefix_exit=$code
        check_row_prefix '/work dir/runtime' || status=$?
        [ "$status" = "$code" ] || exit 1
    done
    status=0 digest_exit=1 prefix_exit=0
    check_row_prefix '/work dir/runtime' || status=$?
    [ "$status" = 1 ]
)

# The receiver invocation preserves the original contract, imports and failure.
(
    run_verus() {
        [ "$#" = 18 ] && [ "$1 $2 $3" = '--no-cheating --no-external-by-default checks/rows/receive.rs' ] || return 98
        [ "$4" = --edition=2021 ] || return 98
        shift 4
        for pair in mm0:kernel mmx:receiver lang:language; do
            lib=omega64${pair%:*}_core
            [ "$1" = --extern ] && [ "$2" = "$lib=/work dir/lib$lib.rlib" ] &&
                [ "$3" = --import ] && [ "$4" = "$lib=/work dir/${pair#*:}.vir" ] || return 98
            shift 4
        done
        [ "$1 $2" = '-C opt-level=3' ] || return 98
        printf 'original report\n'
        return "$code"
    }
    for code in 0 1 124; do
        status=0
        report=$(verify_rows '/work dir' --no-cheating --no-external-by-default checks/rows/receive.rs 2>/dev/null) || status=$?
        [ "$status" = "$code" ] && [ "$report" = 'original report' ] || exit 1
    done
)

# The scheduled proof must feed the executable without re-proving or
# selecting another receiver. Keep the JSON stream separate from replay.
(
    prepare_imports() {
        [ "$#" = 1 ] && [ "$1" = '/work dir' ] || return 91
        printf 'imports\n'
        return "$imports"
    }
    run_verus() {
        [ "$#" = 27 ] && [ "$6 $7" = '--output-json --compile' ] &&
            [ "$8" = '--emit=link=state dir/rows.rlib,dep-info=state dir/rows.rlib.d' ] &&
            [ "$9" = checks/rows/receive.rs ] && [ "${10}" = -o ] &&
            [ "${11}" = 'state dir/rows.rlib' ] && [ "${12}" = -Zchecksum-hash-algorithm=sha256 ] ||
            return 92
        printf 'verifying receiver\n' >&2
        printf '{"original":true}\n'
        return "$proof"
    }
    sha256sum() {
        [ "$#" = 2 ] && [ "$1" = -- ] && [ "$2" = 'state dir/rows.rlib' ] || return 95
        printf 'library\n'
        return "$digest"
    }
    cat() {
        [ "$#" = 2 ] && [ "$1" = -- ] && [ "$2" = 'state dir/rows.rlib.d' ] || return 96
        printf 'dependencies\n'
        return "$deps"
    }
    cmp() {
        [ "$#" = 2 ] && [ "$1" = 'state dir/rows.rlib' ] &&
            [ "$2" = '/work dir/libreceive.rlib' ] || return 97
        printf 'compare\n'
        return "$compare"
    }
    cp() {
        [ "$#" = 3 ] && [ "$1" = -- ] && [ "$2" = 'state dir/rows.rlib' ] &&
            [ "$3" = '/work dir/libreceive.rlib' ] || return 93
        printf 'copy\n'
        return "$copy"
    }
    readlink() { [ "$*" = '-f .chrono-harness/bin/verus' ] && printf '/tools/verus\n'; }
    dirname() { [ "$*" = /tools/verus ] && printf '/tools\n'; }
    rustc() {
        [ "$#" = 13 ] && [ "$3" = -L ] && [ "$4" = '/work dir' ] && [ "$6" = /tools ] &&
            [ "$7" = --extern ] && [ "$8" = 'receive=/work dir/libreceive.rlib' ] &&
            [ "${10}" = 'omega64mm0_core=/work dir/libomega64mm0_core.rlib' ] &&
            [ "${11}" = checks/rows/main.rs ] && [ "${13}" = '/work dir/omega64mmx-receive' ] || return 94
        printf 'link\n'
        return "$link"
    }
    scheduled() {
        build_receiver '/work dir' --crate-type=lib --no-cheating --no-external-by-default \
            --num-threads 2 --output-json --compile '--emit=link=state dir/rows.rlib,dep-info=state dir/rows.rlib.d' \
            checks/rows/receive.rs -o 'state dir/rows.rlib' -Zchecksum-hash-algorithm=sha256
    }
    check_build() {
        code=0
        log=$(scheduled 3>&1 2>/dev/null) || code=$?
        [ "$code" = "$1" ] && [ "$log" = "$2" ] || {
            printf 'scheduled receiver returned %s: %s\n' "$code" "$log" >&2
            exit 1
        }
    }
    imports=0 proof=0 copy=0 link=0 compare=0 digest=0 deps=0
    original='imports
{"original":true}'
    proved="$original
row proof exit 0
library"
    ready="$proved
dependencies
copy
compare"
    (link=2; check_build 2 "$ready
link")
    check_build 0 "$ready
link"
    (imports=5; check_build 5 imports)
    (proof=124; check_build 124 "$original
row proof exit 124")
    (digest=6; check_build 6 "$proved")
    (deps=7; check_build 7 "$proved
dependencies")
    (copy=1; check_build 1 "$proved
dependencies
copy")
    (compare=1; check_build 1 "$ready")
    # Leave the original stream on fd 3 and suppress the rest.
    report=$(scheduled 3>&1 >/dev/null 2>&1)
    [ "$report" = '{"original":true}' ]
)

# Keep the Cargo output and the installed checkers bound to the same build.
(
    eval "$(sed -n '/^clone_language() {/,/^}$/p; /^prepare_checkers() {/,/^}$/p' replay.sh)"
    scratch=$(mktemp -d)
    trap 'rm -rf -- "$scratch"' EXIT
    work=$scratch
    git() {
        case "$*" in
            "init -q $scratch/omega64lang") mkdir "$scratch/omega64lang" ;;
            "-C $scratch/omega64lang fetch -q --depth=1 https://github.com/the-omega-institute/omega64lang.git $compiler") ;;
            "-C $scratch/omega64lang rev-parse HEAD^{tree}") printf 'known-tree\n' ;;
            *) return 98 ;;
        esac
    }
    checkout_language_revision() {
        [ "$1" = "$scratch/omega64lang" ] && [ "$2" = "$compiler" ]
    }
    CARGO_BUILD_TARGET_DIR=$scratch/alternate
    cargo() {
        [ "$PWD" = "$scratch/omega64lang" ] && [ "$1 $2 $3" = 'build --release --locked' ] ||
            return 98
        target=$CARGO_BUILD_TARGET_DIR
        if [ "${4-}" = --target-dir ]; then target=$5; shift 2; fi
        [ "$#" = 5 ] && [ "$4 $5" = '--bin omega64-audit' ] || return 98
        mkdir -p "$target/release"
        printf 'built auditor\n' > "$target/release/omega64-audit"
    }
    bootstrap_digest() {
        [ "$(cat "$1")" = 'built auditor' ] || return 1
        printf 'audit digest\n'
    }
    clone_language || {
        printf '%s\n' 'replay could not read the audit executable from the Cargo output' >&2
        exit 1
    }

    bin=$scratch/kernel
    mkdir -p "$bin" "$scratch/omega64mm0/spec" "$work/receiver-target/release"
    for path in "$bin/omega64mm0-cli" "$work/mm0-c" "$work/omega64mmx-receive" \
        "$work/genesis-reference" "$scratch/omega64mm0/spec/genesis.mm0"; do
        printf '%s\n' "${path##*/}" > "$path"
    done
    printf 'built research CLI\n' > "$work/receiver-target/release/omega64mmx-cli"
    checker_record() {
        [ "$(cat "$1/omega64-audit")" = 'built auditor' ] &&
            [ "$(cat "$1/omega64mmx-cli")" = 'built research CLI' ] || return 1
        printf 'record of installed tools\n'
    }
    prepare_checkers "$scratch/tools"
    [ "$(cat "$scratch/tools/checker.receipt")" = 'record of installed tools' ]
)

# Offline checks all six delivered Rust files and preserves the first failure.
(
    repo=$PWD
    tools='/own tools'
    bundle='/received bundle'
    bounded_run() {
        [ "$#" = 10 ] && [ "$1 $2 $3 $4 $5" = 'env -i LC_ALL=C PATH= /own tools/omega64-audit' ] &&
            [ "$6" = --business ] && [ "${10}" = "$bundle/program.rs" ] && [ "$work" = "$repo" ] || return 98
        case "$7|$8|$9" in
            "$repo/tests/ch38.o64|$repo/tests/ch38.goal|$bundle/program.rs") part=program ;;
            "$bundle/selector.o64|$bundle/selector.goal|$bundle/selector.rs") part=selector ;;
            "$bundle/part0.o64|$bundle/part0.actual|$bundle/part0.rs") part=part0 ;;
            "$bundle/part1.o64|$bundle/part1.actual|$bundle/part1.rs") part=part1 ;;
            "$bundle/part2.o64|$bundle/part2.actual|$bundle/part2.rs") part=part2 ;;
            "$repo/tests/axis.o64|$repo/tests/axis.goal|$bundle/axis.rs") part=axis ;;
            *) return 99 ;;
        esac
        printf '%s\n' "$part"
        [ "$part" != "$rejected" ] || return 124
    }
    rejected=
    report=$(verify_delivered_rust "$bundle")
    [ "$report" = 'program
selector
part0
part1
part2
axis' ] || exit 1
    rejected=axis
    status=0
    report=$(verify_delivered_rust "$bundle") || status=$?
    [ "$status" = 124 ] && [ "$report" = 'program
selector
part0
part1
part2
axis' ] || exit 1
    rejected=selector
    status=0
    report=$(verify_delivered_rust "$bundle") || status=$?
    [ "$status" = 124 ] && [ "$report" = 'program
selector' ] || exit 1
    rejected=part1
    status=0
    report=$(verify_delivered_rust "$bundle") || status=$?
    [ "$status" = 124 ] && [ "$report" = 'program
selector
part0
part1' ] || exit 1
)

# A partial digest listing must fail even if the command prints output.
(
    versions() { printf 'kernel pinned\n'; }
    sha256sum() {
        [ "$*" = 'Cargo.toml Cargo.lock crates/omega64mmx-core/Cargo.toml crates/omega64mmx-core/src/lib.rs crates/omega64mmx-core/src/claims.rs crates/omega64mmx-core/src/affine.rs crates/omega64mmx-core/src/arithmetic_question.rs crates/omega64mmx-core/src/arithmetic_source.rs crates/omega64mmx-cli/Cargo.toml crates/omega64mmx-cli/src/main.rs crates/omega64mmx-cli/src/joint.rs checks/rows/receive.rs checks/rows/target.rs checks/rows/clock.rs checks/rows/division.rs checks/rows/product.rs checks/rows/hamilton.rs checks/rows/lanes.rs checks/rows/transition.rs checks/rows/counts.rs checks/rows/crt.rs checks/rows/ordinary.rs checks/rows/main.rs checks/rows/prefix.rs checks/rows/runtime.prefix crates/omega64mmx-cli/src/claims.rs crates/omega64mmx-cli/src/finite.rs crates/omega64mmx-cli/src/progress.rs crates/omega64mmx-cli/src/tick.rs tests/ordered.rules tests/ch38.o64 tests/ch38.goal tests/axis.o64 tests/axis.goal spec/catalog.json spec/replay.sha256' ] || return 98
        printf 'partial digest\n'
        printf 'missing input\n' >&2
        return 1
    }
    status=0
    report=$(checker_record . 2>&1) || status=$?
    [ "$status" = 1 ] && [ "$report" = 'kernel pinned
partial digest
missing input' ] || exit 1
)

# Intercept the whole command boundary, including its deadline and stdin.
timeout() {
    [ "$#" = 5 ] && [ "$1" = -k ] && [ "$2" = 2 ] && [ "$3" = 30 ] &&
        [ "$4" = mm0-c ] && [ "$5" = 'a path.mmb' ] || return 98
    read -r stmt && [ "$stmt" = 'theorem row41' ] || return 99
    printf 'mock output\n'
    printf '%s\n' "$message" >&2
    return "$result"
}
probe() {
    status=0
    report=$(expect_failure paired 255 'unify failure at term' mm0-c 'a path.mmb' <<'EOF'
theorem row41
EOF
    ) || status=$?
    [ "$status" = "$1" ] || exit 1
    [ "$report" = "paired exit=$result
mock output
$message" ] || exit 1
}
message='unify failure at term'
result=255
probe 0
for result in 0 1 2 3 124 125 126 127 137 139; do probe 1; done
result=255
message='wrong proof file'
probe 1

# A single changed low byte must name a different, opposite-valued
# output bit of the same identifier width. Check independently by row.
bit_value() {
    case $((($1-129)/64)) in
        0) bit=$((1-$2%2)) ;;
        1) bit=$(($2%2)) ;;
        2) bit=0 ;;
        3) bit=1 ;;
        *) exit 1 ;;
    esac
}
check_case() {
    [ "$1" -gt "$last_pos" ] || {
        [ "$1" = "$last_pos" ] && [ "$3" -gt "$last_term" ] || exit 1
    }
    [ "$(($2/256))" = "$(($3/256))" ] || exit 1
    bit_value "$2" "$(($2-129))"
    expected=$((1-bit))
    bit_value "$3" "$(($3-129))"
    [ "$bit" = "$expected" ] || exit 1
    if [ "$last_pos" != "$1" ]; then positions=$((positions+1)); fi
    last_pos=$1
    last_term=$3
    total=$((total+1))
}
positions=0 total=0 last_pos=0
rewire_cases full check_case
[ "$positions" = 256 ] && [ "$total" = 16384 ] || exit 1
positions=0 total=0 last_pos=0
rewire_cases sample check_case
[ "$positions" = 8 ] && [ "$total" = 8 ] || exit 1

# Preserve the row and column positions in both the definitions and uses.
(
    input= defs= rows=
    for r in 0 1 2 3; do
        header="theorem row${r}_sound: \$ > \$ board "
        input="$input$header"
        rows="$rows$header"
        j=0
        while [ "$j" -lt 64 ]; do
            case "$r" in
                0) op=meet01; args='ok bad' ;;
                1) op=meet10; args='ok bad' ;;
                2) op=union10; args='bad ok' ;;
                3) op=meet11; args='bad ok' ;;
            esac
            key=r${r}w$j
            defs="${defs}def $key (f t: bit): bit = \$ $op f t \$;
"
            rows="$rows( $key $args ) "
            if [ "$r:$j" = 3:63 ]; then
                for invalid in '' '( meet11 ok bad ) ' '( meet11 bad ok ) ( meet11 bad ok ) '; do
                    if printf '%s\n' "$input$invalid\$;" | name_columns >/dev/null; then exit 1; fi
                done
                if printf '%s' "$input" | name_columns >/dev/null; then exit 1; fi
            fi
            input="$input( $op $args ) "
            j=$((j+1))
        done
        input="$input\$;
"
        rows="$rows\$;
"
    done
    actual=$(printf '%s' "$input" | name_columns)
    [ "$actual" = "$defs${rows%?}" ] || exit 1
)

# Bootstrap tests intercept external commands. They exercise dispatch and
# rejection behavior without constructing compiler deliverables.
(

    hash=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
    delivery_manifest() {
        for path in B/compiler B/program.rs B/program.nodes C/compiler C/program.rs C/program.nodes D/program.rs D/program.nodes compiler.o64; do
            [ "$path" != "${omit:-}" ] || continue
            printf '%s  %s\n' "$hash" "$path"
        done
        [ -z "${extra:-}" ] || printf '%s  %s\n' "$hash" "$extra"
    }
    delivery_manifest | bootstrap_manifest
    omit=C/compiler
    if delivery_manifest | bootstrap_manifest; then exit 1; fi
    omit=
    for extra in B/compiler ../compiler B/../compiler arbitrary 'B/compiler B/program.rs'; do
        if delivery_manifest | bootstrap_manifest; then exit 1; fi
    done
    extra=
    source_hash=$hash
    seed_hash=fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210
    rust_version='rustc 1.100.1 (20ddd0171 2026-11-25)'
    provenance() {
        printf 'source %s\nseed %s\nrustc %s\n' "$1" "$2" "$3"
    }
    expected_provenance=$(provenance "$source_hash" "$seed_hash" "$rust_version")
    canonical=$(provenance "$source_hash" "$seed_hash" "$rust_version" |
        bootstrap_provenance "$source_hash" "$rust_version")
    [ "$canonical" = "$expected_provenance" ] || exit 1
    for bad_source in "$seed_hash" stale "$source_hash " ""; do
        if provenance "$bad_source" "$seed_hash" "$rust_version" |
            bootstrap_provenance "$source_hash" "$rust_version"; then exit 1; fi
    done
    for bad_seed in '' not-a-digest "$seed_hash " F$seed_hash; do
        if provenance "$source_hash" "$bad_seed" "$rust_version" |
            bootstrap_provenance "$source_hash" "$rust_version"; then exit 1; fi
    done
    for wrong_version in 'rustc 1.100.2' '1.100.1 (20ddd0171 2026-11-25)' "$rust_version "; do
        if provenance "$source_hash" "$seed_hash" "$wrong_version" |
            bootstrap_provenance "$source_hash" "$rust_version"; then exit 1; fi
    done
    for extra_line in "source $source_hash" "seed $seed_hash" "rustc $rust_version" \
        'kernel obsolete' 'tag obsolete' 'compiler malicious' ''; do
        if { provenance "$source_hash" "$seed_hash" "$rust_version"; printf '%s\n' "$extra_line"; } |
            bootstrap_provenance "$source_hash" "$rust_version"; then exit 1; fi
    done
    if { printf 'kernel obsolete\ntag obsolete\n'; provenance "$source_hash" "$seed_hash" "$rust_version"; } |
        bootstrap_provenance "$source_hash" "$rust_version"; then exit 1; fi
    if printf 'seed %s\nsource %s\nrustc %s\n' "$seed_hash" "$source_hash" "$rust_version" |
        bootstrap_provenance "$source_hash" "$rust_version"; then exit 1; fi
    if printf 'source %s\nseed %s\n' "$source_hash" "$seed_hash" |
        bootstrap_provenance "$source_hash" "$rust_version"; then exit 1; fi
    if printf 'source %s\nseed %s\nrustc %s' "$source_hash" "$seed_hash" "$rust_version" |
        bootstrap_provenance "$source_hash" "$rust_version"; then exit 1; fi
    if { provenance "$source_hash" "$seed_hash" "$rust_version"; printf 'extra'; } |
        bootstrap_provenance "$source_hash" "$rust_version"; then exit 1; fi
    hash=not-a-digest
    if delivery_manifest | bootstrap_manifest; then exit 1; fi

    generation=B boot_compiler='/stage B/compiler' boot_digest=pinned
    boot_log=/dev/null
    work=$PWD
    bootstrap_executable_digest() { [ "$1" = "$boot_compiler" ] && printf '%s\n' "$binary_digest"; }
    sha256sum() { [ "$*" = '/source with space.o64 /fixed/genesis.mm0' ]; }
    timeout() {
        [ "$*" = '-k 2 30 env -i LC_ALL=C PATH= /stage B/compiler /source with space.o64 /fixed/genesis.mm0 /output B' ] &&
            [ "$8" = "$boot_compiler" ] && [ "$9" = '/source with space.o64' ] || return 98
        [ "$PWD" = "$work" ] && [ "$(ulimit -f)" = 131072 ] || return 97
        if IFS= read -r unexpected; then return 96; fi
        printf 'compiler output\n'
        printf 'compiler diagnostic\n' >&2
        return "$mock_exit"
    }
    binary_digest=pinned
    for mock_exit in 0 1 124 137; do
        status=0
        report=$(compile_input '/source with space.o64' /fixed/genesis.mm0 '/output B' 2>&1) || status=$?
        [ "$status" = "$mock_exit" ] && [ "$report" = 'compiler output
compiler diagnostic' ] || exit 1
    done
    binary_digest=changed
    status=0
    report=$(compile_input '/source with space.o64' /fixed/genesis.mm0 '/output B' 2>&1) || status=$?
    [ "$status" = 125 ] && [ "$report" = 'B compiler identity changed before invocation' ] || exit 1

    bootstrap_executable_digest() { [ "$1" = "$boot_compiler" ] && IFS= read -r observed <&3 && printf '%s\n' "$observed"; }
    mock_exit=1
    status=0
    report=$(compile_input '/source with space.o64' /fixed/genesis.mm0 '/output B' 2>&1 3<<'EOF'
pinned
substituted
EOF
    ) || status=$?
    [ "$status" = 125 ] && [ "$report" = 'compiler output
compiler diagnostic
B compiler identity changed during invocation' ] || exit 1

    (
        genesis=/fixed/genesis.mm0
        work=/dev/null
        compile_input() {
            [ "$#" = 3 ] && [ "$1" = '/reject case.o64' ] && [ "$2" = "$genesis" ] &&
                [ "$3" = "$work/reject-case" ] || return 98
            printf '%s\n' "$message" >&2
            return "$mock_exit"
        }
        message='parse rejected'
        mock_exit=1
        expect_compiler_rejection case 'parse rejected' '/reject case.o64' > /dev/null
        for mock_exit in 0 124 125 137; do
            if expect_compiler_rejection case 'parse rejected' '/reject case.o64' > /dev/null 2>&1; then exit 1; fi
        done
        mock_exit=1
        message='unrelated failure'
        if expect_compiler_rejection case 'parse rejected' '/reject case.o64' > /dev/null 2>&1; then exit 1; fi
    )

    expected=tests/ch38.goal
    for generation in B C; do
        status=0
        report=$(check_remainders "$expected" < "$expected" 2>&1) || status=$?
        [ "$status" = 0 ] && [ -z "$report" ] || exit 1
        status=0
        # Braces avoid the historical bash-3 command-substitution/case parser
        # ambiguity; this pipeline still executes in the same subshell.
        report=$( {
            while IFS= read -r line; do
                case "$line" in
                    ('rem 64 8 0 8') line='rem 64 8 0 0' ;;
                    ('mod 64 8 0 0') printf '%s\n' 'mod 64 8 0 8'; break ;;
                esac
                printf '%s\n' "$line"
            done < "$expected"
        } | check_remainders "$expected" 2>&1) || status=$?
        [ "$status" = 1 ] || exit 1
        [ "$report" = "$generation goal row 21 (source line 26): expected rem 64 8 0 8; got rem 64 8 0 0
$generation goal row 29 (source line 35): expected mod 64 8 0 0; got mod 64 8 0 8" ] || exit 1
    done

    simulated_generation() {
        printf 'observe %s\n' "$1"
        [ "$1" != B ] || (exit 124)
        printf 'finished %s\n' "$1"
    }
    # Run outside a conditional so errexit behaves as in production.
    result=$(run_bootstrap_pair simulated_generation; printf 'pair %s\n' "$pair_status")
    [ "$result" = 'B started
observe B
B exit 124
C started
observe C
finished C
C exit 0
pair 124' ] || exit 1
)

# A deadline is not a finding about the finite domain. Drive the production
# functions of replay.sh, which runs when loaded, and let no status replace
# another. Only the mocked deadline answers here, so nothing waits.
(
    eval "$(sed -n '/^finite_cases() (/,/^)$/p; /^check_pair() {/,/^}$/p' replay.sh)"
    destination=$(mktemp -d)
    trap 'rm -rf -- "$destination"' EXIT
    genesis=/fixed/genesis.mm0
    mm1=true boot_digest=pinned boot_source_digest=source
    # Reached without the deadline, the checker would claim success.
    tools=$destination
    printf '#!/bin/sh\nexit 0\n' > "$tools/omega64mmx-cli"
    chmod +x "$tools/omega64mmx-cli"
    timeout() {
        [ "$#" = 6 ] && [ "$*" = "-k 2 30 $tools/omega64mmx-cli --finite-check $work/finite" ] || return 98
        printf 'finding %s\n' "$checker_exit"
        return "$checker_exit"
    }
    compile_input() { mkdir "$3" && : > "$3/program.nodes"; }
    verify_business() { :; }
    compile_rust() { :; }
    run_rust() { :; }
    cmp() { :; }
    expect_compiler_rejection() { :; }
    select_bootstrap_compiler() { :; }
    expect_receiver_failure() { :; }
    expect_failure() { :; }
    replay_generation() {
        generation=$1
        work="$destination/$checker_exit$1"
        mkdir "$work"
        finite_cases
    }
    rust_evidence() { :; }
    # 1 invalid, 3 empty, 4 unknown, 5 out of range, 6 counterexample.
    for checker_exit in 0 1 3 4 5 6 124; do
        # Run outside a conditional so errexit behaves as in production.
        set +e
        report=$(check_pair 2>&1)
        status=$?
        set -e
        expected=
        for generation in B C; do
            expected="$expected$generation started
finding $checker_exit
"
            if [ "$checker_exit" = 0 ]; then
                for batch in finite lane0 lane1 lane2 lane3 lane4 lane5; do
                    expected="$expected$generation checked $batch
"
                done
            fi
            expected="$expected$generation exit $checker_exit
"
        done
        [ "$status" = "$checker_exit" ] && [ "$report" = "${expected%?}" ] || {
            printf 'finite check %s returned %s: %s\n' "$checker_exit" "$status" "$report" >&2
            exit 1
        }
    done
)

# A production label must be a complete Git object ID, independent of the
# digest written in the delivery. The source checkout must agree with it.
(
    revision=0123456789abcdef0123456789abcdef01234567
    require_revision omega64lang "$revision"
    for invalid in '' trial-delivery2 dev "${revision%?}" "${revision}a" "${revision%?}G"; do
        if require_revision omega64lang "$invalid" >/dev/null 2>&1; then exit 1; fi
    done
    git() {
        [ "$*" = '-C /lang checkout --detach 0123456789abcdef0123456789abcdef01234567' ] ||
        [ "$*" = '-C /lang rev-parse HEAD' ] || return 98
        if [ "$3" = rev-parse ]; then printf '%s\n' "$resolved"; fi
    }
    resolved=$revision
    checkout_language_revision /lang "$revision"
    resolved=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
    if checkout_language_revision /lang "$revision" >/dev/null 2>&1; then exit 1; fi
)

# Compiler and verifier must consume the same file. Never compile a rejected file.
(
    work=$PWD
    boot_log=/dev/null
    business_audit=/tool/audit
    audit_digest=auditor
    boot_rustc=/tool/rustc
    boot_rustc_digest=compiler
    trusted_program=/approved
    trusted_digest=reference
    sha256sum() { printf 'observed  %s\n' "$1"; }
    bootstrap_digest() {
        case "$1" in
            /tool/audit) printf 'auditor\n' ;;
            /tool/rustc) printf 'compiler\n' ;;
            /approved) printf 'reference\n' ;;
            '/a b.rs') printf 'observed\n' ;;
            *) return 97 ;;
        esac
    }
    bounded_run() {
        case "$*" in
            'env -i LC_ALL=C PATH= /tool/audit --business /source /goal /a b.rs /approved')
                [ "$#" = 10 ] && [ "${9}" = '/a b.rs' ] || return 97
                printf 'audit\n'
                return "$audit_status" ;;
            *'/tool/rustc --edition=2021 -D warnings /a b.rs -o /bin/out')
                printf 'rustc\n' ;;
            *) return 98 ;;
        esac
    }
    for audit_status in 0 1 124 137; do
        status=0
        report=$(compile_rust '/a b.rs' /bin/out /source /goal) || status=$?
        [ "$status" = "$audit_status" ] || exit 1
        if [ "$status" = 0 ]; then [ "$report" = 'audit
rustc' ]; else [ "$report" = audit ]; fi
    done
    audit_status=0
    for altered in auditor reference; do
        case "$altered" in
            auditor) audit_digest=changed ;;
            reference) audit_digest=auditor; trusted_digest=changed ;;
        esac
        status=0
        report=$(compile_rust '/a b.rs' /bin/out /source /goal) || status=$?
        [ "$status" = 125 ] && [ -z "$report" ] || exit 1
    done
)

# Each delivered Rust file has four separate claims. Drive the production
# generation and break one claim about part1 at a time. The table must name
# that claim, keep the others apart and leave the original status in place.
(
    eval "$(sed -n '/^replay_generation() {/,/^}$/p; /^check_pair() {/,/^}$/p' replay.sh)"
    top=$(mktemp -d)
    trap 'rm -rf -- "$top"' EXIT
    mkdir "$top/checks"
    : > "$top/checks/comparison.sh"
    cd "$top"
    handoff=/handoff
    business_audit=/tool/audit audit_digest=auditor
    boot_rustc=/tool/rustc boot_rustc_digest=compiler boot_digest=pinned boot_source_digest=source
    trusted_program=/approved trusted_digest=reference
    date() { printf '0\n'; }
    sha256sum() { printf 'observed\n'; }
    sh() { [ "$1 $2 $3" = "replay.sh --offline $out" ]; }
    for stub in select_bootstrap_compiler bundle_checksums bootstrap_rejections finite_cases \
        expect_receiver_failure expect_failure; do
        eval "$stub() { :; }"
    done
    # Every test file holds its own digest.
    bootstrap_digest() {
        case "$1" in
            /tool/audit) printf 'auditor\n' ;;
            /tool/rustc) printf 'compiler\n' ;;
            /approved) printf 'reference\n' ;;
            *) cat -- "$1" ;;
        esac
    }
    bounded_run() {
        case "$*" in
            *' /tool/audit --business '*)
                case "$fault:$9" in
                    structure:*/part1.rs) printf 'audit: business Rust row 3: line 9\n' >&2; return 1 ;;
                    semantics:*/part1.rs) printf 'audit: machine source -> native Rust prefix: line 16\n' >&2; return 1 ;;
                    unstated:*/part1.rs) printf 'OK\n' ;;
                    *) printf '%s\n' 'business structural audit and goal closure OK. All 33 word operations bound to Verus source. External print excluded.' ;;
                esac ;;
            *' /tool/rustc '*) ;;
            *part1) if [ "$fault" = output ]; then return 124; fi ;;
        esac
    }
    cmp() { [ "$fault:$2" != "words:$out/part1.actual" ]; }
    verify_business() { [ "$fault:$2" != "source:$out/part1" ]; }
    produce_throat42() {
        [ "$fault" != throat42 ] || return 124
    }
    produce_agency_gain() {
        [ "$fault" != agency_gain ] || return 124
    }
    produce_agency_boundary() {
        [ "$fault" != agency_boundary ] || return 124
    }
    produce_bundle() {
        selected="$work/selected"
        mkdir "$out" "$selected" "$work/ordered"
        cp "$destination/versions" "$out/versions"
        for name in program selector part0 part1 part2 axis; do
            case "$name" in
                selector) rust="$selected/program.rs" ;;
                part?) rust="$work/ordered/$name.rs" ;;
                *) rust="$out/$name.rs" ;;
            esac
            printf 'bytes-%s\n' "$name" > "$rust"
            compile_rust "$rust" "$work/$name" /source /goal > /dev/null
            claim output-part "$rust" run_rust "$work/$name"
            [ "$fault:$name" = unread:part1 ] ||
                claim output "$rust" cmp /goal "$out/$name.actual"
            if [ "$rust" != "$out/$name.rs" ]; then cp "$rust" "$out/$name.rs"; fi
        done
    }
    verify_bundle() {
        for name in program selector axis part0 part1 part2; do
            claim source "$1/$name.rs" verify_business /source "$1/$name" || return 1
        done
    }
    # Arguments: fault, status of the replay, status of each generation, rows.
    # Columns: source, structure, semantics, output. P passed, - not run,
    # a number is the status of the check that failed.
    check_table() {
        fault=$1 code=$2 ended=$3
        shift 3
        destination="$top/$fault"
        scratch="$destination/scratch"
        mkdir "$destination" "$scratch"
        printf 'versions\n' > "$destination/versions"
        # Run outside a conditional so errexit behaves as in production.
        set +e
        (check_pair) > /dev/null 2>&1
        status=$?
        set -e
        [ "$status" = "$code" ] || { cat "$destination/status" >&2; exit 1; }
        for generation in B C; do
            [ "$(grep -c "^$generation .*\.rs " "$destination/status")" = 6 ] || exit 1
            for row do
                name=${row%%:*} bytes=bytes-${row%%:*} marks=${row#*:}
                line=
                for claim in source structure semantics output; do
                    mark=${marks%%,*} marks=${marks#*,}
                    case "$mark" in P) mark=passed ;; -) mark='not run' ;; *) mark="failed $mark" ;; esac
                    line="$line, $claim $mark"
                done
                [ -f "$destination/$generation/bundle/$name.rs" ] ||
                    [ -f "$scratch/$generation/ordered/$name.rs" ] || bytes=missing
                grep -qxF "$generation $name.rs $bytes$line" "$destination/status" || {
                    printf '%s: expected %s %s.rs%s\n' "$fault" "$generation" "$name" "$line" >&2
                    cat "$destination/status" >&2
                    exit 1
                }
            done
            grep -qxF "$generation exit $ended" "$destination/status" || exit 1
        done
        # A pass never appears without the premise it depends on.
        [ "$(grep -c 'not itself proved' "$destination/status")" = 2 ] || exit 1
    }
    check_table none 0 0 program:P,P,P,P selector:P,P,P,P part0:P,P,P,P part1:P,P,P,P part2:P,P,P,P axis:P,P,P,P
    check_table source 1 1 program:P,P,P,P selector:P,P,P,P part0:P,P,P,P part1:1,P,P,P part2:-,P,P,P axis:P,P,P,P
    check_table structure 1 1 program:-,P,P,P selector:-,P,P,P part0:-,P,P,P part1:-,1,-,- part2:-,-,-,- axis:-,-,-,-
    check_table semantics 1 1 program:-,P,P,P selector:-,P,P,P part0:-,P,P,P part1:-,P,1,- part2:-,-,-,- axis:-,-,-,-
    check_table output 124 124 program:-,P,P,P selector:-,P,P,P part0:-,P,P,P part1:-,P,P,124 part2:-,-,-,- axis:-,-,-,-
    check_table words 1 1 program:-,P,P,P selector:-,P,P,P part0:-,P,P,P part1:-,P,P,1 part2:-,-,-,- axis:-,-,-,-
    # Every command succeeded, but the auditor never said that it bound the
    # runtime. Silence is not a pass and must stop the replay.
    check_table unstated 1 0 program:P,P,P,P selector:P,P,P,P part0:P,P,P,P part1:P,-,-,P part2:P,P,P,P axis:P,P,P,P
    # So must a program that ran while nobody compared its words.
    check_table unread 1 0 program:P,P,P,P selector:P,P,P,P part0:P,P,P,P part1:P,P,P,- part2:P,P,P,P axis:P,P,P,P
    check_table throat42 124 124 program:-,P,P,P axis:-,P,P,P
    check_table agency_gain 124 124 program:-,P,P,P axis:-,P,P,P
    check_table agency_boundary 124 124 program:-,P,P,P axis:-,P,P,P
)

# libtest returns success even when an exact filter selects no cases.
(
    reference_runner() {
        [ "$#" = 5 ] && [ "$1 $2 $3 $4 $5" = '--exact genesis_reference_checks_each_body_and_its_source --format pretty --color=never' ] || return 97
        printf '%s\n' "$output"
        return "$runner_exit"
    }
    pass='test genesis_reference_checks_each_body_and_its_source ... ok'
    for scenario in valid missing wrong ignored failed timeout; do
        runner_exit=0
        output=$pass
        expected=1
        case "$scenario" in
            valid) expected=0 ;;
            missing) output='running 0 tests' ;;
            wrong) output='test different ... ok' ;;
            ignored) output='test genesis_reference_checks_each_body_and_its_source ... ignored' ;;
            failed) runner_exit=101; expected=101 ;;
            timeout) runner_exit=124; expected=124 ;;
        esac
        status=0
        report=$(check_genesis_reference reference_runner) || status=$?
        [ "$status" = "$expected" ] && [ "$report" = "$output" ] || exit 1
    done
)

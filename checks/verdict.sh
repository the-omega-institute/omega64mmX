# Use the same pinned sources and export order in verification and delivery.
kernel=05dfdb5322481e192915ddcb288464fcfa9b178d
compiler=4a3b34a7f3799038282c9338efd36de3f87fa240

run_verus() { .chrono-harness/bin/verus "$@"; }

check_row_prefix() (
    printf '%s  %s\n' '10b3ea571f0ce699dc4d7f1cf081e4882185eaaad0fdbbc5f23da85c14b0d434' "$1" | sha256sum -c - || return $?
    cmp "$1" checks/rows/runtime.prefix
)

prepare_imports() (
    dir=$1
    # Select by target before checking the pin, so a second build at a
    # different revision cannot disappear from the uniqueness check.
    artifact() {
        require_revision "$1" "$2" || return $?
        fields=$(jq -r --arg name "${1}_core" '
            select(.reason == "compiler-artifact" and
                .target.name == $name and .target.kind == ["lib"])
            | (.package_id, .target.src_path, (.filenames[] | select(endswith(".rlib"))))
            | if type == "string" and length > 0 and index("\n") == null and index("\u0000") == null
              then . else error("invalid field for \($name)") end
        ' "$dir/release.json") || return $?
        if ! {
            IFS= read -r package && IFS= read -r source_file &&
                IFS= read -r library && ! IFS= read -r extra
        } <<EOF
$fields
EOF
        then
            printf '%s_core: expected one source and one rlib\n' "$1" >&2
            return 1
        fi
        case "$package" in
            "git+https://github.com/the-omega-institute/$1.git?rev=$2#$1-core@"?*) ;;
            *) printf '%s_core: unexpected Cargo package\n' "$1" >&2; return 1 ;;
        esac
    }
    artifact omega64mm0 "$kernel" || return $?
    kernel_package=$package kernel_source=$source_file kernel_library=$library
    artifact omega64lang "$compiler" || return $?
    language_package=$package language_source=$source_file language_library=$library
    # The replay removes its private Cargo target after the links finish.
    log_cargo_link_input() {
        printf 'Cargo link input <%s> source <%s>\n' "$1" "$2" >&2 || return $?
        sha256sum -- "$3" >&2
    }
    log_cargo_link_input "$kernel_package" "$kernel_source" "$kernel_library" || return $?
    log_cargo_link_input "$language_package" "$language_source" "$language_library" || return $?
    # Link the independent meet proof to the receiver's release artifact.
    rustc --edition=2021 --test "${kernel_source%/src/lib.rs}/tests/cases.rs" \
        --extern "omega64mm0_core=$kernel_library" -o "$dir/genesis-reference" || return $?
    check_genesis_reference "$dir/genesis-reference" || return $?
    prove() {
        run_verus --crate-type=lib --edition=2021 --no-cheating \
            --no-external-by-default --num-threads 2 --compile "$@"
    }
    prove --crate-name omega64mm0_core --export "$dir/kernel.vir" \
        "$kernel_source" -o "$dir/libomega64mm0_core.rlib" || return $?
    prove --crate-name omega64lang_core --export "$dir/language.vir" \
        "$language_source" -o "$dir/libomega64lang_core.rlib" || return $?
    prove --crate-name omega64mmx_core --export "$dir/receiver.vir" \
        crates/omega64mmx-core/src/lib.rs -o "$dir/libomega64mmx_core.rlib" || return $?
    rustc --edition=2021 checks/rows/prefix.rs \
        --extern "omega64lang_core=$language_library" -o "$dir/prefix" || return $?
    "$dir/prefix" > "$dir/runtime" || return $?
    check_row_prefix "$dir/runtime" || return $?
    sha256sum "$dir/kernel.vir" "$dir/libomega64mm0_core.rlib" \
        "$dir/language.vir" "$dir/libomega64lang_core.rlib" \
        "$dir/receiver.vir" "$dir/libomega64mmx_core.rlib"
)

# Keep the host's compiler arguments and the original report intact.
verify_rows() (
    dir=$1
    shift
    set -- "$@" --edition=2021 --extern "omega64mm0_core=$dir/libomega64mm0_core.rlib" \
        --import "omega64mm0_core=$dir/kernel.vir" \
        --extern "omega64mmx_core=$dir/libomega64mmx_core.rlib" \
        --import "omega64mmx_core=$dir/receiver.vir" \
        --extern "omega64lang_core=$dir/libomega64lang_core.rlib" \
        --import "omega64lang_core=$dir/language.vir" \
        -C opt-level=3
    printf 'receiver Verus argument <%s>\n' "$@" >&2
    run_verus "$@"
)

build_receiver() (
    dir=$1
    shift
    prepare_imports "$dir" || return $?
    if [ "$#" = 0 ]; then
        verify_rows "$dir" --crate-type=lib --no-cheating --no-external-by-default \
            --num-threads 2 --compile checks/rows/receive.rs -o "$dir/libreceive.rlib" || return $?
    else
        # Keep the runner's -o file and dep-info intact. rustc --extern
        # requires a lib*.rlib name for the same receiver in this build.
        # A later link or replay failure makes the outer operation fail.
        # Preserve the compiler exit and inputs before handing off the library.
        code=0
        verify_rows "$dir" "$@" >&3 || code=$?
        printf 'row proof exit %s\n' "$code" || return $?
        [ "$code" = 0 ] || return "$code"
        sha256sum -- "${11}" || return $?
        cat -- "${11}.d" || return $?
        cp -- "${11}" "$dir/libreceive.rlib" || return $?
        cmp "${11}" "$dir/libreceive.rlib" || return $?
    fi
    verus_dir=$(dirname "$(readlink -f .chrono-harness/bin/verus)")
    link_receiver() {
        rustc --edition=2021 -O -L "$dir" -L "$verus_dir" \
            --extern "receive=$dir/libreceive.rlib" \
            --extern "omega64mm0_core=$dir/libomega64mm0_core.rlib" "$@"
    }
    link_receiver checks/rows/main.rs -o "$dir/omega64mmx-receive" || return $?
    if [ "${mode-}" = --k3 ]; then
        link_receiver --extern "omega64mmx_core=$dir/libomega64mmx_core.rlib" \
            tests/receiver.rs -o "$dir/native-k3" || return $?
    fi
)

# Record the locally built checkers, independently of the supplied bundle.
checker_record() (
    versions || exit 1
    sha256sum Cargo.toml Cargo.lock crates/omega64mmx-core/Cargo.toml \
        crates/omega64mmx-core/src/lib.rs crates/omega64mmx-core/src/claims.rs crates/omega64mmx-core/src/affine.rs \
        crates/omega64mmx-core/src/arithmetic_question.rs crates/omega64mmx-core/src/arithmetic_source.rs \
        crates/omega64mmx-cli/Cargo.toml \
        crates/omega64mmx-cli/src/main.rs \
        crates/omega64mmx-cli/src/joint.rs \
        checks/rows/receive.rs checks/rows/target.rs checks/rows/clock.rs checks/rows/division.rs \
        checks/rows/product.rs checks/rows/hamilton.rs checks/rows/lanes.rs \
        checks/rows/transition.rs checks/rows/counts.rs checks/rows/crt.rs \
        checks/rows/ordinary.rs checks/rows/main.rs checks/rows/prefix.rs checks/rows/runtime.prefix \
        crates/omega64mmx-cli/src/claims.rs crates/omega64mmx-cli/src/finite.rs crates/omega64mmx-cli/src/progress.rs \
        crates/omega64mmx-cli/src/tick.rs \
        tests/ordered.rules tests/ch38.o64 tests/ch38.goal tests/axis.o64 tests/axis.goal spec/catalog.json spec/replay.sha256 || exit 1
    sha256sum crates/omega64mmx-core/src/throat42.rs checks/throat42.sh spec/throat42.sha256 || exit 1
    for question in step memory agency fold hot; do
        sha256sum "tests/observer/throat42-$question.o64" "tests/observer/throat42-$question.goal" || exit 1
    done
    sha256sum crates/omega64mmx-core/src/agency_gain.rs checks/agency_gain.sh spec/agency_gain.sha256 || exit 1
    for question in live cut; do
        sha256sum "tests/observer/agency-gain-$question.o64" "tests/observer/agency-gain-$question.goal" || exit 1
    done
    sha256sum crates/omega64mmx-core/src/agency_boundary.rs checks/agency_boundary.sh spec/agency_boundary.sha256 || exit 1
    for question in cold bath; do
        sha256sum "tests/observer/agency-boundary-$question.o64" "tests/observer/agency-boundary-$question.goal" || exit 1
    done
    CDPATH='' cd -P "$1" || exit 1
    for name in omega64mm0-cli mm0-c omega64mmx-cli omega64mmx-receive omega64-audit genesis-reference; do
        [ -f "$name" ] && [ -x "$name" ] && [ ! -L "$name" ] || {
            printf 'invalid local checker %s\n' "$name" >&2
            exit 1
        }
    done
    [ -f genesis.mm0 ] && [ ! -L genesis.mm0 ] &&
        [ "$(bootstrap_digest genesis.mm0)" = "$genesis_digest" ] || {
        printf '%s\n' 'invalid local genesis.mm0' >&2
        exit 1
    }
    sha256sum omega64mm0-cli mm0-c omega64mmx-cli omega64mmx-receive omega64-audit genesis-reference genesis.mm0
)

check_local_tools() {
    if [ ! -f "$1/checker.receipt" ] || [ -L "$1/checker.receipt" ]; then
        printf 'missing local checker receipt\n' >&2
        return 1
    fi
    record=$(checker_record "$1") || return 1
    printf '%s\n' "$record" | cmp - "$1/checker.receipt" || {
        printf 'local checker identity mismatch\n' >&2
        return 1
    }
}

# Only the requested failure at the requested layer counts as rejection.
expect_failure() (
    label=$1 code=$2 diagnostic=$3
    shift 3
    status=0
    output=$(timeout -k 2 30 "$@" 2>&1) || status=$?
    printf '%s exit=%s\n%s\n' "$label" "$status" "$output"
    [ "$status" = "$code" ] || exit 1
    case "$output" in
        *"$diagnostic"*) ;;
        *) exit 1 ;;
    esac
)

# mm0-rs shares repeated terms. Give each sound column a separate name
# so that one active UTerm can be replaced without changing any other bit.
# Keep both theorem labels, the literal arguments, and all witness rows.
name_columns() (
    row=0
    body=
    while IFS= read -r line; do
        case "$line" in
            theorem\ *|pub\ theorem\ *) ;;
            *) [ -z "$body" ] || exit 1
               printf '%s\n' "$line"
               continue ;;
        esac
        case "$line" in
            *_sound:*) sep=' $ > $ board ' ;;
            *_sound\ *) sep=' $): $ board ' ;;
            *_witness:*|*_witness\ *) body="$body$line
"
                continue ;;
            *) exit 1 ;;
        esac
        rest=${line#*"$sep"}
        [ "$rest" != "$line" ] && [ "$row" -lt 4 ] || exit 1
        body="$body${line%%"$sep"*}$sep"
        col=0
        while [ "$col" -lt 64 ]; do
            case "$rest" in '( '*) ;; *) exit 1 ;; esac
            rest=${rest#'( '}
            term=${rest%% *}
            rest=${rest#* }
            case "$term:$rest" in
                'meet01:ok bad ) '*|'meet10:ok bad ) '*|'meet11:bad ok ) '*|\
                'union10:bad ok ) '*|'union01:bad ok ) '*) ;;
                *) exit 1 ;;
            esac
            name=r${row}w$col
            printf 'def %s (f t: bit): bit = $ %s f t $;\n' "$name" "$term"
            body="$body( $name ${rest%%' ) '*} ) "
            rest=${rest#*' ) '}
            col=$((col+1))
        done
        case "$rest" in '$;'|"$ = 'h;") ;; *) exit 1 ;; esac
        body="$body$rest
"
        row=$((row+1))
    done
    [ "$row" = 4 ] || exit 1
    printf '%s' "$body"
)

# The four-row control is pinned by digest before using these offsets.
# Positions 0..126 have one-byte IDs, 127..255 have two-byte IDs.
rewire_cases() {
    for start in 48320 49016 49648 50344; do
        case $start in
            48320) first=129; stride=5 ;;
            49016) first=193; stride=5 ;;
            49648) first=257; stride=6 ;;
            50344) first=321; stride=6 ;;
        esac
        col=0
        while [ "$col" -lt 64 ]; do
            original=$((first+col))
            pos=$((start+3+stride*col))
            if [ "$original" -lt 256 ]; then
                # Both planes alternate, starting at true and false respectively.
                lo=$((129+((col+1)%2)))
                if [ "$first" = 193 ]; then lo=$((129+col%2)); fi
                step=2
                end=256
            else
                # Bit 63 of the odd plane, then intersection and union.
                if [ "$first" = 257 ]; then lo=256; else lo=257; fi
                step=1
                end=385
            fi
            while [ "$lo" -lt "$end" ]; do
                "$2" "$pos" "$original" "$lo" || return 1
                [ "$1" = full ] || break
                lo=$((lo+step))
                if [ "$lo" = 257 ] && [ "$first" = 257 ]; then lo=321; fi
                if [ "$lo" = 321 ] && [ "$original" -ge 256 ] && [ "$first" != 257 ]; then break; fi
                if [ "$lo" = 193 ]; then lo=194; elif [ "$lo" = 194 ]; then lo=193; fi
            done
            if [ "$1" = full ] || [ "$col" = 63 ]; then col=$((col+1)); else col=63; fi
        done
    done
}

# The B1 handoff contains exactly these hashed artifacts, plus provenance.
bootstrap_artifacts='B/compiler B/program.rs B/program.nodes C/compiler C/program.rs C/program.nodes D/program.rs D/program.nodes compiler.o64'

bootstrap_digest_text() {
    [ "${#1}" = 64 ] || return 1
    case "$1" in *[!0123456789abcdef]*) return 1 ;; esac
}

# A standard export carries only the C label. A bootstrap bundle also
# requires the generation and executable digest selected by the receiver.
offline_identity() {
    generation= boot_digest=
    [ "$#" != 0 ] || return 0
    [ "$#" = 2 ] || return 2
    case "$1" in B|C) ;; *) return 2 ;; esac
    bootstrap_digest_text "$2" || return 2
    generation=$1 boot_digest=$2
}

bootstrap_manifest() (
    seen=' '
    while IFS= read -r line || [ -n "$line" ]; do
        hash=${line%% *}
        bootstrap_digest_text "$hash" || return 1
        case "$line" in
            "$hash  "*) file=${line#"$hash  "} ;;
            "$hash "'*'*) file=${line#"$hash *"} ;;
            *) return 1 ;;
        esac
        case " $bootstrap_artifacts " in *" $file "*) ;; *) return 1 ;; esac
        case "$file" in ''|*[!a-zA-Z0-9./]*) return 1 ;; esac
        case "$seen" in *" $file "*) return 1 ;; esac
        seen="$seen$file "
    done
    for file in $bootstrap_artifacts; do
        case "$seen" in *" $file "*) ;; *) return 1 ;; esac
    done
)

bootstrap_digest() {
    digest_line=$(sha256sum -- "$1") || return 1
    printf '%s\n' "${digest_line%% *}"
}

bootstrap_executable_digest() {
    [ -f "$1" ] && [ -s "$1" ] && [ -x "$1" ] && [ ! -L "$1" ] || return 1
    bootstrap_digest "$1"
}

bootstrap_error() {
    printf '%s\n' "$*" >&2
    return 1
}

require_revision() {
    [ "${#2}" = 40 ] || { bootstrap_error "expected a pinned $1 commit"; return 1; }
    case "$2" in
        *[!0123456789abcdef]*) bootstrap_error "expected a pinned $1 commit"; return 1 ;;
    esac
}

checkout_language_revision() (
    git -C "$1" checkout --detach "$2" || return 1
    resolved=$(git -C "$1" rev-parse HEAD) || return 1
    [ "$resolved" = "$2" ] || bootstrap_error 'omega64lang checkout differs from the pinned commit'
)

stage_delivery() {
    # Receive a stable, trusted B1 handoff. Copy only named regular files.
    for dir in "$1" "$1/B" "$1/C" "$1/D"; do
        [ -d "$dir" ] && [ ! -L "$dir" ] || {
            bootstrap_error "invalid bootstrap directory $dir"
            return 1
        }
    done
    [ ! "$1/B/compiler" -ef "$1/C/compiler" ] ||
        { bootstrap_error 'B and C must be separate executable files'; return 1; }
    mkdir -- "$2" "$2/B" "$2/C" "$2/D" || return 1
    for file in SHA256SUMS provenance $bootstrap_artifacts; do
        [ -f "$1/$file" ] && [ ! -L "$1/$file" ] ||
            { bootstrap_error "missing or invalid bootstrap artifact $file"; return 1; }
        cp -- "$1/$file" "$2/$file" || return 1
    done
    bootstrap_manifest < "$2/SHA256SUMS" ||
        { bootstrap_error 'invalid B1 SHA256SUMS coverage'; return 1; }
    (cd "$2" && sha256sum --strict -c SHA256SUMS) || return 1
    [ -s "$2/B/compiler" ] && [ -x "$2/B/compiler" ] &&
        [ -s "$2/C/compiler" ] && [ -x "$2/C/compiler" ] ||
        { bootstrap_error 'B and C must be nonempty executable files'; return 1; }
    cmp "$2/C/program.rs" "$2/D/program.rs" &&
        cmp "$2/C/program.nodes" "$2/D/program.nodes" ||
        { bootstrap_error 'B1 C/D fixed point differs'; return 1; }
    for file in SHA256SUMS provenance $bootstrap_artifacts; do
        chmod a-w "$2/$file" || return 1
    done
}

bootstrap_provenance() (
    bootstrap_digest_text "$1" || return 1
    IFS= read -r source_line && [ "$source_line" = "source $1" ] || return 1
    IFS= read -r seed_line || return 1
    case "$seed_line" in
        'seed '*) bootstrap_digest_text "${seed_line#seed }" || return 1 ;;
        *) return 1 ;;
    esac
    IFS= read -r rust_line && [ "$rust_line" = "rustc $2" ] || return 1
    if IFS= read -r extra || [ -n "$extra" ]; then return 1; fi
    printf '%s\n' "$source_line" "$seed_line" "$rust_line"
)

compile_input() (
    [ "$(bootstrap_executable_digest "$boot_compiler")" = "$boot_digest" ] ||
        { printf '%s compiler identity changed before invocation\n' "$generation" >&2; return 125; }
    (
        case "$1" in --selectors|--ordered) shift ;; esac
        sha256sum "$1" "$2"
    ) >> "$boot_log" || return 1
    printf 'compiler %s %s' "$boot_digest" "$boot_compiler" >> "$boot_log" || return 1
    printf ' [%s]' "$@" >> "$boot_log" || return 1
    printf '\n' >> "$boot_log" || return 1
    status=0
    bounded_run env -i LC_ALL=C PATH= "$boot_compiler" "$@" || status=$?
    printf 'compiler exit %s\n' "$status" >> "$boot_log" || return 1
    [ "$(bootstrap_executable_digest "$boot_compiler")" = "$boot_digest" ] ||
        { printf '%s compiler identity changed during invocation\n' "$generation" >&2; return 125; }
    return "$status"
)

bounded_run() (
    cd "$work" || return 1
    # In POSIX shell file size limits are measured in 512-byte blocks.
    ulimit -f 131072 || return 1
    timeout -k 2 30 "$@" < /dev/null
)

audit_business() {
    bounded_run env -i LC_ALL=C PATH= "$1" --business "$2" "$3" "$4" "$5"
}

# The receiver has already validated the manifest, the recorded outputs and
# the trajectory rebuilt from its own rules. The manifest pins the reference.
verify_delivered_rust() (
    work=$repo
    auditor="$tools/omega64-audit"
    reference_program="$1/program.rs"
    audit_business "$auditor" "$repo/tests/ch38.o64" "$repo/tests/ch38.goal" \
        "$reference_program" "$reference_program" || return $?
    audit_business "$auditor" "$1/selector.o64" "$1/selector.goal" \
        "$1/selector.rs" "$reference_program" || return $?
    for segment in part0 part1 part2; do
        base="$1/$segment"
        audit_business "$auditor" "$base.o64" "$base.actual" "$base.rs" \
            "$reference_program" || return $?
    done
    audit_business "$auditor" "$repo/tests/axis.o64" "$repo/tests/axis.goal" \
        "$1/axis.rs" "$reference_program" || return $?
)

# Four claims about each delivered Rust file stay apart: its source, its
# structure, its semantics and its output. A record names the exact bytes and
# the exit status of the check that just ran. A part can refute a claim but
# cannot establish it.
record_claim() (
    bytes=$(bootstrap_digest "$2") || return 1
    printf 'claim %s %s %s\n' "$1" "$bytes" "$3" >> "$boot_log"
)

claim() (
    name=$1 rust=$2
    shift 2
    status=0
    "$@" || status=$?
    record_claim "$name" "$rust" "$status" || return 1
    return "$status"
)

# The auditor settles the rendered rows and goals before it binds the runtime.
# Its own words say how far it got. Unknown words establish nothing.
record_audit() {
    case "$2:$3" in
        0:*'business structural audit and goal closure OK. All 33 word operations bound to Verus source.'*)
            record_claim structure "$1" 0 && record_claim semantics "$1" 0 ;;
        0:*) ;;
        *:'audit: machine source'*|*:'audit: runtime differs from verified arithmetic source'*)
            record_claim structure "$1" 0 && record_claim semantics "$1" "$2" ;;
        *) record_claim structure "$1" "$2" ;;
    esac
}

# Print what the recorded checks established about one generation's bundle.
# Fail unless all four claims hold for all six files.
rust_evidence() (
    generation=$1 out="$destination/$1/bundle" work="$scratch/$1"
    log="$destination/$1/processes"
    [ -f "$log" ] || log=/dev/null
    missing=0
    for name in program selector part0 part1 part2 axis; do
        # After a failure a file can still be where the compiler wrote it.
        case "$name" in
            selector) built="$work/selected/program.rs" ;;
            axis) built="$work/axis/program.rs" ;;
            *) built="$work/ordered/$name.rs" ;;
        esac
        rust="$out/$name.rs"
        [ -f "$rust" ] || rust=$built
        bytes=missing
        if [ -f "$rust" ]; then bytes=$(bootstrap_digest "$rust") || return 1; fi
        line="$generation $name.rs $bytes"
        for wanted in source structure semantics output; do
            result='not run'
            while read -r tag claim observed status; do
                case "$tag $observed $claim $status" in
                    "claim $bytes $wanted 0") result=passed ;;
                    "claim $bytes $wanted-part 0") ;;
                    "claim $bytes $wanted "*|"claim $bytes $wanted-part "*) result="failed $status"; break ;;
                esac
            done < "$log"
            [ "$result" = passed ] || missing=1
            line="$line, $wanted $result"
        done
        printf '%s\n' "$line"
    done
    printf '%s\n' "$generation semantics passed means that the runtime matches text taken from the arithmetic source proved with Verus. The code that takes out and compares that text is not itself proved (omega64lang#34). Printing is outside the proof."
    return "$missing"
)

compile_rust() (
    [ "$#" = 4 ] || return 2
    [ "$(bootstrap_digest "$business_audit")" = "$audit_digest" ] || return 125
    [ "$(bootstrap_digest "$trusted_program")" = "$trusted_digest" ] || return 125
    observed=$(bootstrap_digest "$1") || return 1
    printf 'business %s %s [%s] [%s] [%s]\n' "$audit_digest" "$business_audit" "$3" "$4" "$1" >> "$boot_log" || return 1
    status=0
    report=$(audit_business "$business_audit" "$3" "$4" "$1" "$trusted_program" 2>&1) || status=$?
    printf '%s\n' "$report"
    printf 'business exit %s\n' "$status" >> "$boot_log" || return 1
    record_audit "$1" "$status" "$report" || return 1
    [ "$status" = 0 ] || return "$status"
    [ "$(bootstrap_digest "$1")" = "$observed" ] || return 125
    [ "$(bootstrap_digest "$boot_rustc")" = "$boot_rustc_digest" ] ||
        { bootstrap_error 'rustc identity changed'; return 1; }
    sha256sum "$1" >> "$boot_log" || return 1
    bounded_run env -i LC_ALL=C PATH=/usr/bin:/bin TMPDIR="$work" \
        "$boot_rustc" --edition=2021 -D warnings "$1" -o "$2" || return $?
    [ "$(bootstrap_digest "$1")" = "$observed" ] || return 125
)

run_rust() {
    sha256sum "$1" >> "$boot_log" || return 1
    bounded_run env -i LC_ALL=C PATH= "$1"
}

# Check both divisional conventions before a proof or a bundle comparison can
# stop replay. The frozen goal is independent of both compiler generations.
check_remainders() (
    row=0
    failed=0
    while IFS= read -r expected <&3; do
        row=$((row+1))
        IFS= read -r actual || actual='<missing>'
        case "$row" in
            21) source_line=26 ;;
            29) source_line=35 ;;
            *) continue ;;
        esac
        if [ "$actual" != "$expected" ]; then
            printf '%s goal row %s (source line %s): expected %s; got %s\n' \
                "$generation" "$row" "$source_line" "$expected" "$actual" >&2
            failed=1
        fi
        [ "$row" != 29 ] || break
    done 3< "$1"
    [ "$row" = 29 ] && return "$failed"
    bootstrap_error 'missing frozen remainder goals'
)

expect_compiler_rejection() {
    name=$1 diagnostic=$2 input=$3
    denied="$work/reject-$name"
    status=0
    report=$(compile_input "$input" "$genesis" "$denied" 2>&1) || status=$?
    printf '%s %s exit=%s\n%s\n' "$generation" "$name" "$status" "$report"
    [ "$status" = 1 ] && [ ! -e "$denied" ] && [ ! -L "$denied" ] ||
        { bootstrap_error "$generation $name rejected incorrectly"; return 1; }
    case "$report" in
        *"$diagnostic"*) ;;
        *) bootstrap_error "$generation $name diagnostic differs"; return 1 ;;
    esac
}

bootstrap_rejections() {
    printf '%s\n' 'bogus 0 0 0' > "$work/unknown.o64"
    expect_compiler_rejection unknown 'unknown operation on line 1' "$work/unknown.o64"
    printf '%s\n' 'plus $0 1 0' > "$work/forward.o64"
    expect_compiler_rejection forward 'invalid operand 1 on line 1' "$work/forward.o64"
    printf '%s\n' 'div 64 0 0' > "$work/undefined.o64"
    expect_compiler_rejection undefined 'invalid operand 2 on line 1' "$work/undefined.o64"
    (
        row=0
        while [ "$row" -lt 4097 ]; do
            printf '%s\n' 'meet 1 2 0'
            row=$((row+1))
        done
    ) > "$work/oversize.o64"
    expect_compiler_rejection row-limit 'row limit on line 4097' "$work/oversize.o64"
}

# Freeze each pair of status reports before writing an aggregate receipt.
run_bootstrap_pair() {
    pair_status=0
    for generation in B C; do
        printf '%s started\n' "$generation"
        set +e
        (
            set -e
            "$1" "$generation"
        )
        run_status=$?
        set -e
        printf '%s exit %s\n' "$generation" "$run_status"
        if [ "$pair_status" = 0 ]; then pair_status=$run_status; fi
    done
}
run_rewire() {
    printf 'offset %s term %s to %s\n' "$1" "$2" "$3"
    printf "\\$(printf '%03o' "$(($3%256))")" | dd of="$changed" bs=1 seek="$1" conv=notrunc status=none || return 1
    expect_failure rust 1 'MMB expression mismatch' omega64mm0-cli verify --genesis "$genesis" \
        --target "$control/columns.mm0" --proof "$changed" --require-witness || return 1
    instruction=$(printf 'ucmd: %X: UTerm %s\n\nunify failure at term' "$(($1-1))" "$3")
    report=$(expect_failure c 255 "$instruction" mm0-c "$changed" < "$control/columns.mm0") || {
        printf '%s\n' "$report"
        return 1
    }
    printf '%s\n' "${report%%unify failure at term*}unify failure at term"
    printf "\\$(printf '%03o' "$(($2%256))")" | dd of="$changed" bs=1 seek="$1" conv=notrunc status=none || return 1
    checked=$((checked+1))
}

# libtest also succeeds when the filter selects nothing.
check_genesis_reference() (
    name=genesis_reference_checks_each_body_and_its_source
    status=0
    output=$("$1" --exact "$name" --format pretty --color=never) || status=$?
    printf '%s\n' "$output"
    [ "$status" = 0 ] || exit "$status"
    case "
$output
" in
        *"
test $name ... ok
"*) ;;
        *) exit 1 ;;
    esac
)

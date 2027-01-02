# Sourced by replay.sh. Keep scores and provenance separate from the old bundles.
agency_boundary_versions() {
    printf 'agency_boundary 1\n'
    bundle_versions
}

verify_agency_boundary() (
    directory=$1
    reference_rs=$2
    work=$repo
    check_local_tools "$tools"
    original=$record
    check_genesis_reference "$tools/genesis-reference"
    expected=$(awk '$2=="program.rs"{print $1}' "$repo/spec/replay.sha256")
    [ "$(bootstrap_digest "$reference_rs")" = "$expected" ] || {
        printf 'agency_boundary reference differs\n' >&2
        exit 1
    }
    [ -d "$directory" ] && [ ! -L "$directory" ] || exit 1
    (
        cd -P "$directory"
        set --
        for id in cold bath; do
            for ext in mm0 mm1 mmb nodes rs actual; do
                set -- "$@" "$id.$ext"
            done
        done
        manifest="$repo/spec/agency_boundary.sha256"
        members=$(awk '{print $2}' "$manifest")
        [ "$members" = "$(printf '%s\n' "$@")" ] || exit 1
        set -- "$@" versions
        for member do
            [ -f "$member" ] && [ ! -L "$member" ] || {
                printf 'invalid agency_boundary member %s\n' "$member" >&2
                exit 1
            }
        done
        count=0
        for member in * .[!.]* ..?*; do
            if [ -e "$member" ] || [ -L "$member" ]; then count=$((count+1)); fi
        done
        [ "$count" = "$#" ] || { printf 'extra agency_boundary member\n' >&2; exit 1; }
        agency_boundary_versions | cmp - versions
        sha256sum --strict -c "$manifest"
    )
    for id in cold bath; do
        question="$repo/tests/observer/agency-boundary-$id"
        part="$directory/$id"
        verify_business "$question.o64" "$part"
        "$tools/omega64mm0-cli" verify --genesis "$genesis" --target "$part.mm0" \
            --proof "$part.mmb" --require-witness
        "$tools/omega64mmx-cli" --agency-boundary-nodes "$id" "$part.nodes"
        audit_business "$tools/omega64-audit" "$question.o64" "$question.goal" "$part.rs" "$reference_rs"
        cmp "$question.goal" "$part.actual"
        printf '%s agency_boundary %s verified\n' "$generation" "$id"
    done
    check_local_tools "$tools"
    [ "$original" = "$record" ] || exit 1
)

produce_agency_boundary() (
    directory="$result/agency_boundary"
    mkdir "$directory"
    agency_boundary_versions > "$directory/versions"
    for id in cold bath; do
        question="$repo/tests/observer/agency-boundary-$id"
        built="$work/agency-boundary-$id"
        part="$directory/$id"
        compile_input "$question.o64" "$genesis" "$built"
        "$mm1" compile -W -s "$built/program.mm1" "$built/program.mmb"
        verify_business "$question.o64" "$built/program"
        "$tools/omega64mm0-cli" verify --genesis "$genesis" --target "$built/program.mm0" \
            --proof "$built/program.mmb" --require-witness
        "$tools/omega64mmx-cli" --agency-boundary-nodes "$id" "$built/program.nodes"
        compile_rust "$built/program.rs" "$built/native" "$question.o64" "$question.goal"
        run_rust "$built/native" > "$part.actual"
        cmp "$question.goal" "$part.actual"
        for ext in mm0 mm1 mmb nodes rs; do
            mv -- "$built/program.$ext" "$part.$ext"
        done
    done
    case "$generation" in B) other=C ;; C) other=B ;; esac
    expect_failure agency-boundary-generation 1 'versions differ' sh replay.sh --agency-boundary-offline \
        "$directory" "$other" "$boot_digest" "$trusted_program"
    # Same numeric zero, wrong predecessor. The first action must use E, not w.
    sed '10s/word64 3 3 /word64 3 2 /' "$directory/cold.nodes" > "$work/boundary-rewired.nodes"
    expect_failure agency-boundary-wire 1 'reference bits or raw operands differ' omega64mmx-cli \
        --agency-boundary-nodes cold "$work/boundary-rewired.nodes"
    sh replay.sh --agency-boundary-offline "$directory" "$generation" "$boot_digest" "$trusted_program"
)

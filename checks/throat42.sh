# Sourced by replay.sh. Keep the research evidence outside the frozen bundle.
throat42_cases='step memory agency fold hot'

throat42_versions() {
    printf 'throat42 1\n'
    bundle_versions
}

verify_throat42() (
    directory=$1
    reference_rs=$2
    work=$repo
    check_local_tools "$tools"
    original=$record
    check_genesis_reference "$tools/genesis-reference"
    expected=$(awk '$2=="program.rs"{ print $1 }' "$repo/spec/replay.sha256")
    [ "$(bootstrap_digest "$reference_rs")" = "$expected" ] || {
        printf 'throat42 reference differs\n' >&2
        exit 1
    }
    [ -d "$directory" ] && [ ! -L "$directory" ] || exit 1
    (
        cd -P "$directory"
        set --
        for id in $throat42_cases; do
            for ext in mm0 mm1 mmb nodes rs actual; do
                set -- "$@" "$id.$ext"
            done
        done
        members=$(awk '{print $2}' "$repo/spec/throat42.sha256")
        [ "$members" = "$(printf '%s\n' "$@")" ] || exit 1
        set -- "$@" versions
        for member do
            [ -f "$member" ] && [ ! -L "$member" ] || {
                printf 'invalid throat42 member %s\n' "$member" >&2
                exit 1
            }
        done
        count=0
        for member in * .[!.]* ..?*; do
            if [ -e "$member" ] || [ -L "$member" ]; then count=$((count+1)); fi
        done
        [ "$count" = "$#" ] || { printf 'extra throat42 member\n' >&2; exit 1; }
        throat42_versions | cmp - versions
        sha256sum --strict -c "$repo/spec/throat42.sha256"
    )
    for id in $throat42_cases; do
        question="$repo/tests/observer/throat42-$id"
        part="$directory/$id"
        verify_business "$question.o64" "$part"
        "$tools/omega64mm0-cli" verify --genesis "$genesis" --target "$part.mm0" \
            --proof "$part.mmb" --require-witness
        "$tools/omega64mmx-cli" --throat42-nodes "$id" "$part.nodes"
        audit_business "$tools/omega64-audit" "$question.o64" "$question.goal" "$part.rs" "$reference_rs"
        cmp "$question.goal" "$part.actual"
        printf '%s throat42 %s verified\n' "$generation" "$id"
    done
    check_local_tools "$tools"
    [ "$original" = "$record" ] || exit 1
)

produce_throat42() (
    directory="$result/throat42"
    mkdir "$directory"
    throat42_versions > "$directory/versions"
    for id in $throat42_cases; do
        question="$repo/tests/observer/throat42-$id"
        built="$work/throat42-$id"
        part="$directory/$id"
        compile_input "$question.o64" "$genesis" "$built"
        "$mm1" compile -W -s "$built/program.mm1" "$built/program.mmb"
        verify_business "$question.o64" "$built/program"
        "$tools/omega64mm0-cli" verify --genesis "$genesis" --target "$built/program.mm0" \
            --proof "$built/program.mmb" --require-witness
        "$tools/omega64mmx-cli" --throat42-nodes "$id" "$built/program.nodes"
        compile_rust "$built/program.rs" "$built/native" "$question.o64" "$question.goal"
        run_rust "$built/native" > "$part.actual"
        cmp "$question.goal" "$part.actual"
        for ext in mm0 mm1 mmb nodes rs; do
            mv -- "$built/program.$ext" "$part.$ext"
        done
    done

    # A valid file with the wrong provenance, or one bad edge, must fail at
    # the designated layer. Keep the actual files intact for the last replay.
    case "$generation" in B) other=C ;; C) other=B ;; esac
    expect_failure throat42-generation 1 'versions differ' sh replay.sh --throat42-offline \
        "$directory" "$other" "$boot_digest" "$trusted_program"
    expect_failure throat42-digest 1 'versions differ' sh replay.sh --throat42-offline \
        "$directory" "$generation" "$boot_source_digest" "$trusted_program"
    printf 'shr 1 64 0\n' > "$work/shift.o64"
    expect_compiler_rejection shift 'invalid operand 2 on line 1' "$work/shift.o64"
    printf 'plus 0 0 0\ncount $0 0 0\n' > "$work/word.o64"
    expect_compiler_rejection word 'incompatible layout at operand 1 on line 2' "$work/word.o64"
    step="$repo/tests/observer/throat42-step.o64"
    sed '6s/\$2 /$1 /' "$step" > "$work/other-clock.o64"
    expect_failure throat42-clock 1 'Name(5)' omega64mmx-receive "$genesis" \
        "$work/other-clock.o64" "$directory/step.mm0" "$directory/step.mmb" "$directory/step.rs"
    head -c 16 "$directory/step.mmb" > "$work/short.mmb"
    expect_failure throat42-truncated 1 'receiver rejected' omega64mmx-receive "$genesis" \
        "$step" "$directory/step.mm0" "$work/short.mmb" "$directory/step.rs"
    sed 's/^746 \(.*\) 0$/746 \1 1/' "$directory/memory.nodes" > "$work/clock.nodes"
    expect_failure throat42-remainder 1 'step 8: expected remainder 0, got 1' omega64mmx-cli \
        --throat42-nodes memory "$work/clock.nodes"
    sh replay.sh --throat42-offline "$directory" "$generation" "$boot_digest" "$trusted_program"
)

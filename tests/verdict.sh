#!/bin/sh
set -eu
. ./checks/verdict.sh

# A partial digest listing must fail even if the command prints output.
(
    versions() { printf 'kernel pinned\n'; }
    sha256sum() {
        [ "$*" = 'Cargo.toml Cargo.lock crates/omega64mmx-core/Cargo.toml crates/omega64mmx-core/src/lib.rs crates/omega64mmx-cli/Cargo.toml crates/omega64mmx-cli/src/main.rs tests/ch38.o64 tests/ch38.goal' ] || return 98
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

#!/bin/sh
set -eu
. ./checks/verdict.sh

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

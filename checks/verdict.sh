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

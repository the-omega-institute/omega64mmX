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

# The four-row control is pinned by digest before using these offsets.
# Positions 0..126 have one-byte IDs, 127..255 have two-byte IDs.
rewire_cases() {
    for start in 52144 52600 52992 53448; do
        case $start in
            52144) first=129; stride=5 ;;
            52600) first=193; stride=5 ;;
            52992) first=257; stride=6 ;;
            53448) first=321; stride=6 ;;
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

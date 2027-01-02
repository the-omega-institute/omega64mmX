#!/bin/sh
# Command-boundary mock; no actual rustc/compiler execution in this test.
set -eu
repo=$(pwd -P)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
. ./checks/macos/setup.sh
cp() { cat "$1" > "$2"; }
uname() { printf 'Darwin\n'; }
command() {
    case "$*" in
        '-v rustc') printf '%s/fake/rustc\n' "$scratch" ;;
        '-v rustup') return 1 ;;
        '-v gmv') printf '/bin/mv\n' ;;
        '-v gdate') printf '/bin/date\n' ;;
        '-v sha256sum') printf '%s/fake/sha256sum\n' "$scratch" ;;
        *) return 98 ;;
    esac
}
mkdir "$scratch/fake"
cat > "$scratch/fake/rustc" <<'MOCK'
#!/bin/sh
printf '%s\n' "$*" >> "$MOCK_HOST_LOG"
while [ "$#" -gt 0 ]; do
    if [ "$1" = -o ]; then
        shift
        case "$1" in
            */rename-test) printf '#!/bin/sh\nexit 0\n' > "$1"; chmod +x "$1" ;;
            *) printf 'mock archive\n' > "$1" ;;
        esac
        exit 0
    fi
    shift
done
MOCK
chmod +x "$scratch/fake/rustc"
cat > "$scratch/fake/sha256sum" <<'MOCK'
#!/bin/sh
if [ "$1" = -c ]; then
    directory=${2%/*}
    [ "$(/bin/cat "$directory/librenameat2.a")" = 'mock archive' ]
else
    for input do printf '0000000000000000000000000000000000000000000000000000000000000000  %s\n' "$input"; done
fi
MOCK
chmod +x "$scratch/fake/sha256sum"
PATH="$scratch/fake:$PATH"
export PATH
MOCK_HOST_LOG="$scratch/compiler-log"
export MOCK_HOST_LOG
SDKROOT="$scratch/mock-sdk"
mkdir -p "$SDKROOT/usr/lib"
: > "$SDKROOT/usr/lib/libSystem.tbd"
prepare_macos_host > "$scratch/host-log"
[ -x "$scratch/host-bin/rustc" ]
[ "$(wc -l < "$MOCK_HOST_LOG" | tr -d ' ')" = 2 ]
[ "$(cat "$scratch/host-bin/rustc-path")" = "$scratch/fake/rustc" ]
# Wrapper checks inputs and forwards flags to the mock.
"$scratch/host-bin/rustc" --version
[ "$(tail -1 "$MOCK_HOST_LOG")" = "-C link-arg=$scratch/host-bin/librenameat2.a --version" ]
env -i PATH=/usr/bin:/bin MOCK_HOST_LOG="$MOCK_HOST_LOG" "$scratch/host-bin/rustc" --version
[ "$(wc -l < "$MOCK_HOST_LOG" | tr -d ' ')" = 4 ]
printf 'tampered\n' >> "$scratch/host-bin/librenameat2.a"
if "$scratch/host-bin/rustc" --version > /dev/null 2>&1; then exit 1; fi
[ "$(wc -l < "$MOCK_HOST_LOG" | tr -d ' ')" = 4 ]
uname() { printf 'Linux\n'; }
before=$PATH
prepare_macos_host
[ "$PATH" = "$before" ]
printf 'macOS host mock command/identity/argument tests PASS\n'

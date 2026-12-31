#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$DIR/.." && pwd)"
SRC="$DIR/certify_discrete_green.c"
OUT_O0="$ROOT/results/c99_O0.txt"
OUT_O2="$ROOT/results/c99_O2.txt"
OUT_UBSAN="$ROOT/results/c99_ubsan.txt"
BIN_O0="$DIR/.cert_O0"
BIN_O2="$DIR/.cert_O2"
BIN_UBSAN="$DIR/.cert_ubsan"

cleanup() {
    rm -f "$BIN_O0" "$BIN_O2" "$BIN_UBSAN"
}
trap cleanup EXIT

mkdir -p "$ROOT/results"

CFLAGS_COMMON="-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin"
gcc $CFLAGS_COMMON -O0 "$SRC" -o "$BIN_O0"
gcc $CFLAGS_COMMON -O2 "$SRC" -o "$BIN_O2"
gcc $CFLAGS_COMMON -O1 -g -fsanitize=undefined,address "$SRC" -o "$BIN_UBSAN"

FMA_O0=$(objdump -d "$BIN_O0" | grep -icE 'v?fn?m(add|sub)' || true)
FMA_O2=$(objdump -d "$BIN_O2" | grep -icE 'v?fn?m(add|sub)' || true)
if [ "$FMA_O0" -ne 0 ] || [ "$FMA_O2" -ne 0 ]; then
    echo "FAIL: FMA instructions detected (O0=$FMA_O0, O2=$FMA_O2)" >&2
    exit 1
fi

"$BIN_O0" > "$OUT_O0"
"$BIN_O2" > "$OUT_O2"
"$BIN_UBSAN" > "$OUT_UBSAN"

SHA_O0=$(sha256sum "$OUT_O0" | awk '{print $1}')
SHA_O2=$(sha256sum "$OUT_O2" | awk '{print $1}')
SHA_UB=$(sha256sum "$OUT_UBSAN" | awk '{print $1}')

if [ "$SHA_O0" != "$SHA_O2" ] || [ "$SHA_O0" != "$SHA_UB" ]; then
    echo "FAIL: output digest mismatch (-O0=$SHA_O0, -O2=$SHA_O2, UBSan=$SHA_UB)" >&2
    exit 1
fi

"$BIN_O0" --selftest >/dev/null

echo "FMA=0"
echo "-O0 == -O2 == UBSan+ASan (SHA-256: $SHA_O0)"
cat "$OUT_O0"

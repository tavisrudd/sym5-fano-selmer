#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-check}
if [[ $# -gt 1 || ! $mode =~ ^(check|short|long|deeper)$ ]]; then
    echo "Usage: bash replay.sh [check|short|long|deeper]" >&2
    exit 2
fi
sha256sum --quiet -c SHA256SUMS
temp=$(mktemp -d "${TMPDIR:-/tmp}/relative29.XXXXXXXX")
trap 'rm -rf -- "$temp"' EXIT
py=("${PYTHON:-python3}" -B)
"${py[@]}" line_field.py | cmp - line_field.json
case "$mode" in
    check)
        "${py[@]}" -c 'import lzma,sys; sys.stdout.buffer.write(lzma.open("matches.xz").read())' > "$temp/stream"
        ;;
    short)
        "${py[@]}" traces.py "$temp" | cmp - traces.json
        cat "$temp"/raw-{0..63} > "$temp/long"
        "${py[@]}" relative_primes.py "$temp/long" | cmp - relative_primes.json
        "${py[@]}" relative_check.py "$temp/long"
        ;;
    long|deeper)
        export RELATIVE_EXPONENT=30
        if [[ $mode == deeper ]]; then export RELATIVE_EXPONENT=31; fi
        "${py[@]}" relative_long.py "$temp" | cmp - "relative_$mode.json"
        ;;
esac
if [[ $mode == check || $mode == short ]]; then
    "${py[@]}" gluing_digits.py "$temp/stream" | cmp - gluing_digits.json
    "${py[@]}" gluing_orbits.py "$temp/stream" | cmp - gluing_orbits.json
fi
"${py[@]}" relative_bounds.py | cmp - relative_bounds.json
"${py[@]}" check.py
echo "relative29 $mode passed"

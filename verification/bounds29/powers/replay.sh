#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
sha256sum --quiet -c SHA256SUMS
(cd ../../new69 && bash replay.sh check)
python check.py | cmp - expected.txt
cat expected.txt
case "${1:-check}" in
check) exit 0 ;;
direct|full) ;;
*) echo 'Use check, direct or full' >&2; exit 2 ;;
esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
(cd ../../relative29 && python traces.py "$work" | cmp - traces.json)
python odd_direct.py "$work/raw-0" | cmp - odd_direct.json
python odd_direct_check.py "$work/raw-0" | cmp - odd_direct_check.txt
python odd_eleven.py "$work" | cmp - odd_eleven.txt
python odd_eleven_check.py "$work" | cmp - odd_eleven_check.txt
cat odd_direct_check.txt odd_eleven_check.txt
if [[ $1 == full ]]; then
    python relative_character.py "$work" | cmp - relative_character.jsonl
    python relative_character_cross.py "$work" relative_character.jsonl "${JOBS:-1}" | cmp - relative_character_cross.txt
    cat relative_character_cross.txt
fi

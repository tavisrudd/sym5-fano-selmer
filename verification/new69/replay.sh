#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
sha256sum --quiet -c SHA256SUMS
case "${1:-check}" in
check)
    python relative_minorant.py minor33.txt | cmp - minor33.json
    python check.py | cmp - result.json
    cat result.json
    ;;
full)
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    (cd ../relative29 && python traces.py "$work" | cmp - traces.json)
    cat "$work"/raw-{0..63} > "$work/long"
    python relative_smooth.py "$work/long" | cmp - relative_smooth.json
    python relative_order34.py "$work/order"
    python relative_triangles.py "$work/order" "$work/long" | cmp - relative_triangles.json
    bash replay.sh check
    ;;
*) exit 2 ;;
esac

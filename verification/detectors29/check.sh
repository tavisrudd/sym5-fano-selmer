#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -std=c++17 -O3 -Wall -Wextra -Werror test_enumerate.cpp -o "$work/probe"
"$work/probe"
g++ -std=c++17 -O3 -Wall -Wextra -Werror star.cpp -o "$work/star"
sage -python star.py "$work/star" >"$work/result.json"
cmp "$work/result.json" check29.json
gp -fq pencil.gp </dev/null >"$work/pencil.txt" 2>&1
cmp "$work/pencil.txt" pencil.txt
echo 'Two-prime detector and pencil verified'
if [[ "$#" == 1 && "$1" == --full ]]; then
    sage -python replay.py "$work/result.json" >"$work/replay.txt"
    cmp "$work/replay.txt" replay.txt
    echo 'Separate Sage enumeration and chord comparison verified'
elif [[ "$#" != 0 ]]; then
    exit 2
fi

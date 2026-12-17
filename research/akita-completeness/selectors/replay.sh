#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
base="$(cd "$(dirname "$0")" && pwd)"
cd "$base"
export PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d "$base/recheck.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
case "${1-}" in ""|--local|--draws) ;; *) exit 2 ;; esac
for name in check moments squares; do
    c++ -std=c++17 -O3 -Wall -Wextra -Werror "$name.cpp" -o "$work/$name"
done
cd "$work"
./squares > tails
if [[ "${1-}" != --local ]]; then
    mkdir samples
    python3 -B "$base/draws.py" samples > samples/trials.jsonl
    diff -rq samples "$base/samples"
    python3 -B "$base/energy.py" tails "$base/development.json" samples/draw*.json | diff -u "$base/results.jsonl" -
    echo 'Replayed eight fresh nonzero histories, tensor factors, complete rank logs and joint probability calculations.'
fi
if [[ "${1-}" = --draws ]]; then exit 0; fi
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$base/construct.cpp" -o construct
python3 -B "$base/../denseb/tape.py" 0 fixture
python3 -B "$base/../denseb/masks.py" 0 masks
python3 -B "$base/point.py" zero points
./moments fixture > baseline
cmp baseline "$base/../denseb/refined2.json"
echo 'Recovered the previous zero-selector moment file byte for byte.'
python3 -B "$base/point.py" 0 points
./check fixture | diff -u "$base/rank.log" -
./moments fixture > development.json
diff -q development.json "$base/development.json"
mkdir vectors
./construct fixture vectors | diff -u "$base/construction.log" -
python3 -B "$base/reconstruct.py" vectors | diff -u "$base/reconstruction.log" -
echo 'Reconstructed the nonzero openings and a shared perturbation using separate polynomial arithmetic.'
python3 -B "$base/energy.py" tails development.json "$base"/samples/draw*.json | diff -u "$base/results.jsonl" -
python3 -B "$base/tests.py" tails
bash "$base/../lean-check.sh" selectors/Opening.lean | diff -u "$base/lean.log" -
echo 'Passed all finite tests, probability arithmetic and Lean checks.'

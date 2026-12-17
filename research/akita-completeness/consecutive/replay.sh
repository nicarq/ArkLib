#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
base="$(cd "$(dirname "$0")" && pwd)"
cd "$base"
shasum -a 256 -c --quiet frozen.sha256
work=$(mktemp -d "$base/replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
mode="${1:---local}"
case "$mode" in --local|--verify|--numbers|--full) ;; *) exit 2 ;; esac
build(){
    c++ -O3 -std=c++17 -Wall -Wextra -Werror "$base/$1.cpp" -o "$work/$2"
}
cd "$work"
if [[ "$mode" == --numbers || "$mode" == --full ]]; then
    build rank rank
    build ../selectors/squares squares
    ./squares >tails
    if [[ "$mode" == --numbers ]]; then
        python3 -B "$base/numerical.py" >numbers
        diff -u "$base/regenerated.jsonl" numbers
        echo 'Recomputed all 16 projected distributions and moment bounds.'
    else
        python3 -B "$base/run_cases.py" cases >results
        python3 -B "$base/new.py" fresh 0 1 2 3 >first
        python3 -B "$base/new.py" fresh 4 5 6 7 >last
        for f in results first last; do diff -u "$base/$f.jsonl" "$f"; done
        diff -rq "$base/cases" cases
        diff -rq "$base/fresh" fresh
        echo 'Recomputed the complete high, low and energy tests for both series.'
    fi
elif [[ "$mode" == --verify ]]; then
    build dump dump
    build project project
    python3 -B "$base/verify_cases.py" regenerated >verified
    diff -u "$base/checked.log" verified
    echo 'Verified the eight original corrections using direct polynomial arithmetic.'
else
    build ../moving/check original
    build project project
    build dump dump
    python3 -B "$base/../moving/root.py" 0
    cp "$base/../moving/controls/blocked.root" root
    shasum -a 256 -c --quiet "$base/input.sha256"
    code=0
    ./original >baseline || code=$?
    test "$code" -eq 1
    cmp baseline "$base/baseline.log"
    ./project certificate >projection
    cmp projection "$base/projection.log"
    python3 -B "$base/negative.py" | diff -u "$base/negative.log" -
    python3 -B "$base/../moving/root.py" 0
    cp "$base/../moving/controls/blocked.root" root
    gzip -dc "$base/certificates/case0.gz" | cmp - certificate
    mkdir reference
    ./dump fixture reference
    python3 -B "$base/witness.py" --prefix | diff -u "$base/independent.log" -
    echo 'Reproduced the original failure and verified the corrected image on the same input.'
    bash "$base/../lean-check.sh" consecutive/Projection.lean | diff -u "$base/lean.log" -
    bash "$base/../lean-check.sh" consecutive/Budget.lean | diff -u "$base/budget.log" -
    echo 'Lean verified the overlap, projection, count and budget results.'
fi
python3 -B "$base/tests.py"

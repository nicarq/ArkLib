#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
shasum -a 256 --check --quiet frozen.sha256
mode="${1:---local}"
case "$mode" in --quick|--local|--verify|--full) ;; *) exit 2 ;; esac
work=$(mktemp -d "$here/replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
build(){
    c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/$1.cpp" -o "$work/$2"
}
cd "$work"
build squares squares
./squares > tails
python3 -B "$here/tests.py" tails -v
bash "$here/../lean-check.sh" aligned/Aligned.lean > lean.log
diff -u "$here/lean.log" lean.log
bash "$here/../lean-check.sh" aligned/fragments/Retry.lean > retry.log
diff -u "$here/fragments/retry.log" retry.log
bash "$here/../lean-check.sh" aligned/fragments/Conditional.lean > conditional.log
diff -u "$here/fragments/conditional.log" conditional.log
echo 'Checked all four exact tail tables, the recorded cases and fifteen Lean declarations.'
if [[ "$mode" == --quick ]]; then exit 0; fi
python3 -B "$here/../moving/root.py" 0
cp "$here/../moving/controls/aligned.root" root
shasum -a 256 --check --quiet "$here/input.sha256"
if [[ "$mode" != --verify ]]; then
    build check check
    python3 -B "$here/run.py" cases ./check tails 0 > original
    head -n 1 "$here/first.jsonl" > expected
    diff -u expected original
    diff -u "$here/rank.log" cases/case0.log
    for f in witness5 witness6 score.json; do gzip -dc "$here/cases/$f.gz" |cmp - "$f"; done
    echo 'Reproduced the original aligned history, ranks, witnesses and probability bound.'
fi
if [[ "$mode" == --verify || "$mode" == --full ]]; then
    build ../consecutive/dump dump
    build low low
    mkdir reference
    ./dump fixture reference > /dev/null
    ./low > low.log
    gzip -dc "$here/cases/witness1.gz" |cmp - witness1
    python3 -B "$here/independent.py" 1 >> low.log
    diff -u "$here/low.log" low.log
    for i in 5 6; do gzip -dc "$here/cases/witness$i.gz" > "witness$i"; done
    python3 -B "$here/independent.py" 5 6 >high.log
    diff -u "$here/high.log" high.log
    echo 'Verified 51 lifts and replayed three one-image changes with the early observations fixed.'
fi
if [[ "$mode" == --full ]]; then
    python3 -B "$here/run.py" cases ./check tails 1 2 >>original
    python3 -B "$here/run.py" cases ./check tails 3 4 >last
    diff -u "$here/first.jsonl" original
    diff -u "$here/last.jsonl" last
    for i in 1 2 3 4; do diff -u "$here/cases/case$i.log" "cases/case$i.log"; done
    echo 'Reproduced all four additional inputs and results.'
fi

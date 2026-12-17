#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
if test "$#" = 0; then
  bash fullrank/replay.sh
elif test "$#" != 1 || test "$1" != --local; then
  exit 2
fi
bash lean-check.sh law/Transfer.lean | diff -u law/lean.log -
cd law
out=$(mktemp -d "$PWD/check.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
for name in pilot lift trials moments; do
  c++ -std=c++17 -Wall -Wextra -Werror -O3 "$name.cpp" -o "$out/$name"
done
"$out/pilot" | diff -u rank.log -
echo 'Checked both CRT components and isolated digit positions.'
for i in 0 1; do
  "$out/moments" "$i" | diff -q "base$i.json" -
done
python3 -B rejection.py | diff -u rejection.txt -
for name in bounds next intervals; do
  target=$name
  if test "$name" = bounds; then target=results; fi
  python3 -B "$name.py" | diff -u "$target.json" -
done
python3 -B test_law.py
python3 -B sample.py "$out/trials" audit "$out"
"$out/lift" 0 "$out/repeated"
"$out/lift" 1 "$out/distinct"
python3 -B verify.py "$out"
python3 -B sample.py "$out/trials" replay
echo 'PASS. Two conditional shared-setup families, joint rank and raw score calculations, restricted L3 and L4 budgets.'

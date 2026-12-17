#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
case "${1-}" in
  "") bash law/replay.sh --local ;;
  --local|--probes) ;;
  *) exit 2 ;;
esac
base="$PWD/denseb"
work=$(mktemp -d "$base/recheck.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
run_probes(){
  python3 -B "$base/probes.py" replay "$work/check" | diff -u "$base/corrected.log" -
  python3 -B "$base/additional.py" "$work/moments" | diff -u "$base/additional.jsonl" -
  echo 'Replayed all eight independently sampled rank certificates and arithmetic checks.'
}
for name in check moments; do
  c++ -std=c++17 -O3 -Wall -Wextra -Werror "$base/$name.cpp" -o "$work/$name"
done
if [[ "${1-}" = --probes ]]; then run_probes; exit 0; fi
bash lean-check.sh denseb/Correction.lean | diff -u denseb/lean.log -
c++ -std=c++17 -O3 -Wall -Wextra -Werror denseb/construct.cpp -o "$work/construct"
cd "$work"
python3 -B "$base/tape.py" 0 fixture
python3 -B "$base/masks.py" 0 masks
for i in 0 1 2; do
   ./check fixture "$i" | diff -u "$base/rank$i.log" -
   ./moments fixture "$i" | diff -q "$base/refined$i.json" -
   echo "Checked shared-tape certificate and moments $i."
done
mkdir vectors
./construct fixture vectors | diff -u "$base/construct.log" -
python3 -B "$base/verify.py" vectors | diff -u "$base/verify.log" -
echo 'Reconstructed a perturbation and independently verified compression, openings and prior products.'
python3 -B "$base/bounds.py" | diff -u "$base/results.json" -
python3 -B "$base/next.py" | diff -u "$base/next.json" -
python3 -B "$base/test_dense.py"
if [[ $# = 0 ]]; then run_probes; fi
echo 'PASS. Formal product corrections, rank counting inputs and conditional nonce budgets.'

#!/bin/bash
# Rebuilds ../MaskLawExact.lean, checks it with lean-check.sh and writes ../check-masklawexact.log.
set -u
cd "$(dirname "$0")"
bash build.sh
cd ../../..
log=offset/lean-plan/check-masklawexact.log
cmd='MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/MaskLawExact.lean'
{
  echo "command: $cmd"
  date -u
  shasum -a 256 offset/lean-plan/MaskLawExact.lean offset/lean-plan/Filter.lean \
    offset/lean-plan/Terminal.lean offset/lean-plan/Colex.lean offset/lean-plan/Model.lean \
    offset/lean-plan/annulus/part0_pool.lean offset/lean-plan/terminal/part4_exhaust.lean
} > "$log"
start=$(date +%s)
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages \
  bash lean-check.sh offset/lean-plan/MaskLawExact.lean >> "$log" 2>&1
code=$?
end=$(date +%s)
{
  echo "exit code: $code"
  echo "wall seconds: $((end - start))"
  echo "forbidden tokens (sorry|axiom|native_decide|ofReduceBool|set_option) in MaskLawExact.lean, outside #print axioms lines: $(grep -v '^#print axioms' offset/lean-plan/MaskLawExact.lean | grep -c -E '\bsorry\b|\baxiom\b|native_decide|ofReduceBool|set_option')"
} >> "$log"
exit $code

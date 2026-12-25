#!/bin/bash
# Rebuilds ../L5Link.lean, checks it with lean-check.sh and writes ../check-l5link.log.
set -u
cd "$(dirname "$0")"
bash build.sh || exit 1
cd ../../..
log=offset/lean-plan/check-l5link.log
cmd='MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/L5Link.lean'
{
  echo "command: $cmd"
  date -u
  shasum -a 256 offset/lean-plan/L5Link.lean offset/lean-plan/MaskLawExact.lean \
    offset/lean-plan/FieldDigits.lean offset/lean-plan/l5range/part*.lean \
    offset/lean-plan/l4attempt/part1_charge.lean
} > "$log"
start=$(date +%s)
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages \
  bash lean-check.sh offset/lean-plan/L5Link.lean >> "$log" 2>&1
code=$?
end=$(date +%s)
{
  echo "exit code: $code"
  echo "wall seconds: $((end - start))"
  echo "forbidden tokens (sorry|axiom|native_decide|ofReduceBool|set_option) in L5Link.lean, outside #print axioms lines: $(grep -v '^#print axioms' offset/lean-plan/L5Link.lean | grep -c -E '\bsorry\b|\baxiom\b|native_decide|ofReduceBool|set_option')"
} >> "$log"
exit $code

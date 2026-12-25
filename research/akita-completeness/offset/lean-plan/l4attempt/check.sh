#!/bin/bash
# Rebuilds ../L4Attempt.lean, checks it with lean-check.sh and writes ../check-l4attempt.log.
set -u
cd "$(dirname "$0")"
bash build.sh
cd ../../..
log=offset/lean-plan/check-l4attempt.log
cmd='MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/L4Attempt.lean'
{
  echo "command: $cmd"
  date -u
  shasum -a 256 offset/lean-plan/L4Attempt.lean offset/lean-plan/MaskLawExact.lean \
    offset/lean-plan/Encoding.lean offset/lean-plan/L4Entry.lean offset/lean-plan/FieldDigits.lean \
    offset/lean-plan/encoding/p4*.lean
} > "$log"
start=$(date +%s)
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages \
  bash lean-check.sh offset/lean-plan/L4Attempt.lean >> "$log" 2>&1
code=$?
end=$(date +%s)
{
  echo "exit code: $code"
  echo "wall seconds: $((end - start))"
  echo "forbidden tokens (sorry|axiom|native_decide|ofReduceBool|set_option) in L4Attempt.lean, outside #print axioms lines: $(grep -v '^#print axioms' offset/lean-plan/L4Attempt.lean | grep -c -E '\bsorry\b|\baxiom\b|native_decide|ofReduceBool|set_option')"
} >> "$log"
exit $code

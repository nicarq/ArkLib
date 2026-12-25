#!/bin/bash
# Rebuilds ../L5Range.lean, checks it with lean-check.sh and writes ../check-l5range.log.
set -u
cd "$(dirname "$0")"
bash build.sh || exit 1
cd ../../..
log=offset/lean-plan/check-l5range.log
cmd='MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/L5Range.lean'
{
  echo "command: $cmd"
  date -u
  shasum -a 256 offset/lean-plan/L5Range.lean offset/lean-plan/PackedConv.lean \
    offset/lean-plan/TopRows.lean offset/lean-plan/MaskLawExact.lean
} > "$log"
start=$(date +%s)
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages \
  bash lean-check.sh offset/lean-plan/L5Range.lean >> "$log" 2>&1
code=$?
end=$(date +%s)
{
  echo "exit code: $code"
  echo "wall seconds: $((end - start))"
  echo "forbidden tokens (sorry|axiom|native_decide|ofReduceBool|set_option) in L5Range.lean, outside #print axioms lines: $(grep -v '^#print axioms' offset/lean-plan/L5Range.lean | grep -c -E '\bsorry\b|\baxiom\b|native_decide|ofReduceBool|set_option')"
} >> "$log"
exit $code

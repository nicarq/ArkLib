#!/bin/bash
# Builds Colex.lean and checks it; writes ../check-colex.log.
set -u
cd "$(dirname "$0")"
bash build.sh || exit 1
cd ../../..
start=$(date +%s)
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/Colex.lean > offset/lean-plan/check-colex.log 2>&1
code=$?
end=$(date +%s)
printf 'exit %s\nwall %s s\n' "$code" "$((end - start))" >> offset/lean-plan/check-colex.log
exit $code

#!/bin/bash
# Builds and checks ../SmallTerms.lean; writes ../check-smallterms.log.
set -u
cd "$(dirname "$0")"
bash build.sh
cd ../../..
start=$(date +%s)
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages \
  bash lean-check.sh offset/lean-plan/SmallTerms.lean > offset/lean-plan/check-smallterms.log 2>&1
code=$?
end=$(date +%s)
echo "exit code $code, wall time $((end - start)) s" >> offset/lean-plan/check-smallterms.log
tail -60 offset/lean-plan/check-smallterms.log

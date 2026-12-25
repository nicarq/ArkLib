#!/bin/bash
# Assembles ../L3Row.lean and checks it as one file, writing ../check-l3row.log.
set -u
cd "$(dirname "$0")"
./build.sh || exit 1
cd ../../..
start=$(date +%s)
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages \
  bash lean-check.sh offset/lean-plan/L3Row.lean > offset/lean-plan/check-l3row.log 2>&1
code=$?
echo "exit $code, wall $(( $(date +%s) - start )) s" >> offset/lean-plan/check-l3row.log
tail -n 25 offset/lean-plan/check-l3row.log

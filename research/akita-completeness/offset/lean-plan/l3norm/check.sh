#!/bin/bash
# Assembles ../L3Norm.lean, checks it and writes ../check-l3norm.log.
cd "$(dirname "$0")"
./build.sh || exit 1
cd ../../..
f=offset/lean-plan/L3Norm.lean
log=offset/lean-plan/check-l3norm.log
start=$(date +%s)
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh "$f" > "$log" 2>&1
code=$?
echo "exit $code, wall $(( $(date +%s) - start )) s" >> "$log"
tail -n 60 "$log"

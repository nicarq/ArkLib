#!/bin/bash
# Checks ../L4Entry.lean (or the file given) and writes ../check-l4entry.log.
cd "$(dirname "$0")/../../.."
f=${1:-offset/lean-plan/L4Entry.lean}
log=${2:-offset/lean-plan/check-l4entry.log}
start=$(date +%s)
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh "$f" > "$log" 2>&1
code=$?
echo "exit $code, wall $(( $(date +%s) - start )) s" >> "$log"
tail -n 60 "$log"

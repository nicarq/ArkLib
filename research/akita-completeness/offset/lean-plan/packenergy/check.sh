#!/bin/bash
cd "$(dirname "$0")/../../.."
f=${1:-offset/lean-plan/PackEnergy.lean}
log=${2:-offset/lean-plan/check-packenergy.log}
start=$(date +%s)
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh "$f" > "$log" 2>&1
code=$?
echo "exit $code, wall $(( $(date +%s) - start )) s" >> "$log"
tail -n 80 "$log"

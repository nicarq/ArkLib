#!/bin/bash
cd "$(dirname "$0")/../../.."
start=$(date +%s)
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/FieldDigits.lean 2>&1
code=$?
echo "exit $code, wall $(( $(date +%s) - start )) s"

#!/bin/bash
cd "$(dirname "$0")/../../.."
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/Bernstein.lean 2>&1
echo "exit $?"

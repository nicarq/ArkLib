#!/bin/bash
# Regenerates hazard_unif.txt, the target constants that Pi3Rows.lean checks.
# dump.c is hr/annealed.c plus one printf of the hazard constants at the chosen grid point.
# The F16 laws are replaced by the uniform law, because the Lean check runs on uniform digits.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
python3 -I - "$tmp/params_unif.txt" <<'PY'
import sys
lines = open("../../hr/params.txt").read().split("\n")
out, i = [], 0
while i < len(lines):
    out.append(lines[i])
    if lines[i].startswith("law F16_"):
        out.append(" ".join(["0x1p-4"] * 16))
        i += 1
    i += 1
open(sys.argv[1], "w").write("\n".join(out))
PY
cc -O2 -ffp-model=strict -o "$tmp/dump" dump.c -lpthread -lm
"$tmp/dump" l3 "$tmp/params_unif.txt" | awk '$1 == "HZ" && $3 == 0' > hazard_unif.txt

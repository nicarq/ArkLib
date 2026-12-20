#!/bin/bash
# Rebuild every root prefix of this note and rewrite its logs.
# Usage: bash columnlaw/roots/replay.sh STAGED WORK PYTHON
#   STAGED  directory prepared by slices/reconstruct.sh and directl3/check-prices.sh
#   WORK    new scratch directory, about 1 GB
#   PYTHON  an interpreter with numpy, for sim.py and structure.py
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
staged=$(cd "$1" && pwd)
mkdir -p "$2"
work=$(cd "$2" && pwd)
python=$3
all=(zero row-one row-field row-alldigits column-one equal-one equal-eight equal-alldigits
     equal-extreme equal-mult8 mult8 mult4 sparse1 sparse10 sparse50 identical proportional
     rank2 few-field few-extreme dense-field classzero0 classzero2 classzero3 scatter6 scatter56)
some=(equal-one sparse1 equal-extreme dense-field row-one column-one classzero0)
bash "$here/batch.sh" "$staged" "$work" 12 0 "${all[@]}" >/dev/null
for seed in 1 2 3 4; do bash "$here/batch.sh" "$staged" "$work" 12 "$seed" "${some[@]}" >/dev/null; done
names=()
for f in "${all[@]}"; do names+=("${f}_s0"); done
for s in 1 2 3 4; do for f in "${some[@]}"; do names+=("${f}_s$s"); done; done
(cd "$staged" && python3 -B "$here/charge.py" separate two repeat) >"$here/charge.log"
(cd "$work" && python3 -B "$here/charge.py" "${names[@]}") >>"$here/charge.log"
(cd "$staged" && python3 -B "$here/dependence.py" separate two repeat) >"$here/dependence.log"
(cd "$work" && python3 -B "$here/dependence.py" "${names[@]}") >>"$here/dependence.log"
(cd "$staged" && "$python" -B "$here/structure.py" separate constant field) >"$here/structure.log"
(cd "$work" && "$python" -B "$here/structure.py" "${all[@]/%/_s0}") >>"$here/structure.log"
(cd "$staged" && "$python" -B "$here/sim.py" 4000 separate) >"$here/sim.log"
(cd "$work" && "$python" -B "$here/sim.py" 4000 zero_s0 row-one_s0 row-field_s0 row-alldigits_s0 \
    column-one_s0 few-field_s0 few-extreme_s0 classzero0_s0 classzero2_s0 classzero3_s0 \
    scatter6_s0 scatter56_s0 \
    equal-one_s0 equal-extreme_s0 row-one_s1 row-one_s2 row-one_s3 row-one_s4 column-one_s1 \
    column-one_s4 classzero0_s1 classzero0_s4) >>"$here/sim.log"
echo "Rewrote charge.log, dependence.log, structure.log and sim.log."

#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
if [[ $# -gt 1 || ( $# -eq 1 && "${1:-}" != "--local" ) ]]; then
    echo "Usage: bash lowrankcost/replay.sh [--local]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/check-lean.sh"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-lowrankcost.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
(
    cd "$scratch"
    bash "$here/witness.sh" > witness.log
    diff -u "$here/witness.log" witness.log
    for step in controls signed price sparse; do
        nice -n 16 python3 -B "$here/$step.py" > "$step.log"
        diff -u "$here/$step.log" "$step.log"
        cat "$step.log"
    done
    python3 -B - "$here" <<'PY'
from pathlib import Path
import json, re, sys
p = Path(sys.argv[1])
papers = json.loads((p/'graph.json').read_text())
assert len({x['id'] for x in papers}) == 4
assert len({x['snapshot'] for x in papers}) == 1
for x in papers:
    assert x['snapshot'] in x['page_url'] and x['id'] in x['source_url']
    assert re.fullmatch('[a-f0-9]{64}', x['pdf_sha256'])
names = re.findall(r'^theorem (\w+)', (p/'LowRankCost.lean').read_text(), re.M)
out = (p/'axioms.log').read_text().splitlines()
assert len(names) == len(out) == 36
for name, line in zip(names, out):
    assert line.startswith("'AkitaLowRankCost." + name + "' ")
    if not line.endswith('does not depend on any axioms'):
        assert set(line.split('[')[-1].strip(']').split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}
print('Four paper records, 36 audited lemmas, two reconstructed rank-one histories.')
PY
)
if [[ $# -eq 0 ]]; then
    bash "$here/../fourrows/replay.sh"
fi
echo "Matched the one-block estimates and sparse witness checks."

#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
if [[ $# -gt 1 || ( $# -eq 1 && "${1:-}" != "--local" ) ]]; then
    echo "Usage: bash admissionlaw/replay.sh [--local]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/check-lean.sh"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-admissionlaw.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
(
    cd "$scratch"
    for step in checks encoding prices selection prefix adaptive; do
        python3 -B "$here/$step.py" > "$step.log"
        diff -u "$here/$step.log" "$step.log"
        cat "$step.log"
    done
    c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/direct.cpp" -o direct
    python3 -B "$here/controls.py" "$scratch/direct" > controls.json
    diff -u "$here/controls.json" controls.json
    python3 -B - "$here" <<'PY'
from pathlib import Path
import json, re, sys
p = Path(sys.argv[1])
papers = json.loads((p/'graph.json').read_text())
assert len({x['id'] for x in papers}) == 5
assert len({x['snapshot'] for x in papers}) == 1
for x in papers:
    assert x['snapshot'] in x['page_url'] and x['id'] in x['source_url']
    assert re.fullmatch('[a-f0-9]{64}', x['pdf_sha256'])
names = re.findall(r'^theorem (\w+)', (p/'AdmissionLaw.lean').read_text(), re.M)
out = (p/'axioms.log').read_text().splitlines()
assert len(names) == len(out) == 35
for name, line in zip(names, out):
    assert line.startswith("'AkitaAdmissionLaw." + name + "' ")
    if not line.endswith('does not depend on any axioms'):
        assert set(line.split('[')[-1].strip(']').split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}
print('Five paper records, 35 audited lemmas, six direct integer Gram comparisons.')
PY
)
if [[ $# -eq 0 ]]; then
    bash "$here/../sidelaw/replay.sh"
fi
echo "Matched the orbit, rejection, prefix and shared setup checks."

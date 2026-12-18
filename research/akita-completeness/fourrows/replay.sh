#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
if [[ $# -gt 1 || ( $# -eq 1 && "${1:-}" != "--local" ) ]]; then
    echo "Usage: bash fourrows/replay.sh [--local]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/check-lean.sh"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-fourrows.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
(
    cd "$scratch"
    bash "$here/layout.sh" > layout.log
    diff -u "$here/layout.log" layout.log
    for step in controls moments projection; do
        nice -n 16 python3 -B "$here/$step.py" > "$step.log"
        diff -u "$here/$step.log" "$step.log"
        cat "$step.log"
    done
    python3 -B - "$here" <<'PY'
from pathlib import Path
import json, re, sys
p = Path(sys.argv[1])
papers = json.loads((p/'graph.json').read_text())
assert len({x['id'] for x in papers}) == 2
assert len({x['snapshot'] for x in papers}) == 1
for x in papers:
    assert x['snapshot'] in x['page_url'] and x['id'] in x['source_url']
    assert re.fullmatch('[a-f0-9]{64}', x['pdf_sha256'])
names = re.findall(r'^theorem (\w+)', (p/'FourRows.lean').read_text(), re.M)
out = (p/'axioms.log').read_text().splitlines()
assert len(names) == len(out) == 32
for name, line in zip(names, out):
    assert line.startswith("'AkitaFourRows." + name + "' ")
    if not line.endswith('does not depend on any axioms'):
        assert set(line.split('[')[-1].strip(']').split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}
print('Two paper records, 32 audited lemmas, six reconstructed histories.')
PY
)
if [[ $# -eq 0 ]]; then
    bash "$here/../pairmass/replay.sh"
fi
echo "Matched the low-row covariance estimates, projection bounds and layout checks."

#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
if [[ $# -gt 1 || ( $# -eq 1 && "${1:-}" != "--local" ) ]]; then
    echo "Usage: bash historymass/replay.sh [--local]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/check-lean.sh"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-historymass.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
(
    cd "$scratch"
    c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/../columns/signs.cpp" -o signs
    nice -n 14 ./signs >signs.txt
    nice -n 14 python3 -B "$here/../slices/hits.py" >hits.log
    diff -u "$here/../slices/hits.log" hits.log
    python3 -B "$here/../reference/stage.py" >stage.log
    diff -u "$here/../reference/stage.log" stage.log
    sed '/^int main(/,$d' "$here/../reference/profiles.cpp" >profiles.hpp
    c++ -std=c++17 -O3 -Wall -Wextra -Werror -I. -I"$here/../pivots" "$here/cases.cpp" -o cases
    nice -n 14 ./cases >rebuild.log
    for step in law images columns digits checks examples joint; do
        nice -n 14 python3 -B "$here/$step.py" > "$step.log"
        diff -u "$here/$step.log" "$step.log"
        cat "$step.log"
    done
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
names = re.findall(r'^theorem (\w+)', (p/'HistoryMass.lean').read_text(), re.M)
out = (p/'axioms.log').read_text().splitlines()
assert len(names) == len(out) == 25
for name, line in zip(names, out):
    assert line.startswith("'AkitaHistoryMass." + name + "' ")
    if not line.endswith('does not depend on any axioms'):
        assert set(line.split('[')[-1].strip(']').split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}
print('Five paper records, 25 audited lemmas, three reconstructed histories.')
PY
)
if [[ $# -eq 0 ]]; then
    bash "$here/../admissionlaw/replay.sh"
fi
echo "Matched the history, digit, image and selection checks."

#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
test -f rotations.hpp
test -f first.hpp
nice -n 16 python3 -B "$here/../slices/examples.py" >examples.log
diff -u "$here/../slices/examples.log" examples.log
nice -n 16 python3 -B "$here/../exteriorlaw/inputs.py" >inputs.json
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. "$here/second.cpp" -o second
for name in separate two repeat constant alternating field; do
    nice -n 16 ./second "$name.source" "$here/../powers/fees.txt" > "$name.second"
done
for step in spectral direct marginal controls images; do
    nice -n 16 python3 -B "$here/$step.py" > "$step.log"
    diff -u "$here/$step.log" "$step.log"
    cat "$step.log"
done
python3 -B - "$here" <<'PY'
from pathlib import Path
import json, re, sys
p = Path(sys.argv[1])
papers = json.loads((p/'graph.json').read_text())
assert len({x['id'] for x in papers}) == 3
assert len({x['snapshot'] for x in papers}) == 1
for x in papers:
    assert x['snapshot'] in x['page_url'] and x['id'] in x['source_url']
    assert re.fullmatch('[a-f0-9]{64}', x['pdf_sha256'])
names = re.findall(r'^theorem (\w+)', (p/'Direct.lean').read_text(), re.M)
out = (p/'axioms.log').read_text().splitlines()
assert len(names) == len(out) == 25
for name, line in zip(names, out):
    assert line.startswith("'AkitaDirect." + name + "' ")
    if not line.endswith('does not depend on any axioms'):
        assert set(line.split('[')[-1].strip(']').split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}
print("Matched the three paper records, 25 lemma names and approved axiom sets.")
PY

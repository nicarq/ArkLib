#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-perturb.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
ref="$here/../reference"
python3 -B "$ref/stage.py" >stage.log
diff -u "$ref/stage.log" stage.log
sed '/^int main(/,$d' "$ref/profiles.cpp" >profiles.hpp
python3 -B - <<'PY'
from pathlib import Path
p=Path('model/moving/points.hpp')
s=p.read_text()
assert s.count("entries.size()==56")==1
p.write_text(s.replace("entries.size()==56","(entries.size()==56||entries.size()==8||entries.size()==1)"))
Path("scatterRankOne.root").write_text("".join(f"{i} 0 1\n" for i in (11,58,104,151,197,244,337,663)))
Path("scatterEdge.root").write_text("802 0 1\n")
PY
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. "$here/perturb.cpp" -o perturb
echo -e 'case\tbig_slots\tchanged_images\tfixed_images' >changes.tsv
for name in signed dense single left right zero constant alternating field scatter6 scatter56 scatterRankOne scatterEdge; do
    if [[ -f "$name.root" ]]; then cp "$name.root" root; fi
    nice -n 14 ./perturb "$name" all | tail -1 >wide
    nice -n 14 ./perturb "$name" project | tail -1 >narrow
    diff -u wide narrow
    cat narrow >>changes.tsv
done
python3 -B - "$here" <<'PY'
import csv,hashlib,sys
from pathlib import Path
root=Path(sys.argv[1])
with (root/"results.tsv").open() as f:
    rows={r["case"]:r for r in csv.DictReader(f,delimiter="\t")}
with open("changes.tsv") as f:
    got=list(csv.DictReader(f,delimiter="\t"))
assert len(rows)==len(got)==len({r["case"] for r in got})==13
for rec in got:
    name=rec["case"]
    assert hashlib.sha256(Path(name+".free").read_bytes()).hexdigest()==rows[name]["free_sha256"]
    assert rec["changed_images"]==rows[name]["images"]
    assert int(rec["changed_images"])+int(rec["fixed_images"])==300
PY
diff -u "$here/changes.tsv" changes.tsv
cat changes.tsv
nice -n 14 python3 -B "$here/compress.py" >project.tsv
diff -u "$here/project.tsv" project.tsv
cat project.tsv
python3 -B "$here/controls.py"

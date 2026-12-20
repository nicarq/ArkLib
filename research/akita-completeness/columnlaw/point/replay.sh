#!/bin/bash
# Reproduce the logs of columnlaw/point.
# Usage: bash replay.sh <directory staged by columnlaw/fixed/stage.sh> <new work directory>
#   PYTHON  an interpreter with numpy (toy_point.py, toy_hash.py, rate.py); default python3.
# The staged directory supplies model/, fixture, masks and points. Nothing is written to it.
set -euo pipefail
umask 077
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
py=${PYTHON:-python3}
mkdir "$2"
cd "$2"
cp -R "$1/model" .
cp "$1/fixture" "$1/masks" "$1/points" .
"$py" -B - <<'PY'
from pathlib import Path
p = Path("model/moving/points.hpp")
s = p.read_text()
old = [t for t in ("entries.size()==56", "(entries.size()==8||entries.size()==1)") if t in s]
assert len(old) == 1 and s.count(old[0]) == 1
p.write_text(s.replace(old[0], "!entries.empty()"))
Path("root").write_text("".join(f"{i} {i} 1\n" for i in range(640)))
PY
c++ -O3 -std=c++17 -I. "$here/realcells.cpp" -o realcells
./realcells 1200 20261219 >realcells.out
python3 -B "$here/realstats.py" realcells.out >realstats.log
"$py" -B "$here/toy_point.py" >toy_point.log
"$py" -B "$here/toy_hash.py" >toy_hash.log
"$py" -B "$here/rate.py" >rate.log
for f in realstats toy_point toy_hash rate; do diff -u "$here/$f.log" "$f.log"; done
echo "replayed"

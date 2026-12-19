#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-one-cell.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
nice -n 16 python3 -B "$root/reference/stage.py" > stage.log
diff -u "$root/reference/stage.log" stage.log
python3 -B "$here/sparse.py" fixture
c++ -std=c++17 -Wall -Wextra -Werror -O3 -I. "$here/witness.cpp" -o witness
for j in 9 2559; do
    cp "root.$j" root
    nice -n 16 ./witness
done

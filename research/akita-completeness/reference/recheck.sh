#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
archive=$(cd "$here/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-recheck.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
compile_case() {
    c++ -O3 -std=c++17 -Wall -Wextra -Werror "$1" -o "$2"
}
compile_case "$archive/aligned/squares.cpp" squares
nice -n 15 ./squares >tails
python3 -B "$here/model.py"
compile_case model/aligned/check.cpp check
nice -n 15 python3 -B "$here/recheck.py" >recheck.tsv
diff -u "$here/recheck.tsv" recheck.tsv
cat recheck.tsv
compile_case model/consecutive/dump.cpp dump
compile_case model/aligned/low.cpp low
mkdir reference
./dump fixture reference >/dev/null
./low >lifts.log
nice -n 15 python3 -B model/aligned/independent.py 1 5 6 >>lifts.log
diff -u "$here/rechecked-lifts.log" lifts.log
grep "Matched all earlier observations" lifts.log

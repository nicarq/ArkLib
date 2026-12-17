#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
archive=$(cd "$here/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-signed.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$archive/aligned/squares.cpp" -o squares
./squares > tails
python3 -B "$here/probe.py" > signed.json
diff -u "$here/signed.json" signed.json
diff -u "$here/signed.log" signed.log
gzip -dc "$here/signed.json.gz" | cmp - score.json
python3 -B "$here/checks.py" --signed tails > signed.tsv
diff -u "$here/signed.tsv" signed.tsv
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$archive/consecutive/dump.cpp" -o dump
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$archive/aligned/low.cpp" -o low
mkdir reference
./dump fixture reference >/dev/null
./low > signed-lifts.log
python3 -B "$archive/aligned/independent.py" 1 5 6 >>signed-lifts.log
diff -u "$here/signed-lifts.log" signed-lifts.log
grep 'Matched all earlier observations' signed-lifts.log
echo 'Matched the mixed-sign input, scores, fixed classes and all three lift checks.'

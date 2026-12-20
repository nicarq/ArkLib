#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-threepair.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
"${CXX:-c++}" -std=c++17 -Wall -Wextra -Werror -O3 threepair.cpp -o "$work/threepair"
nice -n 15 "$work/threepair" > "$work/threepair.log"
diff -u threepair.log "$work/threepair.log"
nice -n 15 "${PYTHON:-python3}" -B verify_threepair.py > "$work/verify_threepair.log"
diff -u verify_threepair.log "$work/verify_threepair.log"
echo 'Matched both three-pair counts'

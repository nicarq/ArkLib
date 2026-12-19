#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-ternary.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
nice -n 16 python3 -B "$root/reference/stage.py" > stage.log
diff -u "$root/reference/stage.log" stage.log
python3 -B "$here/ternary.py" fixture
sed -n '/^namespace Field/,$p' "$root/law/field.hpp" |
    sed 's/Field/Large/g;s/128/2048/g;s/64/1024/g;s/__uint2048_t/__uint128_t/g' >large.hpp
c++ -std=c++17 -Wall -Wextra -Werror -O3 -I. "$here/native.cpp" -o native
nice -n 16 ./native
: >root
nice -n 16 ./native

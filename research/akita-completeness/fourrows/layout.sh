#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-fourslots.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
sed '/^int main(/,$d' "$root/reference/profiles.cpp" > profiles.hpp
sed -n '/^namespace Field/,$p' "$root/law/field.hpp" |
    sed 's/Field/Large/g;s/128/2048/g;s/64/1024/g;s/__uint2048_t/__uint128_t/g' >large.hpp
stage() {
    nice -n 16 python3 -B "$root/reference/stage.py" >stage.log
    diff -u "$root/reference/stage.log" stage.log
}
stage
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. "$here/layout.cpp" -o layout
nice -n 16 ./layout periodic
for name in separate two repeat; do
    mkdir "$name"
    (
        cd "$name"
        stage
        python3 -B "$root/response/fixture.py" "$name"
        cp ../profiles.hpp .
        c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. -I.. "$here/layout.cpp" -o layout
        nice -n 16 ./layout "$name"
    )
done

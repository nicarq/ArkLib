#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
root="$here/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-unseen.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for file in paths rates; do
    nice -n 14 python3 -B "$here/$file.py" >"$file.log"
    diff -u "$here/$file.log" "$file.log"
    cat "$file.log"
done
nice -n 14 python3 -B "$here/bands.py" >bands.log
for name in periodic two repeat; do
    mkdir "$name"
    (
        cd "$name"
        python3 -B "$root/reference/stage.py" >stage.log
        diff -u "$root/reference/stage.log" stage.log
        sed '/^int main(/,$d' "$root/reference/profiles.cpp" >profiles.hpp
        if [[ "$name" != periodic ]]; then
            python3 -B "$root/response/fixture.py" "$name" >>../bands.log
        fi
        c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. -I"$root/pivots" "$here/physical.cpp" -o check
        if [[ "$name" == periodic ]]; then
            nice -n 14 ./check >../physical.log
        else
            nice -n 14 ./check "$name" >>../bands.log
        fi
    )
done
for file in physical bands; do
    diff -u "$here/$file.log" "$file.log"
    cat "$file.log"
done
echo "Matched five reconstructed witnesses and both rank obstructions."

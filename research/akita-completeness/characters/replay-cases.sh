#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-characters-cases.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
root="$here/.."
bash "$here/rank_setup.sh" >rank56.log
diff -u "$here/rank56.log" rank56.log
cat rank56.log
flags=(-O3 -std=c++17 -Wall -Wextra -Werror -I.)
python3 -B "$root/reference/stage.py" >stage.log
diff -u "$root/reference/stage.log" stage.log
sed '/^int main(/,$d' "$root/reference/profiles.cpp" >profiles.hpp
c++ "${flags[@]}" -I"$root/pivots" -I"$root/excess" "$root/score/repeated.cpp" -o repeated
nice -n 14 ./repeated
for name in separate two repeat constant alternating field; do
    case "$name" in
        separate|two|repeat)
            mkdir "$name"
            (
                cd "$name"
                python3 -B "$root/reference/stage.py" >stage.log
                diff -u "$root/reference/stage.log" stage.log
                python3 -B "$root/response/fixture.py" "$name"
                c++ "${flags[@]}" -I.. -I"$root/excess" "$root/score/prefix.cpp" -o prefix
                nice -n 14 ./prefix "../$name"
            )
            ;;
    esac
    nice -n 14 ./basis "$name.source" >"$name.basis"
    nice -n 14 ./rotations "$name" raw >"$name.bounds"
    nice -n 14 ./traces "$name" >"$name.trace"
    nice -n 14 ./phase "$name" "$root/powers/fees.txt" >"$name.harm"
    echo "Rebuilt $name."
done
nice -n 14 python3 -B "$here/source_cases.py" >source_cases.log
diff -u "$here/source_cases.log" source_cases.log
cat source_cases.log
echo "Matched seven prefix tests without reading low moment estimates."

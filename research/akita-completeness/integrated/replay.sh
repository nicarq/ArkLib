#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
cache=${AKITA_SOURCE_CACHE:-"$here/../aligned/tmp/papers"}
packages=${MATHLIB_PACKAGES:-"$here/../../../.lake/packages"}
if [[ ! -d "$packages" && -z "${MATHLIB_PACKAGES:-}" ]]; then
    packages="$here/../../arklib-handoff/ArkLib/.lake/packages"
fi
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
fetch=
full=false
for option in "$@"; do
    case "$option" in
        --fetch) fetch=--fetch ;;
        --full) full=true ;;
        *) echo 'Usage: bash replay.sh [--fetch] [--full]' >&2; exit 2 ;;
    esac
done
test -f "$packages/mathlib/.lake/build/lib/lean/Mathlib.olean" || {
    echo 'Set MATHLIB_PACKAGES to the compiled Lake packages directory.' >&2
    exit 1
}
packages=$(cd "$packages" && pwd)
"$lean" --version | grep -F 'version 4.36.0,'
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-integrated.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B "$here/stage.py" "$work" "$cache" ${fetch:+"$fetch"}
cp "$here"/*.lean "$work/"
cd "$work"
export LEAN_PATH="$PWD:$packages/mathlib/.lake/build/lib/lean"
for path in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$path"
done
bash "$here/build.sh" "$lean" > build.log || { cat build.log; exit 1; }
python3 -B "$here/audit.py" > Audit.lean
nice -n 13 "$lean" -j2 -DwarningAsError=true Audit.lean > axioms.log || { cat axioms.log; exit 1; }
python3 -B "$here/audit.py" axioms.log
compile_local(){
    c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/../aligned/$1.cpp" -o "$1"
}
compile_local squares
./squares > tails
python3 -B "$here/prices.py" tails > prices.jsonl
diff -u "$here/prices.jsonl" prices.jsonl
python3 -B "$here/envelope.py" tails > limits.json
diff -u "$here/limits.json" limits.json
python3 -B "$here/tests.py" tails -v
if [[ "$full" == true ]]; then
    compile_local check
    python3 -B "$here/regenerate.py" regenerated > regenerated.log
    diff -u "$here/regenerated.log" regenerated.log
    python3 -B "$here/holdout.py" > holdout.json
    diff -u "$here/holdout.json" holdout.json
    diff -u "$here/holdout.log" solver.log
    echo 'Recomputed all six scores and matched the frozen input and output hashes.'
fi
echo 'Checked both tilts, the two-moment bound and the joint estimates.'

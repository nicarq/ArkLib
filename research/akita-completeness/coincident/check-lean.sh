#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
packages=${MATHLIB_PACKAGES:-"$here/../../../.lake/packages"}
if [[ ! -d "$packages" && -z "${MATHLIB_PACKAGES:-}" ]]; then
    packages="$here/../../arklib-handoff/ArkLib/.lake/packages"
fi
packages=$(cd "$packages" && pwd)
test -f "$packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-coincident-lean.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
export LEAN_PATH="$PWD:$packages/mathlib/.lake/build/lib/lean"
for path in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$path"
done
cp "$here"/*.lean .
cp "$here"/../frequency/Frequency.lean "$here"/../retained/RowSpace.lean .
cp "$here"/../fifteen/Suffix.lean .
for src in RowSpace Frequency Suffix Advice Concentration Audit; do
    nice -n 14 "$lean" -j2 -DwarningAsError=true -o "$src.olean" "$src.lean" >"$src.out" || {
        cat "$src.out"
        exit 1
    }
done
diff -u "$here/axioms.log" Audit.out
echo "Matched the overlapping readout axiom lists."

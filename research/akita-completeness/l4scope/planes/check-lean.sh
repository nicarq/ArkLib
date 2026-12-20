#!/bin/bash
# Compile Charge.lean and compare the axiom list. Needs Lean 4.36.0 and a built
# Mathlib; set MATHLIB_PACKAGES to its .lake/packages directory.
set -euo pipefail
umask 077
ulimit -c 0
here=$(cd "$(dirname "$0")" && pwd)
packages=${MATHLIB_PACKAGES:-"$here/../../../../.lake/packages"}
packages=$(cd "$packages" && pwd)
test -f "$packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-l4-planes-lean.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
export LEAN_PATH="$PWD:$packages/mathlib/.lake/build/lib/lean"
for path in "$packages"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$path"; done
cp "$here"/Charge.lean "$here"/Audit.lean .
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom)([^[:alnum:]_]|$)' Charge.lean; then
    echo "Charge.lean contains sorry, admit or axiom."
    exit 1
fi
nice -n 14 "$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o Charge.olean Charge.lean
nice -n 14 "$lean" -j2 -DautoImplicit=false -DwarningAsError=true Audit.lean >Audit.out
if [[ "${1:-}" == "--write" ]]; then cp Audit.out "$here/axioms.log"; fi
diff -u "$here/axioms.log" Audit.out
echo "Matched the L4 charge axiom list."

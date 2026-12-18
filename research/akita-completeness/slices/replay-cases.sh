#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-slices-cases.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
root="$here/.."
bash "$here/reconstruct.sh"
nice -n 14 python3 -B "$here/examples.py" >examples.log
diff -u "$here/examples.log" examples.log
cat examples.log
echo "Matched six source reconstructions and the parity checks."

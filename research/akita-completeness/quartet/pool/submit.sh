#!/bin/bash
set -euo pipefail
umask 077
if [[ "$#" -ne 2 ]]; then
    echo 'REJECT expected a Lean filename and a one-line result with a theorem name' >&2
    exit 2
fi
here=$(cd "$(dirname "$0")/.." && pwd)
exec "${PYTHON:-python3}" -B - "$here" "$@" <<'PY'
import sys
sys.path.insert(0, sys.argv.pop(1))
import judge
judge.main(submit=True)
PY

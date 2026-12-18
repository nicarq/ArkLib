#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/check-lean.sh"
python3 -B - "$here" <<'PY'
import difflib
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(sys.argv[1])
with TemporaryDirectory(prefix="akita-maskrank-") as work:
    for name in ("count", "controls", "history"):
        cmd = ["bash", str(here/"history.sh")] if name=="history" else [sys.executable, "-B", str(here/(name+".py"))]
        expected = (here/(name+".log")).read_text()
        actual = subprocess.run(cmd, check=True, text=True, cwd=work, stdout=subprocess.PIPE).stdout
        if expected!=actual:
            sys.exit("".join(difflib.unified_diff(expected.splitlines(True), actual.splitlines(True))))
        print(actual, end="")
    print((Path(work)/"affine.log").read_text(), end="")
PY
bash "$here/../partialrank/replay.sh"
echo "Matched the two mask counts, fixed roots and inherited L3 estimates."

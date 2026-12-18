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
with TemporaryDirectory(prefix="akita-earlyspan-") as work:
    subprocess.run(["c++","-std=c++17","-O3","-Wall","-Wextra","-Werror",here.parent/"columns/signs.cpp",
                    "-o","signs"],cwd=work,check=True)
    with Path(work,"signs.txt").open("w") as signs:
        subprocess.run(["./signs"],cwd=work,check=True,stdout=signs)
    hits=subprocess.run([sys.executable,"-B",here.parent/"slices/hits.py"],cwd=work,check=True,
                        stdout=subprocess.PIPE).stdout
    if hits!=(here.parent/"slices/hits.log").read_bytes():
        sys.exit("The scalar table differs from the recorded version.")
    for name in ("family", "rankcost", "prices", "direct", "history"):
        cmd = ["bash", str(here/"history.sh")] if name=="history" else [sys.executable, "-B", str(here/(name+".py"))]
        expected = (here/(name+".log")).read_text()
        actual = subprocess.run(cmd, check=True, text=True, cwd=work, stdout=subprocess.PIPE).stdout
        if expected!=actual:
            sys.exit("".join(difflib.unified_diff(expected.splitlines(True), actual.splitlines(True))))
        print(actual, end="")
PY
bash "$here/../freerows/replay.sh"
echo "Matched the early ranks, top-digit counts, L3 prices and paired-mask examples."

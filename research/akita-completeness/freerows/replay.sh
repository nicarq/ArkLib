#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/check-lean.sh"
python3 -B - "$here" <<'PY'
from pathlib import Path
import difflib
import subprocess
import sys
from tempfile import TemporaryDirectory

here=Path(sys.argv[1])
with TemporaryDirectory(prefix="akita-freerows-") as work:
    def run(command):
        return subprocess.run(command,cwd=work,check=True,text=True,stdout=subprocess.PIPE).stdout

    def match(path,actual):
        expected=path.read_text()
        if expected!=actual:
            sys.exit("".join(difflib.unified_diff(expected.splitlines(True),actual.splitlines(True))))
        print(actual,end="",flush=True)

    run(["c++","-std=c++17","-O3","-Wall","-Wextra","-Werror",here.parent/"columns/signs.cpp","-o","signs"])
    Path(work,"signs.txt").write_text(run(["./signs"]))
    match(here.parent/"slices/hits.log",run([sys.executable,"-B",here.parent/"slices/hits.py"]))
    for name in ("slots","locality","bounds","pricesliced","controls","history"):
        cmd=["bash",here/"history.sh"] if name=="history" else [sys.executable,"-B",here/(name+".py")]
        match(here/(name+".log"),run(cmd))
PY
bash "$here/../zerorows/replay.sh"
echo "Matched the projections, placement tests, pooled masks and weighted windows."

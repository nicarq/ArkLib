import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

from imagecase import check_second
from reach import l2_rows
from spectralbase import base

assert __debug__

with tempfile.TemporaryDirectory() as folder:
    raw = Path(folder) / "prefix.i8"
    raw_data = l2_rows()
    raw.write_bytes(raw_data)
    values = list(
        map(int, subprocess.check_output([sys.argv[1], raw], text=True).split())
    )

assert len(values) == 32768 and min(values) == 0
hs = [values[i + 256 : i + 512] for i in range(0, len(values), 512)]
op = {z: [0] * 8 for z in range(12, 30)}
score = base([0] * 5904, op, hs)
print("B", score, float(score))
assert score == Fraction(391977513359375, 10**16)
check_second(raw_data, op, hs)

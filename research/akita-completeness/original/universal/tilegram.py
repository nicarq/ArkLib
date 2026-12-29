import json
import re
import subprocess
import sys
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

from open8 import GROUP
from rawface import ROWS
from rawsix import C as RAW
from replayspectral import run

assert __debug__


def verify():
    code = Path(__file__).with_suffix(".cpp").read_text()
    table = re.findall(
        r"\{(\d+),\s*(\d+)\}", code.split("I charge(")[1].split("struct Gram")[0]
    )
    assert len(table) == len(set(table)) == 17
    for x, y in table:
        s, b = Q(int(x), 10000), Q(int(y), 10000)
        assert 0 < s < 1 and b >= 0
        assert (1 - s) * sum((s + b) ** i / factorial(i) for i in range(36)) >= 1
    assert sum(Q(694, 1000) ** i / factorial(i) for i in range(16)) > 2
    assert 322 * 694 < 224000
    assert 64 * 255 < 2**14
    assert 60 * 2048**2 < 2**28
    assert 32 * (60 * 2048**2) ** 2 < 2**63
    assert 30 * 2 * (2048 * 65536) ** 2 < 2**63
    assert 60 * 16 < 32**2
    assert {127 - k for k in range(128) if k % 32 < 16} == {
        k for k in range(128) if k % 32 >= 16
    }
    assert all((3 * (171 * (j - 2) % 512) + 2) % 512 == j for j in range(512))
    print("tilts", len(table), "subsets", 64 * 255)


def replay(roots, exe, opexe, output, folders):
    paths = sorted(
        p.resolve()
        for d in folders
        for p in d.glob("*/L2_n0_input.i8")
        if (p.parent / "L3_n0_input.i8").is_file()
    )
    assert paths
    table = roots.read_text().split("#[")[1].split("]")[0]
    r = list(map(int, table.strip().strip(",").split(",")))
    assert len(r) == 256
    data = " ".join(str((x + 2**31) // 2**32) for x in r)
    v = subprocess.check_output([exe, *paths], input=data, text=True).splitlines()
    rows = subprocess.check_output([opexe, *paths], text=True).splitlines()
    totals = []
    with output.open("x") as file:
        for p, line, flags in zip(paths, v, rows, strict=True):
            t = list(map(int, line.split()))
            assert len(t) == 32768 and min(t) == 0
            q = [t[i : i + 256] for i in range(0, len(t), 512)]
            h = [t[i + 256 : i + 512] for i in range(0, len(t), 512)]
            assert all(z[0] == 0 for z in q + h)
            s, name = flags.split(" ", 1)
            assert str(p) == name and len(s) == 30 and set(s) <= set("012")
            e = run(p.parent)
            op = {r: RAW for r in ROWS}
            op.update(
                {
                    i: GROUP if f == "1" else [0] * 8
                    for i, f in enumerate(s)
                    if f in "12"
                }
            )
            totals.append(sum(z[-1] for z in h))
            print(json.dumps([str(p), e, op, q, h], separators=(",", ":")), file=file)
    print("records", len(totals), "max mean", max(totals) / 512)


if __name__ == "__main__":
    verify()
    if len(sys.argv) > 1:
        replay(*(Path(s).resolve() for s in sys.argv[1:5]), map(Path, sys.argv[5:]))

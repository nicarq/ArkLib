import subprocess
import sys
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path

from lowcharge import CAPS, GROUP, ROWS, diagnostic, run, score, threshold, zero_fee

assert __debug__
C = (60, 100, 95, 17)


def verify():
    p = Q(123, 500)
    v = Q(266, 1000)
    a, b, c = [(v / 2) ** n / factorial(n) - p / factorial(2 * n) for n in (1, 2, 3)]
    assert a > 0 and c > 0 and b * b < 4 * a * c and 7 * v > 1
    assert sum(Q(189725, 100000) ** n / factorial(n) for n in range(16)) > Q(20, 3)
    assert Q(189725, 100000) - Q(85, 100) - Q(85, 100) ** 2 / 2 == Q(686, 1000)
    assert 304 * Q(694, 1000) < 211
    assert Q(512, 2**16) + 2 * 9 * Q(101, 100) ** 2 / 2**12 + Q(1, 2**180) < Q(1, 80)
    assert 2 * Q(1, 2**10) < Q(4, 1000)
    assert 60 * (2048 * 65536) ** 2 < 2**63
    for lo, hi, i, j in [
        ((6, 4), (8, 6), 30, 32),
        ((4, 4), (4, 4), 28, 28),
        ((2, 2), (2, 2), 20, 20),
        ((12,), (12,), 20, 22),
    ]:
        u = threshold(C, 128, lo, hi, i)
        w = threshold(C, 64, lo, hi, j)
        if lo == (6, 4):
            assert (u, w) == (1043, 1569)
        print(lo, hi, u, w, float(Q(7 * u + w, 40000)), flush=True)


def evaluate(e, op, caps, dense):
    fee = Q(7 * 1043 + 1569, 40000) if dense else zero_fee(C)
    ceilings = []
    mixed = []
    for i, (q, h) in enumerate(caps):
        middle = e[3 * i + 1] + e[3 * i + 1537]
        v = min(h, (1 + isqrt(q) + 16 * (1 + isqrt(middle)) + 170) ** 2 // 65536)
        assert 0 <= v <= h <= 28672
        assert e[3 * i + 2] + e[3 * i + 1538] <= v
        ceilings.append(h)
        mixed.append(v)
    assert len(ceilings) == 512
    e = e.copy()
    e[0:3072:3] = [0] * 1024
    e[1538:3072:3] = [0] * 512

    def test(x):
        e[2:1536:3] = x
        return score(e, op, C) + fee

    return (
        test(ceilings),
        test(mixed),
        max(ceilings),
        Q(sum(ceilings), 512),
        Q(sum(mixed), 512),
    )


def replay(roots, high, opexe, folders):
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
    heights = subprocess.check_output(
        [high, *paths], input=data, text=True
    ).splitlines()
    caps = subprocess.check_output([opexe, *paths], text=True).splitlines()
    out = []
    for p, line, op in zip(paths, heights, caps, strict=True):
        s, path = op.split(" ", 1)
        assert str(p) == path and len(s) == 30 and set(s) <= set("012")
        e = run(p.parent)
        openings = {r: CAPS for r in ROWS}
        openings.update(
            {i: GROUP if f == "1" else [0] * 8 for i, f in enumerate(s) if f in "12"}
        )
        v = list(map(int, line.split()))
        out.append(
            evaluate(e, openings, zip(v[::2], v[1::2], strict=True), diagnostic(p))
        )
    assert all(y <= x <= Q(39, 40) for x, y, *_ in out)
    print(
        "records",
        len(out),
        "maxima",
        *[float(max(col)) for col in zip(*out, strict=True)],
    )


if __name__ == "__main__":
    if len(sys.argv) == 1:
        verify()
    else:
        replay(*(Path(p).resolve() for p in sys.argv[1:4]), map(Path, sys.argv[4:]))

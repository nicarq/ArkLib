import subprocess
import sys
from fractions import Fraction as Q
from functools import cache
from math import factorial, isqrt
from pathlib import Path

import vectorprice as v
from lowcharge import (
    CAPS,
    FIXED,
    GROUP,
    MAX_PLANE,
    ROWS,
    UNIT,
    A,
    B,
    adjusted,
    diagnostic,
    region,
    run,
    setup,
    tile,
    tilts,
    unconditional,
    zero_fee,
)
from rawface import eta, q
from sharpone import C
from spectralbill import up
from tier174 import group

assert __debug__


def groups(n):
    return {0: (), 90: tuple(range(7)), 102: (*range(7), 10, 11)}[n]


def primary(n):
    return {i for i in FIXED if group(i) in groups(n)}


def fee(n):
    return 154 * sum(Q(1, tilts()[z]) for z in groups(n))


@cache
def leg(a, n, zone, k, y):
    price = adjusted(a, setup(zone)[1] if n else unconditional)
    return v.chain((b, price(k, y + d)) for b, d in v.cap(1, 0)[1])


def vector(a, n, z, k, base):
    b, _ = v.cap(1, 0)
    y, h = v.parts(leg(a, n, region(z), k, up(x, 50)) for x in base)
    for dy, dx in h:
        if b <= dx:
            return y + up(dy * b, dx)
        y += dy
        b -= dx
    return y


def revised(e, op, a, n):
    omitted = primary(n)
    total = 0
    for z in range(64):
        g = set(range((z - 30) % 64, 300, 64))
        k = len(g & omitted)
        base = [
            sum(e[i] for i in range(j, 3072, 512) if i % 3 != 0)
            + 224 * (80 <= j < 272)
            + MAX_PLANE * (j < 240 and z not in op)
            + sum(e[3312 + 8 * i + j % 8] for i in g - omitted)
            for j in range(8 * z, 8 * z + 8)
        ]
        price = setup(region(z))[1] if n else unconditional
        charge = tile(adjusted(a, price), k, base, [op[z]] if z in op else [])
        if z in op and op[z] == GROUP:
            charge = min(charge, vector(a, n, z, k, base))
        total += charge
    return (Q(total, UNIT) + fee(n)) / 512


def mixed(e, caps):
    h = []
    for i, (s, d) in enumerate(caps):
        m = e[3 * i + 1] + e[3 * i + 1537]
        h.append(
            min(
                d,
                (isqrt(65536 * s) + 1 + 16 * (isqrt(65536 * m) + 1) + 43348) ** 2
                // 2**32,
            )
        )
    return h


def verify():
    assert 43348**2 >= 448 * 2048**2
    assert [len(primary(n)) for n in (0, 90, 102)] == [0, 90, 102]
    assert primary(102) - primary(90) == {
        10 * r + b for r in (26, 27) for b in range(4, 10)
    }
    assert Q(512, 2**16) + 2 * 9 * Q(101, 100) ** 2 / 2**12 + Q(1, 2**180) < Q(1, 80)
    openings = 120 * (Q(65**2, q**8) + Q(2 * 256 * factorial(8), 2**178) * eta**32)
    assert openings * 2**136 + Q(1, 1024) < Q(4, 1000)
    assert Q(59, 2**149) + Q(2, 2**319) + Q(3003, 1000) * (
        Q(1200, 2**160) + Q(1, 2**151) + Q(2, 2**154)
    ) + Q(1, 2**148) < Q(1, 2**143)
    assert v.cut(32, 178)[0] == 755
    b, span = v.cap(1, 0)
    assert b == 4 * 2 * 755 * 1000
    for x, y in span:
        assert x <= b and y <= up(GROUP[0], 50)
    e = [(733 * i + 129) % 8000 for i in range(5904)]
    op = {i: GROUP for i in range(30)}
    for n in (0, 90, 102):
        a = B if n else C
        target = revised(e, op, a, n)
        alt = e.copy()
        alt[0:3072:3] = [0] * 1024
        alt[3072:3312] = [0] * 240
        for i in primary(n):
            alt[3312 + 8 * i : 3320 + 8 * i] = [0] * 8
        assert target == revised(alt, op, a, n)
    print(
        "opening",
        float(openings * 2**136),
        "fees",
        *[float(fee(n) / 512) for n in (90, 102)],
    )


def evaluate(e, op, caps, dense):
    caps = list(caps)
    h = [d for s, d in caps]
    m = mixed(e, caps)
    assert len(m) == 512
    assert all(e[3 * i + 2] + e[3 * i + 1538] <= v <= h[i] for i, v in enumerate(m))
    e = e.copy()
    e[1538:3072:3] = [0] * 512
    e[2:1536:3] = h
    fees = [
        Q(7 * u + w, 40000) if dense else zero_fee(a)
        for u, w, a in [(1043, 1569, C), (1416, 1880, A), (1264, 1889, B)]
    ]
    early = revised(e, op, C, 0) + fees[0]
    e[2:1536:3] = m
    return [
        early,
        revised(e, op, C, 0) + fees[0],
        revised(e, op, A, 0) + fees[1],
        revised(e, op, B, 90) + fees[2],
        revised(e, op, B, 102) + fees[2],
    ]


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
    for name, col in zip(
        ["J", "J+M", "4+4", "90", "102"], zip(*out, strict=True), strict=True
    ):
        print(name, float(max(col)), sum(y <= Q(39, 40) for y in col), len(col))
        assert max(col) <= Q(39, 40)


if __name__ == "__main__":
    verify()
    if len(sys.argv) > 1:
        replay(*(Path(p).resolve() for p in sys.argv[1:4]), map(Path, sys.argv[4:]))

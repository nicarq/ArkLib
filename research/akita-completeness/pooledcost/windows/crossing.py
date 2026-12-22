import json
import os
from fractions import Fraction as F
from pathlib import Path

from tailfree import ceil, curve, quote, t

C, P, band = json.loads(Path(os.environ["TARIFF"]).read_text())
rates = [
    tuple(map(int, l.split()))
    for l in (Path(os.environ["SRC"]) / "fourword/residual/certificate.log")
    .read_text()
    .splitlines()[2:]
]
assert t.S == 512 * 10**9
weights = [band.count(i) * (5 - (i == 1)) * P[i][-1] for i in range(4)]
assert weights == [t.N[i] * t.M[i] * t.P[i][-1] for i in range(4)]
fees = [
    F(max(max(r[3:]) for r in rates if r[0] == i and r[2] == 1600), 10**6)
    for i in range(4)
]
assert fees == [F(u, 10**6) for u in (42622, 40921, 0, 0)]
a, b = F(3, 5), F(37, 25000)


def cross(segments):
    left, used = F(0), F(0)
    for slope, length in sorted(segments, reverse=True):
        d = (t.S - left - (a + b) * used) / (a + b + slope)
        if d <= length:
            y = left + d * slope
            assert (
                t.S - (a + b) * (used + d) == y
                and 0 < used + d < (t.S - quote.G / 100) / a
            )
            ppb = (
                10**9
                * 5
                * F(200, 199)
                / quote.G
                * (y + t.S * (F(204, 10**12) + F(1, 2**256)))
            )
            return ceil(ppb)
        used += length
        left += slope * length
    raise AssertionError


for m, expected in [(4, 2319884968), (5, 1615609099)]:
    knots = curve(m, True, 1)
    assert sum(a for _, a in knots) == 1
    for separate in (False, True):
        bill = cross(
            [
                (
                    (fees[i] if separate else fees[0])
                    + b * max(0, (F(z) / 1600) ** 4 - 1),
                    a * weights[i],
                )
                for z, a in knots
                for i in range(4)
            ]
        )
        if not separate:
            assert bill == expected
        print("side length", m, "fees by band", separate, bill)

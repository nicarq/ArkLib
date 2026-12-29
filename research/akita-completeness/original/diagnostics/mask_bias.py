from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

import affine_profile as profile
import dense
import shift_budget as direct
from mask_moment import _DENSITY
from polynomial import Q
from shared import _read

assert __debug__


def _ten(modulus, x):
    weights = Counter()
    for n in range(11):
        for a in range(n + 1):
            weights[(2 * a - n) % modulus] += comb(10, n) * comb(n, a) * x**n
    assert sum(weights.values()) == (1 + 2 * x) ** 10
    u, v = weights[0], weights[modulus // 2]
    return u**32 * (u * u + v * v) ** 48 / (x**310 * 2**1290)


def _bias():
    odd = _ten(16, F(197, 1000))
    even = _ten(8, F(195, 1000))
    union = 2**17 * 10**10 * _DENSITY * (4 * odd + 2 * even) + F(1, 2**320)
    assert union < F(1, 2**160)
    assert F(24) + F(64 - 24, 10) == 28
    print("conditional low mean cap 28, prior exception below 2^-160", flush=True)


def _square(v):
    return ((v + 8) % 16 - 8) ** 2


def _weight(i):
    return 1 if i % 4 == 0 else 2


@cache
def _interval(start, n, k, a, shift):
    total = 0
    count = comb(n, k) * comb(k, a)
    for h in range(1, n + 1):
        ways = 0
        for t in range(max(0, k + h - n), min(k, h) + 1):
            positions = comb(h, t) * comb(n - h, k - t)
            for b in range(max(0, t + a - k), min(t, a) + 1):
                size = positions * comb(t, b) * comb(k - t, a - b)
                ways += size
                total += size * _weight(start + h - 1) * _square(shift - 2 * b + t)
        assert ways == count
    return total, count


def _small():
    checks = 0
    for shift in range(16):
        sums = Counter()
        counts = Counter()
        for row in product((-1, 0, 1), repeat=5):
            index = (5 - row.count(0), row.count(1))
            counts[index] += 1
            sums[index] += sum(
                _weight(i + 3) * _square(shift - sum(row[: i + 1])) for i in range(5)
            )
        for (k, a), count in counts.items():
            assert _interval(3, 5, k, a, shift) == (sums[k, a], count)
            checks += 1
    assert checks == 336


def _mask_mass():
    assert comb(126, 31) < 2**98
    count = 0
    extra = 0
    for k, j in product(range(2, 13), repeat=2):
        mid = 31 - k - j
        for a, c, total in product(range(k + 1), range(j + 1), range(9, 24, 2)):
            b = (31 + total) // 2 - a - c
            if not 0 <= b <= mid:
                continue
            shift = (total + 1) // 2
            u, nu = _interval(0, 30, k, a, shift)
            v, nv = _interval(30, 66, mid, b, shift - 2 * a + k)
            w, nw = _interval(96, 30, j, c, shift - total + 2 * c - j)
            value = u * nv * nw + v * nu * nw + w * nu * nv
            value += nu * nv * nw * 4 * _square(shift - total)
            extra += max(0, value - 5200 * nu * nv * nw)
            count += 1
    assert count == 30952
    return F(extra, (14336 - 5200) * 2**129)


def _charges(prefix):
    assert len(prefix) == 30 * 1024 * 128
    clean = []
    for j in range(1024):
        cells = [
            prefix[start : start + 128]
            for start in range(128 * j, len(prefix), 128 * 1024)
        ]
        clean.append(
            all(
                all(x == (-8 if r == 25 else 0) for x in cell)
                for r, cell in enumerate(cells)
            )
        )
    assert sum(clean) == 601
    groups = Counter()
    for j in range(512):
        value = sum(
            charge
            for plane, charge in enumerate([14336, 5200])
            for offset in (0, 512)
            if clean[171 * (j - plane) % 512 + offset]
        )
        groups[5 - int(80 <= j < 240), j >= 80, (value + 49) // 50] += 1
    bound, _ = profile._bound(0, 1, False, 1, groups)
    assert bound >= direct.BAND
    expectation = 0
    variance = 0
    for (n, small, h), count in groups.items():
        table = direct._prices(small)
        avg = 4816 * n
        index = h + avg // 50
        slope = (table[index + 4] - table[index - 4]) // 400
        intercept = min(y - 50 * i * slope for i, y in enumerate(table))
        assert slope >= 0 and h + (14336 * n + 49) // 50 < len(table)
        expectation += count * (slope * (50 * h - 49 + avg) + intercept)
        variance += count * slope**2 * n * 416 * 1513 // 4
    assert expectation > direct.BAND
    miss = F(2**32, Q) ** 38400 * F(variance, (expectation - direct.BAND) ** 2)
    assert miss < F(2, 25)
    print(
        "clean inputs",
        sum(clean),
        "A lower",
        bound,
        "direct line mean",
        expectation,
        flush=True,
    )
    return miss


def _dense(work):
    dense.run(work, 0, 0)
    miss = _charges(_read(work / "prefix.i8", "b"))
    mass = _mask_mass()
    assert mass * (1 - miss) > F(1, 2**11)
    print("joint saturation above 2^-11 before coverage on the dense slice")


if __name__ == "__main__":
    _small()
    _bias()
    with TemporaryDirectory() as folder:
        _dense(Path(folder))

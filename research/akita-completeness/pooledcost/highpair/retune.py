import itertools
import json
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from pathlib import Path

from opening import BANDS, EPS, LIMIT, STEP, L, M, intervals, powers
from thresholds import floor_root, slope

STEP_COUNT = 64
EXPONENTS = 24
DELTA = F(1, 2**EXPONENTS)
SHIFTS = range(0, 4001, 1000)


def requests():
    for i in reversed(range(EXPONENTS)):
        for j in range(STEP_COUNT, 2 * STEP_COUNT):
            yield F(j, STEP_COUNT << (i + 1)), F(j + 1, STEP_COUNT << (i + 1))


def support(payments, radius, shift):
    xs = [max(0, x + 1 - STEP - shift) ** 4 for x in range(0, LIMIT + 1, STEP)]
    rate = slope(payments, xs, 512 * L * radius)
    v, w = rate.numerator, rate.denominator
    assert v > 0 and w > 0
    t = sum(
        n * max(w * y - v * x for x, y in zip(xs, band, strict=True))
        for n, band in zip(BANDS, payments, strict=True)
    )
    return v, w, t


def lines():
    data = Path("quotes.json").read_bytes()
    assert (
        sha256(data).hexdigest()
        == "20e93cb9bf403c24c8bc3e2f67556d7289e0b1731407f85ae2a0a8c7fc594dd5"
    )
    return [
        (l, a, b, [support(bands, r, s) for s in SHIFTS])
        for (l, _, r, a, b), bands in zip(intervals(), json.loads(data), strict=True)
    ]


def radius(lower):
    z = 10**8
    x = int(z * float(lower) ** (1 / 4096))
    while x**4096 * lower.denominator > lower.numerator * z**4096:
        x -= 1
    assert 0 < x <= z and F(x, z) ** 4096 <= lower
    return F(x, z)


@cache
def scaled(n):
    return powers(n)


def discount(rate, level, target):
    n = -(-L * 100 // rate)
    value = scaled(n)
    goal = target / level
    lo, hi = -32 * n, 32 * n
    while hi - lo > 1:
        x = (lo + hi) // 2
        if value(x) * goal.denominator <= M * goal.numerator:
            lo = x
        else:
            hi = x
    assert value(lo) * goal.denominator <= M * goal.numerator
    assert EPS * (8 * 1100 * L + n + max(0, lo)) <= 8 * target
    return lo


def crosswalk():
    rows = lines()
    bound = []
    for x, y in requests():
        r = radius(x)
        lower = [0] * len(SHIFTS)
        for l, a, b, rates in rows:
            ticks = 10 * discount(a, l, x) + 20 * discount(b, l, x)
            target = 512 * L * r + ticks
            for i, (v, w, t) in enumerate(rates):
                value = (target * w - t) / (512 * v)
                lower[i] = max(lower[i], value)
        cuts = [floor_root(4, v * 10**12) for v in lower]
        assert min(cuts) >= 0
        bound.append([str(x), str(y), *cuts])
    assert F(bound[0][0]) == DELTA and F(bound[-1][1]) == 1
    assert all(a[1] == b[0] for a, b in itertools.pairwise(bound))
    return bound


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    grid = crosswalk()
    data = json.dumps(grid).encode()
    print("retry intervals", len(grid), sha256(data).hexdigest())
    for row in grid[:: 4 * STEP_COUNT] + [grid[-1]]:
        print(*row)
    Path("risks.json").write_bytes(data)

from collections import defaultdict
from csv import DictReader
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import ceil
from pathlib import Path

from coefficients import guides
from columns_paid import (
    ACC,
    CENTER,
    GAIN,
    RATE_DEN,
    placement,
    prices,
    tangent,
    upper,
)
from offers import CELLS, LIMIT, PRICE, RATE
from opening import BASE, EPS, GRID, RHO, J, L, M, powers

DELTA = F(1, 65536)
REMAINING = F(3497259, 10**9)
TOP = 2450
HERE = Path(__file__).parent
TESTS = (
    (4, 0),
    (4, 2000),
    (4, 3000),
    (4, 3500),
    (4, 4000),
    (6, 0),
    (6, 1500),
    (6, 2000),
    (6, 3000),
    (8, 0),
    (8, 1000),
    (8, 2000),
)


def positive_root(x, p):
    assert x >= 0 and p > 0
    l, h = 0, 10**5
    while h - l > 1:
        m = (l + h) // 2
        if m**p <= x:
            l = m
        else:
            h = m
    assert l**p <= x < (l + 1) ** p
    return l


def parameters():
    blocks = defaultdict(dict)
    for line in (HERE / "rates.txt").read_text().splitlines():
        lower, upper, *rest = line.split()
        a, b, p, s, z, t = map(int, rest)
        key = F(lower), F(upper), a, b
        assert min(a, b, z, t) > 0 and (p, s) not in blocks[key]
        blocks[key][p, s] = (z, t)
    bound = DELTA
    for (l, h, a, b), tests in sorted(blocks.items()):
        assert tuple(tests) == TESTS and l == bound and l < h <= 1
        yield l, h, a, b, tests
        bound = h
    assert bound == 1


def guide():
    data = Path("population.txt").read_bytes()
    assert (
        sha256(data).hexdigest()
        == "7800bfb2551aa19c61d8fd2208117e8be8303b076c6d7dd87fab860b13319281"
    )
    actual = list(map(int, data.split()))
    g = actual[:2]
    for x in actual[2 : TOP + 1]:
        g.append(max(x, 2 * g[-1] - g[-2]))
    g.append(2 * g[-1] - g[-2])
    assert g == sorted(g) and g[-1] < 225 * J and g[0] >= 0
    assert all(2 * y <= x + z for x, y, z in zip(g, g[1:], g[2:]))
    assert all(y >= x for x, y in zip(actual, g[: TOP + 1])) and max(actual) <= 512 * J
    print("last knot, upper price in billionths", TOP, g[TOP])
    return g


def opening_rows(g, i):
    base = BASE[i]
    start = -(base // 50)
    stop = (TOP * 50 - LIMIT - base) // 50
    assert 0 <= base + 50 * start < 50
    assert TOP * 50 - 50 < base + 50 * stop + LIMIT <= TOP * 50
    m = CELLS[i]
    assert base == 19264 + 4816 * m + 224 * i and LIMIT == GRID[-1][0]

    def rounded(x):
        j, r = divmod(x + 49, 50)
        assert 0 <= j <= TOP
        return -(-((50 - r) * g[j] + r * g[j + 1]) * L // (50 * J))

    items = []
    for k in range(start, stop + 1):
        x = base + 50 * k
        ticks = [rounded(x + u) for u, _ in GRID]
        high = ticks[-1]
        assert 0 <= ticks[0] <= high <= 225 * L
        items.append(
            (4816 * m - 600 + 50 * k - 49, high, tuple(v - high for v in ticks))
        )
    return items


def charge(rows, rate):
    n = ceil(F(100 * L, rate))
    assert EPS * (8 * 225 * L + n) <= 8 * DELTA and PRICE % L == 0
    value = powers(n)
    freq = [v for _, v in GRID]
    target = (65536 * M * M) ** 8 * RHO.denominator
    result = []
    for cut, m, offset in rows:
        total = sum(value(z) * w for z, w in zip(offset, freq, strict=True))

        def good(c, total=total, m=m):
            return (total * value(m - c)) ** 8 * RHO.numerator <= target

        left, right = -1, m + 4 * n
        while right - left > 1:
            c = (left + right) // 2
            if good(c):
                right = c
            else:
                left = c
        assert good(right)
        result.append((cut, (right + 2) * (PRICE // L)))
    assert result[0][1] <= PRICE
    result.append((result[-1][0] + 50, 513 * PRICE))
    return result, n


@cache
def log_ceiling(q):
    assert DELTA <= q <= 1

    def good(t):
        y = F(1)
        for k in range(80, 0, -1):
            y = 1 + y * F(t, 10**6 * k)
        return q * y >= 1

    lo, hi = -1, 12000000
    while hi - lo > 1:
        x = (lo + hi) // 2
        if good(x):
            hi = x
        else:
            lo = x
    assert good(hi)
    return F(hi, 10**6)


def intervals():
    inputs, _ = guides()
    g = guide()
    grid = [opening_rows(g, i) for i in (0, 1)]
    for l, h, a, b, tests in parameters():
        x, n = charge(grid[0], a)
        y, m = charge(grid[1], b)
        gamma = F(80 * (n + 1) + 160 * (m + 1), 8 * L * 512)
        print(
            "range, log upper bounds and coefficient",
            l,
            h,
            log_ceiling(l),
            log_ceiling(h),
            gamma,
        )
        yield (l, h, gamma), tests, (x, y, inputs[2][0], inputs[3][0], y)


def verify():
    rows = placement()
    cases = list(intervals())
    data = {(index, key): {} for index, tests, _ in cases for key in tests}
    fields = sorted({(i, l + j) for i, l, h in rows for j in range(h + 1)})
    for i, l in fields:
        curve = prices(i, l)
        for index, tests, points in cases:
            for (p, s), (a, t) in tests.items():
                data[index, (p, s)][i, l] = tangent(curve, points[i], l, p, s, a, t)
    best = {}
    print(
        "interval, power, shift, combined intercept in trillionths, radii at both ends"
    )
    for index, tests, _ in cases:
        l, h, gamma = index
        for (p, s), (a, t) in tests.items():
            v = F(upper(rows, data[index, (p, s)]), 64 * ACC)
            d = RATE - v - F(a, RATE_DEN) * CENTER
            r = [
                positive_root((d - gamma * log_ceiling(x)) / x * F(GAIN, t) ** p, p)
                for x in (l, h)
            ]
            assert min(r) > 0
            print(l, h, p, s, ceil(v * ACC), *r)
            best[p, s] = min(best.get((p, s), 10**5), *r)
    return best


def report(best):
    with (HERE.parent / "highpair" / "curve.csv").open() as f:
        costs = [
            (int(row["center"]), F(int(row["thousandth_upper"]), 1000))
            for row in DictReader(f)
        ]
    print(
        "power, shift, radius, sufficient raw norm, high center and sufficient norm without high"
    )
    for (p, s), r in best.items():
        limit = positive_root(REMAINING * r**p, p)
        if p == 4:
            norm, center = max((limit - ceil(k), c) for c, k in costs if c <= s)
            assert norm > 0
            print(p, s, r, limit, center, norm)
        else:
            print(p, s, r, limit)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    report(verify())

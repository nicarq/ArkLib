from fractions import Fraction as F
from functools import cache
from itertools import accumulate, pairwise
from math import ceil, floor, lcm

from opening import BANDS, EPS, J, L, Q, c, g, gridrow, powers, ticks

RATES = (130, 300)
COUNTS = (5, 4, 5, 5)
COEFFICIENTS = (
    (4717, 2325, 550, 90, 15),
    (1790, 914, 262, 63, 12),
    (1190, 602, 128, 20, 5),
    (1124, 573, 122, 20, 5),
)
TICKS = tuple(ceil(F(100 * L, r)) for r in RATES)
SLOPE = F(sum(n * (t + 1) for n, t in zip(BANDS[:2], TICKS, strict=True)), 512 * 8 * L)
SMALL = F(1, 2**39)
MAX = 14336
RESPONSE = 6 * MAX
PRICE = 3397
FACTOR = 750000
SHIFT = 19264
BASE = 400
LOW = 800
HIGH = 10000
UNIT = 10**5
DEN = lcm((LOW**2 * UNIT) ** 2, HIGH**4)


def layout():
    assert BANDS == (80, 160, 32, 240) and sum(BANDS) == 512
    assert J == 10**9 and L == 16384 and Q == 2**32 - 99
    assert TICKS == (12604, 5462) and SLOPE == F(117655, 4194304)
    assert len(c) == 2851 and c[-1] == 512 * J
    assert max(g[:2652]) <= 450 * J and ticks(2363 * 50 + MAX) <= 450 * L
    assert 2363 * 50 + MAX <= 132500 < 2364 * 50 + MAX
    assert EPS * (8 * 450 * L + max(TICKS)) <= 8 * SMALL
    counts = [0] * 512
    for i in range(300):
        for j in range(8):
            counts[(3312 + 8 * i + j) % 512] += 1
    assert counts == [m for n, m in zip(BANDS, COUNTS, strict=True) for _ in range(n)]


@cache
def prices(i):
    if i > 1:
        return c
    n = TICKS[i]
    lookup = powers(n)
    out = []
    for k in range(2364):
        e = k * 50
        assert e <= 120000
        z = gridrow(n, F(1), e, e, lookup)
        out.append(ceil(F((z + 2) * J, L)))
    assert out[0] <= J
    lookup.cache_clear()
    return out


def low(x):
    y = max(0, UNIT * x**2 + 32849 * LOW * x - 89736 * LOW**2)
    return y**2 * (DEN // (LOW**2 * UNIT) ** 2)


def high(x):
    return FACTOR * x**4 * (DEN // HIGH**4)


def increments(f):
    assert f(0) == 0
    delta = [f(x + 1) - f(x) for x in range(RESPONSE)]
    assert delta[0] >= 0 and all(a <= b for a, b in pairwise(delta))
    return delta


def merged():
    a, b = increments(low), increments(high)
    return list(accumulate(sorted(a + b)[:RESPONSE], initial=0))


def check_band(i, charges):
    m = COUNTS[i]
    a, b, c2, d, e = COEFFICIENTS[i]
    assert c2 > 0 and e > 0 and 3 * d**2 <= 8 * c2 * e
    scale = BASE * m
    den = DEN * scale**4
    binary = 224 if i in (1, 2) else 0
    values = prices(i)
    tight = None
    count = 0
    for k in range((RESPONSE + binary + m * MAX + 49) // 50 + 1):
        n = 50 * k - 49 - binary
        lower, upper = max(0, n - RESPONSE), min(m * MAX, n + 49)
        if lower > upper:
            continue
        price = values[k] if k < len(values) else 513 * J

        def test(s, target=n):
            t = s - 4816 * m - 194
            y = a * scale**4 + t * (
                b * scale**3 + t * (c2 * scale**2 + t * (d * scale + t * e))
            )
            return DEN * y + scale**4 * charges[max(0, target - s - SHIFT - 1000)]

        left, right = lower, upper
        while left < right:
            mid = (left + right) // 2
            if test(mid) <= test(mid + 1):
                right = mid
            else:
                left = mid + 1
        assert left == right
        value = test(left)
        assert left == lower or value <= test(left - 1)
        assert left == upper or value <= test(left + 1)
        gap = J * value - PRICE * price * den
        assert gap >= 0, (i, k, left, gap)
        row = gap, k, left
        if tight is None or row < tight:
            tight = row
        count += 1
    gap, k, s = tight
    print(i, count, k, s, floor(F(gap, den)))
    return count


def main():
    layout()
    print("point cost coefficients", SLOPE, SLOPE + F(1, 4096))
    charges = merged()
    print("band, knots, closest knot, image energy, minimum margin in billionths")
    assert sum(check_band(i, charges) for i in range(4)) == 12333


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

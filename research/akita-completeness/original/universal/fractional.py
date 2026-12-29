import csv
import sys
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import accumulate
from pathlib import Path

L3 = Path(__file__).resolve().parent.parent / "l3"
sys.path.insert(0, str(L3))
from before_point import BITS, RES, exp_price, low
from tiles import COUNTS, TABLE, square_cdf

assert __debug__
C = [TABLE[400]] * 2
for x in TABLE[2:]:
    C.append(max(2 * C[-1] - C[-2], x))
assert all(x <= y for x, y in zip(TABLE, C))
assert all(x + z >= 2 * y and x <= y for x, y, z in zip(C, C[1:], C[2:]))


@cache
def density(k):
    cdf = square_cdf(k)
    high = bisect_left(cdf, cdf[-1] - (cdf[-1] >> 174))
    assert (cdf[-1] - cdf[high]) << 174 <= cdf[-1]
    return cdf, high


@cache
def rates(a):
    return [exp_price(x, a) for x in C]


@cache
def raw_rates(a):
    return [exp_price(x, a) for x in TABLE]


@cache
def price(n, k, e, a):
    return gridprice(n, k, e, a, density(k)[0], 49)


def gridprice(n, k, e, a, c, shift):
    assert 1 <= k <= n and e >= 0
    e += shift
    hi = bisect_left(c, c[-1] - (c[-1] >> 174))
    v = rates(a) if shift else raw_rates(a)
    t = 0
    last = -1
    for j in range((e + 49) // 50, (e + 49 + ((hi * n + k - 1) // k)) // 50 + 1):
        assert not shift or j < len(C)
        b = min(hi, ((50 * j - e) * k) // n)
        if b <= last:
            continue
        t += (c[b] - (c[last] if last >= 0 else 0)) * v[min(j, len(C) - 1)]
        last = b
    assert last == hi
    b = t.bit_length() - BITS - 1
    i = bisect_left(low, (t + (1 << b) - 1) >> b)
    assert t <= low[i] << b
    return (b - (c[-1].bit_length() - 1)) * RES + i


def maximum(n, k, a, g):
    lo = 0
    hi = 1080
    while hi > lo + 1:
        h = (hi + lo) // 2
        if (39 * a * RES - 40 * price(n, k, 50 * h, a)) * g >= 40 * RES * 142:
            lo = h
        else:
            hi = h
    return lo * 50


def solve():
    print("n k B8 a8 B64 a64 B512 a512")
    for n in range(1, 6):
        for k in range(1, n + 1):
            print(
                n,
                k,
                *[
                    max((maximum(n, k, a, g), a) for a in alist)
                    for g, alist in [
                        (8, [21, 23, 25, 28, 31, 35, 40, 48, 57, 70, 90]),
                        (64, [3, 4, 5, 6, 8, 10, 12, 14, 18, 23, 30, 40]),
                        (512, [1, 2, 3, 4, 5, 6, 8, 10, 12, 14]),
                    ]
                ],
                flush=True,
            )


def pivots(g):
    return {
        8: [23, 28, 35, 40, 48, 57, 70, 90],
        16: [15, 19, 23, 28, 34, 40, 48],
        32: [10, 12, 14, 17, 20, 26, 32],
        64: [5, 6, 8, 10, 12, 14, 18, 24],
        128: [3, 5, 7, 9, 11, 14],
    }[g]


@cache
def charge(n, k, e, a):
    return price(n, k, e, a)


def bill(E, d, g):
    total = F(0)
    for j in range(0, 512, g):
        total += min(
            F(
                142 * RES
                + sum(
                    charge(n, max(1, n - d), e, a)
                    for n, e in zip(COUNTS[j : j + g], E[j : j + g])
                ),
                a * RES,
            )
            for a in pivots(g)
        )
    return total / 512


def dataset():
    data = []
    for f in ("first", "second"):
        with open(L3 / (f + ".csv")) as file:
            for row in csv.reader(file):
                data.append(
                    [
                        50 * ((int(v) - 4816 * n + 49) // 50)
                        for n, v in zip(COUNTS, row[2:])
                    ]
                )
    assert len(data) == 96 and all(len(E) == 512 for E in data)
    return data


def fractional():
    data = dataset()
    for g, d in [
        (8, 1),
        (8, 2),
        (8, 3),
        (16, 2),
        (16, 3),
        (16, 4),
        (32, 3),
        (32, 4),
        (64, 4),
    ]:
        vals = [bill(E, d, g) for E in data]
        print(
            g,
            d,
            sum(x <= F(39, 40) for x in vals),
            float(min(vals)),
            float(max(vals)),
            flush=True,
        )


@cache
def distribution(a, b):
    assert 0 <= a and 0 <= b
    m = Counter()
    s = Counter()
    for x in range(-8, 8):
        for y in range(-8, 8):
            i = x * x + 2 * y * y
            m[i] += 1
            s[i] += a * x * x + 2 * b * y * y
    z = [1]
    c = [(i, v, s[i] + v * i) for i, v in m.items() if i]
    for k in range(1, 64 * (a + 2 * b) + 1):
        t = sum((j - k * v) * z[k - i] for i, v, j in c if i <= k)
        h, r = divmod(t, k)
        assert h >= 0 and r == 0
        z.append(h)
    assert sum(z) == 1 << (4 * (a + b))
    assert 2 * sum(i * v for i, v in enumerate(z)) == 43 * (a + 2 * b) * sum(z)
    return list(accumulate(z))


@cache
def omitted(n, d):
    assert 0 <= d < 128 * n
    a = 32 * n - max(0, d - 96 * n)
    b = max(0, 96 * n - d)
    return a, b, 64 * (224 * n - a - 2 * b)


@cache
def cost(n, d, e, t):
    a, b, max_cost = omitted(n, d)
    return gridprice(1, 1, e + max_cost, t, distribution(a, b), 0)


def replay():
    for d in [52, 53, 54]:
        vals = []
        for E in dataset():
            total = F()
            for j in range(0, 512, 8):
                total += min(
                    F(
                        142 * RES
                        + sum(
                            cost(n, d, e, t)
                            for n, e in zip(COUNTS[j : j + 8], E[j : j + 8])
                        ),
                        RES * t,
                    )
                    for t in [31, 35, 40, 43, 48, 57, 70]
                )
            vals.append(total / 512)
        print(d, sum(x <= F(39, 40) for x in vals), float(max(vals)), flush=True)


def budget():
    eta = F(2**32, 2**32 - 99)
    assert eta**38400 < F(1001, 1000)
    assert F(1001, 1000) * (F(512 * 38401, 2**174) + F(1, 2**142)) + F(
        39, 40
    ) ** 4096 < F(1, 2**141)
    for b in range(64):
        bands = [i % 10 for i in range(300) if (3312 + 8 * i) % 512 == 8 * b]
        assert len(bands) == len(set(bands)) == COUNTS[8 * b]
        assert all(a % 2 == (b - 30) % 2 for a in bands)


if __name__ == "__main__":
    budget()
    solve()
    fractional()
    replay()

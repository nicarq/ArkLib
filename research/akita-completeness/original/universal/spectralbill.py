import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import log2
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from propagate import ONE, counts, exp2up, up
from separate import log_upper, scale
from tiles import COUNTS, TABLE, UNIT, quantile

assert __debug__
C = [
    int(v.split()[1])
    for v in (Path(__file__).resolve().parents[1] / "l3" / "pairprice.txt")
    .read_text()
    .splitlines()
]
assert C == sorted(C) and C[-1] == 512 * UNIT
assert quantile(1) == 10941
m = counts(1)
mode = m.index(max(m))


def power(x):
    j = x // 1
    y = exp2up(x - j)
    return y << j if j >= 0 else up(y, 1 << (-j))


def product(a, b):
    return [
        min(a[k - j] + b[j] for j in range(max(0, k - len(a) + 1), min(k + 1, len(b))))
        for k in range(len(a) + len(b) - 1)
    ]


def setup(t, p, u, a, d, k):
    coef = Q(p, 10)
    pen = []
    for i, h in enumerate(m):
        x = max(-coef / (2 * u), Q(50 * i - 4816, 10000))
        z = coef * x + u * x * x
        if i > mode:
            z = max(z, Q(round((512 - log2(h) - a) * 10**6), t * 10**6))
        pen.append(round(z * UNIT))
    assert pen == sorted(pen)
    penalty = sum(h * power(Q(t * w, UNIT)) for h, w in zip(m, pen))
    extra = ONE * (1 + (1 << (512 - d)) + (1 << 506))
    H = log_upper(penalty + extra, ONE << 512)
    assert H > 0
    good = [[0]]
    bad = [[0]]
    for j in range(k):
        good.append(product(good[-1], pen))
        level = (39 if j else 34 - d) * UNIT // t
        bad.append(product(bad[-1], [max(v, level) for v in pen]))

    @cache
    def score(n, y):
        if n == 0:
            return TABLE[min(y, len(TABLE) - 1)]
        return max(
            score(n - 1, y),
            max(C[min(len(C) - 1, y + i)] - v for i, v in enumerate(good[n])),
            max(TABLE[min(len(TABLE) - 1, y + i)] - v for i, v in enumerate(bad[n])),
        )

    return H, score


def general():
    potential = [
        (30 + r * 10 + b) % 64
        for r in (*range(6), 10, 11, 12, 13, *range(16, 29))
        for b in (range(10) if r < 23 else range(4, 10))
    ]
    primary = [
        (30 + r * 10 + b) % 64 for r in (12, 13, *range(16, 23)) for b in range(10)
    ]
    assert set(primary) == set(range(64)) and max(map(potential.count, potential)) == 4
    H, score = setup(26, 11, 5, 12, 4, 4)
    fee = Q(21 * 150 * scale + 1200 * H, 26 * 512 * scale)
    print("all", H, float(fee))
    ceilings = [
        50
        * (next(i for i in range(2000) if fee + Q(score(n, i), UNIT) > Q(39, 40)) - 1)
        for n in range(5)
    ]
    assert H == 107387904 and ceilings == [51450, 48800, 43950, 39150, 34300]
    print(ceilings)
    assert Q(3, 2) ** 21 > 4 * 3**6
    assert Q(59, 2**149) + Q(1, 2**319) + Q(3003, 1000) * (
        Q(1200, 2**160) + Q(1, 2 * 2**150)
    ) + Q(39, 40) ** 4096 < Q(1, 2**143)


def repeating():
    h, score = setup(15, 4, 7, 11, 7, 5)
    assert Q(1001, 1000) * (Q(2368, 2**160) + Q(1, 2**144)) + Q(1, 2**153) + Q(
        39, 40
    ) ** 4096 < Q(1, 2**143)
    fee = Q(26 * 144 * scale + 2368 * h, 15 * scale)

    def value(z, o):
        return (
            fee
            + sum(
                Q(
                    score(
                        n - (b < 32),
                        up(
                            z
                            + o * (b < 240)
                            + 14336 * (b < 32)
                            + 224 * (80 <= b < 272),
                            50,
                        ),
                    ),
                    UNIT,
                )
                for b, n in enumerate(COUNTS)
            )
        ) / 512

    low, high = 0, 50000
    while low + 1 < high:
        x = (low + high) // 2
        if value(x, 5800) <= Q(39, 40):
            low = x
        else:
            high = x
    print("repeat", h, low, float(value(20214, 5800)))
    assert (
        h == 30043464
        and low == 21426
        and value(low, 5800) <= Q(39, 40) < value(high, 5800)
    )


def fixed_charge(test):
    t, p, u, a, d, k, g, n, b = test
    h, D = setup(t, p, u, a, d, k)
    fee = Q(g * b * scale + 8 * n * h, t * scale)
    primary = [
        j
        for j in range(300)
        if j // 10 in {12, 13, *range(16, 23)}
        or (n >= 126 and 23 <= j // 10 <= 28 and j % 10 >= 4)
    ]
    count = Counter((30 + j) % 64 for j in primary)
    assert len(primary) == n and min(count.values()) == 1 and max(count.values()) == k

    def value(e):
        r = [
            sum(e[j:3072:512]) + 224 * (80 <= j < 272) + (e[3072 + j] if j < 240 else 0)
            for j in range(512)
        ]
        for i in range(300):
            if i not in primary:
                for y in range(8):
                    r[((30 + i) % 64) * 8 + y] += e[3312 + i * 8 + y]
        return (
            fee + Q(sum(D(count[j // 8], up(v, 50)) for j, v in enumerate(r)), UNIT)
        ) / 512

    caps = [
        50
        * (next(i for i in range(2000) if fee / 512 + Q(D(c, i), UNIT) > Q(39, 40)) - 1)
        for c in range(1, k + 1)
    ]
    print(test, h, float(fee / 512), caps)
    if n == 90:
        assert h == 175585134 and caps == [49950, 45250]
    else:
        assert n == 126 and h == 145461353 and caps == [49450, 44650, 39800]
    return value


fixed_tests = ((27, 13, 5, 10, 6, 3, 13, 126, 153), (28, 14, 5, 10, 5, 2, 7, 90, 153))

if __name__ == "__main__":
    general()
    repeating()
    for test in fixed_tests:
        fixed_charge(test)
    assert 2 * Q(1, 2**319) + Q(1001, 1000) * (Q(1728, 2**160) + Q(2, 2**153)) + Q(
        39, 40
    ) ** 4096 < Q(1, 2**148)
    assert Q(59, 2**149) + Q(2, 2**319) + Q(3003, 1000) * (
        Q(1200, 2**160) + Q(1, 2**151)
    ) + Q(1, 2**148) < Q(1, 2**143)

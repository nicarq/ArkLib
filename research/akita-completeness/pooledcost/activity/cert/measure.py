from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, comb

from observations import (
    CHARGES,
    FRAC,
    ORD,
    PARTS,
    SPECIAL,
    WEIGHT,
    Marginal,
    Q,
    band,
    inflection,
    reference,
    rr,
)
from phases import totalE

N = 157353
OTOP = 9520


@cache
def opening():
    lo = 157351
    scalar = [
        F(sum((2 * x * x - 43) ** r for x in range(-8, 8)), 16 * 2**r) for r in range(7)
    ]
    v = [F(1)] + [scalar[r] + F(198, Q) * F(85, 2) ** r for r in range(1, 7)]
    raw = [F(1)] + [F()] * 6
    for w in [1] * 32 + [2] * 96:
        raw = [
            sum(comb(r, j) * w**j * v[j] * raw[r - j] for j in range(r + 1))
            for r in range(7)
        ]
    raw = [x + F(9 * (224 * 1200) ** r, Q**4) for r, x in enumerate(raw)]
    assert raw[2] - 157352 < 1
    var = 3 * N * N - 2 * N * lo + N * N
    five = OTOP * var + 2 * N * 4300000 + F(N * N, 1000)
    six = OTOP**2 * var + 6 * N**3
    op = (F(1), F(1, 1000), F(N), F(4300000), F(3 * N * N), five, F(six))
    assert all(raw[k] <= op[k] for k in range(1, 7))
    return op


@cache
def shifted(a, v):
    return tuple(
        sum(a[r] * comb(r, j) * v[r - j] for r in range(j, 7)) for j in range(7)
    )


@cache
def lowpoly(poly, v):
    x = reference(v)
    z = shifted(poly, tuple((y * 2**i for i, y in enumerate(x))))
    assert min(z) >= 0
    return z


@cache
def tariff(poly, v):
    return lowpoly(poly, v), shifted(tuple(map(abs, poly)), opening())


def boundpoly(y, yo):
    op = opening()
    odds = {j: rr(yo[j - 1] * yo[j + 1], 2) for j in (1, 3, 5)}
    result = []
    for i in range(7):
        val = 0
        for m in range(1, i + 1):
            j = i - m
            x = odds[j] if m in (1, 5) and j % 2 else yo[j]
            val += x * comb(i, m) * op[m]
        result.append(y[i] + FRAC * val)
    return tuple(result)


def upperpoly(poly, moments, err, v):
    z, g = tariff(poly, v)
    return sum(moments[j] * z[j] + err[j] * g[j] for j in range(7))


@cache
def sos(c):
    x = F(850 * c, 1331)
    z = F(6 * c, 5)
    b = F(23 * c, 34)
    return (0, 0, x * z * z * b, x * (z * z - 2 * z * b), x * (b - 2 * z), x, 1)


@cache
def mixed_counts(offset, ordinary, rows):
    counts = Counter()
    for w in range(1024):
        i = band((3 * w + offset) % 512)
        if ordinary and i >= 2:
            continue
        r = (16 * 1024 + w - 15808) // 128 % 8
        count = sum(x % 8 == r for x in rows)
        assert count >= 4
        counts[count] += CHARGES[i]
    return counts


def rawgroup(x, offset, ordinary, rows):
    c = mixed_counts(offset, ordinary, rows)
    return sum((w * x(n) for n, w in c.items())) / sum(c.values())


@cache
def sizes(width, delta, o):
    counts = []
    for w in range(0, 1024, width):
        a = [
            CHARGES[band((3 * i + delta) % 512)]
            for i in range(w, w + width)
            if not o or band((3 * i + delta) % 512) < 2
        ]
        counts.append((sum(a) // max(a) if a else 0, sum(a)))
    return tuple(counts)


def bounded(a, b, omits):
    return sum(
        int(
            a <= r
            and r + b <= 109
            and (r >= 65)
            and all(i not in omits for i in range(r, r + b + 1))
        )
        for r in (a, a + 32)
    )


@cache
def h_block(l, e, n, b, a, p):
    return tuple(
        ceil(10**5 * totalE(Marginal(l, 4, b), e, r, "cos" if a else "all", a, p, n))
        for r in range(7)
    )


@cache
def grouped_cost(omits, o):
    data = [Counter() for i in range(8)]
    for t0 in range(16):
        r = (576 + 64 * t0) // 128 % 8
        q = 64 + 2 * t0
        e = bounded(q, 1, omits)
        x, w = sizes(64, 1, o)[t0]
        if not w:
            continue
        assert x >= ((12 if SPECIAL else 16) if o else 35)
        if e:
            data[r][e, (12 if SPECIAL else 16) if o else 35] += w
        else:
            for i in range(2):
                y, v = sizes(32, 1, o)[2 * t0 + i]
                if v:
                    n = max(
                        [1]
                        + [
                            k
                            for k in ((4, 8, 12, 16) if o else (16, 20, 24, 32))
                            if k <= y
                        ]
                    )
                    data[r][bounded(q + i, 0, omits), n] += v
    assert sum(sum(x.values()) for x in data) == 2 * (ORD if o else WEIGHT)
    return data


@cache
def late(rows):
    return tuple(sum(r % 8 == i for r in rows) for i in range(8))


def dp(row):
    best = [0]
    for costs in row:
        z = [-1] * (len(best) + len(costs) - 1)
        for j, a in enumerate(best):
            for k, c in enumerate(costs):
                z[j + k] = max(z[j + k], a + c)
        best = z
    assert len(best) == 66 and min(best) >= 0
    return best


@cache
def moment_grid(rows, omits, b, a, p, o):
    ranks = late(rows)
    group = grouped_cost(omits, o)
    n = 2 * (ORD if o else WEIGHT) * 10**5
    tables = []
    for i, c in enumerate(group):
        direct = []
        for inc in (0, 1, 3):
            v = [(h_block(ranks[i] + inc, e, N, b, a, p), w) for (e, N), w in c.items()]
            direct.append(tuple(sum((r[j] * w for r, w in v)) for j in range(7)))
        tables.append(
            [
                tuple(
                    min((z[j] for z, m in zip(direct, (0, 1, 3)) if m <= count))
                    for j in range(7)
                )
                for count in range(9 + (i == 0))
            ]
        )
    rowsum = [dp([[z[j] for z in entry] for entry in tables]) for j in range(7)]
    return tuple(tuple(F(x, n) for x in row) for row in zip(*rowsum))


def clipped(rates):
    level = inflection()

    def hinge(x):
        out = 0
        for i, (p, v) in enumerate(rates):
            b = level if i + 1 == len(rates) else min(level, rates[i + 1][1])
            out = max(out, p * v * max(0, b - x) / b)
        return out

    return PARTS[0][2] * hinge(0) + sum(
        (
            hinge(x) * (PARTS[i + 1][2] - beta)
            for i, (x, y, beta) in enumerate(PARTS[:-1])
            if x < level
        )
    )

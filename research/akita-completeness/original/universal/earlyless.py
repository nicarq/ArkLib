import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import log2, prod
from pathlib import Path

sys.path.insert(
    0, str(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent)
)
import frequency as f
from frequency import (
    D,
    G,
    T,
    abs_hat,
    alias,
    amp,
    cap,
    envelope,
    hi,
    lo,
    p,
    root,
    tilts,
)

assert __debug__
A, B = 5800, 700


def bound(s, c):
    q = 868 - s
    r = max(217, 434 - s)
    x = 251000 * D + 2000 * sum(alias[i] * hi(i * i * r) for i in range(1, 8))
    x += 2 * 13054**2 * (hi(q - 2 * c) - lo(q) + hi(q) - lo(q + 2 * c))
    x += 2 * 161**2 * (hi(q - 2 * c) + hi(q + 2 * c) + 2 * hi(q))
    for i in range(1, 8):
        for j in range(i, 8):
            if i == j == 1:
                continue
            k = i * i * q + (j * j - i * i) * r
            a = max(16, (i + j) ** 2)
            z = 2 * i * j * c
            y = 2 * hi(k) + hi((k + z) * 16 // a) + hi(max(0, k - z) * 16 // a)
            x += (2 if i == j else 4) * amp[i] * amp[j] * y
    return p.up(x, 10**6)


def constants():
    for t in range(193):
        assert (
            sum(
                max(0, 2 * j * j + i * i - t) - max(0, 2 * i * i + j * j - t)
                for i in range(-8, 8)
                for j in range(-8, 8, 2)
            )
            >= 0
        )
    f.constants()
    g = [2 * (((i + 8) // 16 + 8) % 16 - 8) ** 2 - 43 for i in range(256)]
    for k in range(256):
        assert abs_hat(g, k) <= 2 * abs_hat(f.f, k) or k % 16 == 0
    g2 = [x * x for x in g]
    assert abs_hat(g2, 0) == 4 * Q(1513, 4)
    assert sum(abs_hat(g2, i) for i in range(256)) < 4 * 8460
    for i, h in enumerate((125, 232, 125), 1):
        assert abs_hat(g2, i) + abs_hat(g2, 128 + i) < 4 * h
    for n, rad, lim in [(2, 13, 175)] + [(1 << i, 14, 145) for i in range(2, 8)]:
        assert f.coefficient(n, Q(rad)) ** 7 * 2**159 < 2**686 * rad ** (lim + 1)

    def moment(e):
        x = G**e
        m = (
            Q(43, 2)
            + 2 * (Q(13054, 1000) * x + Q(3328, 1000) * x**4 + 56 * x**9)
            + 112 * (Q(1, 5) ** 5 + Q(64, 100) ** 155)
        )
        v = (
            Q(1513, 4)
            + 2 * (125 * x + 232 * x**4 + 125 * x**9 + 4230 * x**16)
            + 8460 * Q(64, 100) ** 155
        )
        return m, v

    a, b = moment(217)
    c, d = moment(434)
    assert 56 * (a + 3 * c) < 5462 and 104 * (b + 3 * d) < 169000
    assert (
        112**2
        * (
            416 * Q(64, 100) ** 42
            + 49760 * Q(64, 100) ** 72
            + 50176 * Q(64, 100) ** 155
        )
        < 500
    )
    assert 169000 + 500 + max(p.up(416 * bound(s, 0), D) for s in range(435)) < 174000


def upperroot(x, r):
    if not x:
        return 0
    y = 1 << p.up(x.bit_length(), r)
    while True:
        z = ((r - 1) * y + x // y ** (r - 1)) // r
        if z >= y:
            return y + (y**r < x)
        y = z


def transfer():
    t = []
    for i, j, r in tilts:
        m = upperroot(p.up(f.mgf(i, j) ** 7, T**2), 5)
        t.append(
            (
                [root(i * c) for c in range(291)],
                [root(j * s) for s in range(435)],
                m << (r + 1),
            )
        )
    return [
        (174000 + p.up(49760 * bound(s, c), D), ((T + cap(t, s, c)) // 2))
        for s in range(435)
        for c in range(min(290, (868 - s) // 2) + 1)
    ]


def column(b):
    e = sum((30 + 10 * r + i) % 64 == b // 8 for r in range(15) for i in range(4))
    return (4 if 80 <= b < 240 else 5, e, (A if b < 240 else B) + 224 * (80 <= b < 272))


def pattern(a, d):
    missing = {224 + 16 * k + j for k in range(8) for j in a} | {
        416 + 2 * k + j for k in range(8) for j in d
    }
    hist = Counter()
    cuts = []
    for u in range(128):
        groups = {}
        for b in range(u, 512, 128):
            key = ((171 * b) % 512 in missing, (171 * (b - 1)) % 512 in missing)
            groups.setdefault(key, []).append(column(b))
        for key, cols in groups.items():
            z = (
                key,
                tuple(sorted(cols)),
                (
                    4
                    if len(groups) == 1
                    else 2
                    if len(groups) == 2
                    else 2
                    if len(cols) == 2
                    else 1
                ),
            )
            hist[z] += 1
        if u >= 80 and len(groups) == 1 and key == (False, False):
            cuts.append(z)
    assert cuts
    cut = cuts[-1]
    assert sum(z[2] * n for z, n in hist.items()) == 512
    hist[cut] -= 1
    return hist, cut


cases = {}
for a in ((), (0,), (15,), (0, 15)):
    for d in ((), (0,), (1,), (0, 1)):
        cases.setdefault((len(a), len(d)), []).append(pattern(a, d))
U = 2**74


def power(x):
    j = int(x // 1)
    y = p.exp2up(x - j)
    return y << j if j >= 0 else p.up(y, 1 << (-j))


def charge(t, delta, alpha, phi, groups):
    from separate import log_upper, scale

    y = p.counts(1)
    mode = y.index(max(y))
    values = []
    minimum = -alpha / (2 * phi)
    for i, h in enumerate(y):
        x = max(minimum, Q(50 * i - 4816, 10000))
        z = alpha * x + phi * x * x
        if i > mode:
            z = max(z, Q(round((512 - log2(h) - delta) * 10**6), t * 10**6))
        values.append(z)
    assert values == sorted(values)
    h = log_upper(sum(a * power(t * w) for a, w in zip(y, values)), U << 512)
    fee = Q(144 * groups * scale + 480 * h, 512 * t * scale)
    twice = [
        min(
            values[i] + values[j - i]
            for i in range(max(0, j - len(y) + 1), min(len(y), j + 1))
        )
        for j in range(2 * len(y) - 1)
    ]
    return fee, [[0], values, twice]


fee, penalty = charge(18, 9, Q(2, 5), Q(3), 7)


@cache
def kernel(n, e, a):
    v = p.kernel(n - e, a)
    q = [power(-a * cost) for cost in penalty[e]]
    assert len(v) > 1300 + len(q)
    return [p.up(max(x * y for x, y in zip(v[i:], q)), U) for i in range(1301)]


@cache
def spline(n, e, r, a, h):
    v = kernel(n, e, a)
    assert p.ONE == U

    def at(j):
        x = v[p.up(100 * (j + 1) + r, 50)]
        power = Q(9, 16 * h)
        assert power.denominator in (16, 32, 64)
        return upperroot(
            x**power.numerator * U ** (power.denominator - power.numerator),
            power.denominator,
        )

    a0 = at(0)
    a1 = at(1)
    d = 2 * p.up(a1 - a0, 2)
    y = a0
    c = 0
    out = []
    for j in range(575):
        assert d >= 0 and y >= a0 and y + d >= a1
        a2 = at(j + 2)
        c = max(c, p.up(a2 - 2 * a1 + a0, 2))
        out.append((y + d // 2, d, c))
        y += d
        d += 2 * c
        a0, a1 = a1, a2
    return out


@cache
def low(miss):
    x = [1]
    for i in range(128):
        offsets = [
            (k * k * (1 if i < 32 else 2)) for k in range(-8, 8, 1 if i < 80 else 2)
        ]
        y = [0] * (len(x) + max(offsets))
        for j in offsets:
            for k, b in enumerate(x):
                y[j + k] += b
        x = y
    assert sum(x) == 1 << 464
    if miss:
        y = [0] * 14336 + [1]
    else:
        y = x
    w = [0] * 288
    t = [0] * 1435
    z = [0] * 1435
    for i, v in enumerate(x):
        t[p.up(i, 10)] += v
    for i, v in enumerate(y):
        z[p.up(i, 10)] += v
    for i, v in enumerate(t):
        for j, b in enumerate(z):
            w[p.up(10 * (i + j), 100)] += v * b
    return sum(w), [(100 * j, v) for j, v in enumerate(w) if v]


def middle(miss, v):
    mu = 5462
    d = 14336 - mu
    l = mu - p.up(v, d) + 1
    assert 0 < l < mu and d * (mu - l) <= v
    x = [(l, d * d), (14336, v)]
    y = [(14336, 1)] if miss else x
    return (d * d + v) ** (2 - miss), [(i + j, a * b) for i, a in x for j, b in y]


def cutbins():
    m, w = low(False)
    prev = 0
    out = []
    for right in range(12000, 30001, 1000):
        weight = min(
            U,
            upperroot(
                p.up(U**9 * 4 * sum(max(0, k - prev + 200) * v for k, v in w), m * 200),
                9,
            ),
        )
        out.append((min(right, 28672), weight))
        prev = right
    return out


bins = cutbins()


@cache
def edge(a, v, key, cut):
    (l, m), cols, weight = key
    h = len(cols)
    fs = [spline(*c, a, weight) for c in cols]
    w, law = middle(m, v)

    def g(x):
        num = 0
        for y, b in law:
            k, r = divmod(x + y, 100)
            y = 1
            for ff in fs:
                c, d, e = ff[k]
                y *= c * 10000 + d * 100 * r + e * r * r
            num += b * y
        return p.up(num, w * 10000**h * U ** (h - 1))

    if cut:
        assert h == 4 and not l and not m
        return p.up(sum(b * upperroot(g(t) ** 8 * U, 9) for t, b in bins), U)
    d, low_law = low(l)
    return upperroot(p.up(sum(b * g(t) ** 8 for t, b in low_law) * U, d), 9)


def price(a, v, key):
    def count(hist, cut):
        k = (
            prod(edge(a, v, x, False) ** (n * x[2]) for x, n in hist.items())
            * edge(a, v, cut, True) ** 4
        )
        return (k - 1).bit_length() - 74 * 512

    return max(
        0,
        (int(4 * (Q(39, 40) - fee) * 64 * a) - max(count(*z) for z in cases[key])) // 4,
    )


def verify():
    constants()
    pairs = transfer()
    data = []
    print("fee", float(fee), flush=True)
    for v in (
        list(range(300, 650, 25))
        + list(range(650, 1150, 100))
        + [1200, 1500, 1800, 2200, 2600, 3000, 3500, 4000, 5000]
    ):
        choices = [Q(2), Q(5, 2), Q(3), Q(13, 4), Q(7, 2), Q(15, 4), Q(4), Q(33, 8)]
        dic = {z: max(price(a, v * 1000, z) for a in choices) for z in cases}
        print(v, *dic.values(), flush=True)
        data.append((v * 1000, dic))
    costs = {z: envelope([(v, x[z]) for v, x in data]) for z in cases}
    floors = [[148, 108, 98], [100, 87, 77], [87, 73, 65]]
    for (i, j), pr in costs.items():
        excess = max(p.up(T * pr(v), z) for v, z in pairs)
        assert excess * 2 ** floors[i][j] <= 2**200
        print(i, j, 200 - log2(excess), floors[i][j])
    q = 2**32 - 99
    rho = Q(2**32, q)
    for k in range(1024):
        chosen = [*range(16, 22), 15 if k >= 448 else 22]
        assert all(0 <= 1024 * r + k - 15808 < 60 * 128 for r in chosen)
    assert rho ** (12 * 128) * Q(1000000002, 1000000000) < Q(1001, 1000)
    assert 3 * (10 * 1024) - 2049 - 3 * 2048 > 1000
    assert 7 * 2 * 4 * Q(1, 2**1000) < Q(1, 2**900)
    d2 = rho**256 * (Q(2, 2**58) + Q(1, 2**512) + 2047 * Q(12870, 65536) ** 29)
    large = Q(1, 2**38) + rho**256 * (Q(1, 2**512) + Q(2047**3, 2**87))
    assert d2 < Q(1, 2**55) and large < Q(1, 2**37)
    combined = sum(
        Q(1, 2 ** (x + y + floors[i][j]))
        for i, x in enumerate((0, 26, 57))
        for j, y in enumerate((0, 33, 61))
        if (i, j) != (1, 0)
    )
    combined += large * Q(1, 2 ** floors[1][0]) + (q * Q(1, 2**26) + q * q * d2) * Q(
        1, 2 ** floors[0][0]
    )
    eps = sum(Q(1, 2**i) for i in (155, 163, 151, 257, 500, 158, 185, 900))
    R = Q(1001, 1000)
    S = Q(101, 100)
    total = (
        R * (Q(1, 2**140) + Q(1, 2**148) + Q(992, 2**160) + Q(1, 2**144))
        + Q(39, 40) ** 4096
        + S**3 * (R * 2 * combined + Q(128, 2**159) + eps)
    )
    print("Combined bits", -log2(total))
    assert total < Q(1, 2**136)


def measure(path):
    import csv

    with open(path) as stream:
        rows = list(csv.DictReader(stream))
    assert len(rows) == 512
    readings = []
    for b, row in enumerate(rows):
        assert int(row["column"]) == b
        z, o = int(row["response"]), int(row["opening"])
        assert 0 <= z <= 6 * 14336 and 0 <= o <= 14336 * (b < 240)
        n, e, _ = column(b)
        readings.append((n, e, p.up(z + o + 224 * (80 <= b < 272), 50)))

    @cache
    def actual(m, a):
        w = [p.exp2up(Q(x, p.UNIT) * a) for x in p.TABLE]
        w.extend([w[-1]] * 3000)
        c = p.counts(m)
        return [
            p.up(sum(x * y for x, y in zip(c, w[j:])), 1 << (m * 512))
            for j in range(2500)
        ]

    @cache
    def charge_at(n, e, b, a):
        w = actual(n - e, a)
        assert b + len(penalty[e]) <= len(w)
        return p.up(max(x * power(-a * y) for x, y in zip(w[b:], penalty[e])), U)

    for a in [Q(2), Q(5, 2), Q(3), Q(13, 4), Q(7, 2), Q(15, 4), Q(4), Q(33, 8)]:
        bill = prod(charge_at(n, e, b, a) for n, e, b in readings)
        gain = int(8 * 64 * a * (Q(39, 40) - fee)) + 74 * 512 - (bill - 1).bit_length()
        print(a, gain // 8, flush=True)


if len(sys.argv) > 2:
    measure(sys.argv[2])
else:
    verify()

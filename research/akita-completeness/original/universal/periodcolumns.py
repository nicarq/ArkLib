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
from frequency import D, G, T, abs_hat, bound, cap, envelope, p

assert __debug__
A, B = 5800, 700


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
    for n, rad, lim in [(2, 13, 134)] + [(1 << i, 14, 112) for i in range(2, 8)]:
        assert f.coefficient(n, Q(rad)) ** 5 * 2**151 < 2**490 * rad ** (lim + 1)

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

    a, b = moment(155)
    c, d = moment(310)
    assert 56 * (a + 3 * c) < 5980 and 104 * (b + 3 * d) < 179000
    assert (
        112**2
        * (
            416 * Q(64, 100) ** 21
            + 49760 * Q(64, 100) ** 43
            + 50176 * Q(64, 100) ** 155
        )
        < 500
    )
    assert 179000 + 500 + max(p.up(416 * bound(s, 0), D) for s in range(311)) < 185000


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
    t = f.prepare()
    return [
        (185000 + p.up(49760 * bound(s, c), D), ((T + cap(t, s, c)) // 2))
        for s in range(311)
        for c in range(min(224, (620 - s) // 2) + 1)
    ]


def column(b):
    return (4 if 80 <= b < 240 else 5, (A if b < 240 else B) + 224 * (80 <= b < 272))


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
            z = (key, tuple(sorted(cols)))
            hist[z] += 1
        if u >= 80 and len(groups) == 1 and key == (False, False):
            cuts.append(z)
    assert cuts
    cut = cuts[-1]
    hist[cut] -= 1
    return hist, cut


cases = {}
for a in ((), (0,), (15,), (0, 15)):
    for d in ((), (0,), (1,), (0, 1)):
        cases.setdefault((len(a), len(d)), []).append(pattern(a, d))
U = 2**74


@cache
def spline(n, r, a, h):
    v = p.kernel(n, a)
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
    mu = 5980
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
    for hi in range(12000, 30001, 1000):
        weight = min(
            U,
            upperroot(
                p.up(U**9 * 4 * sum(max(0, k - prev + 200) * v for k, v in w), m * 200),
                9,
            ),
        )
        out.append((min(hi, 28672), weight))
        prev = hi
    return out


bins = cutbins()


@cache
def edge(a, v, key, cut):
    (l, m), cols = key
    h = len(cols)
    fs = [spline(*c, a, h) for c in cols]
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
            prod(edge(a, v, x, False) ** (n * len(x[1])) for x, n in hist.items())
            * edge(a, v, cut, True) ** 4
        )
        return (k - 1).bit_length() - 74 * 512

    return max(
        0, (int(4 * Q(39, 40) * 64 * a) - max(count(*z) for z in cases[key])) // 4
    )


def verify():
    constants()
    pairs = transfer()
    data = []
    for v in (
        list(range(300, 1701, 25))
        + list(range(1800, 2201, 100))
        + list(range(2500, 10001, 500))
    ):
        choices = [Q(3, 2), Q(2), Q(5, 2), Q(11, 4), Q(3), Q(13, 4), Q(7, 2), Q(15, 4)]
        dic = {z: max(price(a, v * 1000, z) for a in choices) for z in cases}
        print(v, *dic.values(), flush=True)
        data.append((v * 1000, dic))
    costs = {z: envelope([(v, x[z]) for v, x in data]) for z in cases}
    floors = [[148, 124, 99], [119, 95, 82], [96, 82, 72]]
    for (i, j), pr in costs.items():
        excess = max(p.up(T * pr(v), z) for v, z in pairs)
        assert excess * 2 ** floors[i][j] <= 2**200
        print(i, j, 200 - log2(excess), floors[i][j])
    combined = sum(
        Q(1, 2 ** (x + y + floors[i][j]))
        for i, x in enumerate((0, 26, 57))
        for j, y in enumerate((0, 33, 61))
    )
    eps = sum(Q(1, 2**i) for i in (155, 163, 151, 257, 500))
    R = Q(1001, 1000)
    S = Q(101, 100)
    for k in range(13):
        total = (
            R * (Q(1, 2**148) + Q(512, 2**160))
            + Q(39, 40) ** 4096
            + S**3 * (R * combined * 2**k + Q(64, 2**151) + eps)
        )
        assert total < Q(1, 2 ** (143 - k))
    print(
        "Physical scatter with five common masks and all omission patterns, joint bound below 2^(-143+k)."
    )


verify()

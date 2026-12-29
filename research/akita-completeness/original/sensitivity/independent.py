from fractions import Fraction as F
from itertools import product

from stronger import check, cumulant, moments, raw_moments, setup

if not __debug__:
    raise RuntimeError("Enable assertions.")
q = 2**32 - 99
rho = F(2**32, q)
d = F(1000421, 10**6)
assert d * (F(q, q - 99 * 1280)) < F(1001, 1000)
D = range(-8, 8)
weights = [1 if i % 4 == 0 else 2 for i in range(128)]
assert (sum(weights), sum(w * w for w in weights)) == (224, 416)
U = set(range(256, 640))
rows = {0, 64, 512, 704}
fixed = set()
for j in range(60):
    slots = range(j * 256, (j + 1) * 256)
    if any(
        (k // 6 not in U) and k // 6 and k % 6 == 0 and k + 5 in slots for k in slots
    ):
        fixed.add(j)
for i in rows:
    assert not U.intersection((88 * (i % 128) + k) // 8 for k in range(88))
    assert not U.intersection((11 * i + k) // 8 for k in range(11))
    if i:
        cells = [divmod(16768 + 11 * i + k, 256) for k in range(11)]
        assert len({a for a, b in cells}) == 1 and all(b != 0 for a, b in cells)
        fixed.add(cells[0][0])
assert len(fixed) == 54
blocks = {}
for i in fixed:
    for side in range(2):
        start = 15808 + 128 * i + 64 * side
        assert start // 1024 == (start + 63) // 1024
        blocks.setdefault(start // 1024, []).append(start)
assert len(blocks) == 12 and sum(map(len, blocks.values())) == 108
coverage = [set() for _ in range(512)]
allcols = [[] for _ in range(512)]
for b, a, r in product(range(30), range(10), range(8)):
    j = (3312 + 80 * b + 8 * a + r) % 512
    allcols[j].append(a)
    if a >= 4 and (b in blocks or b == 12):
        coverage[j].add(b)
assert all(len(set(s)) == len(s) for s in allcols)
assert all(coverage) and sum(s == {12} for s in coverage) == 32
print(
    "fixed row count / marked blocks / columns needing E1",
    len(fixed),
    len(blocks),
    sum(s == {12} for s in coverage),
)

mu = F(43, 2)
v = F(1513, 4)
miss = F(99, 2**32)
assert sum((z * z - mu) ** 2 for z in D) / 16 == v
vp = v - miss * 64**2
vh = 8 * v - miss * 512**2
pair = F(sum(int(a + b != 0) + int(a != b) for a, b in product(D, D)), 256)
cell = 32 * F(15, 16) + 48 * pair
large = F(sum(abs(a + b) >= 9 for a, b in product(D, D)), 256)
mismatch = rho**1024 * (F(15, 16) ** 2048 + (1 - large) ** 3072) + 2 * rho**128 * F(
    1, 16**128
)
stops = F(3, q**2048) + F(2, 2**28672)
assert 12 * mismatch + stops < F(1, 2**180)
count = sum(len(a) for a in blocks.values()) * 64
totalsupp = count * (cell - 128 * (rho**128 - 1 + 12 * mismatch + stops))
assert 6 * 416 * vh * totalsupp > 6250 * 10**9
for n, s in (
    (64, 64 * (cell - 128 * (rho**128 - 1 + stops))),
    (128, 128 * (80 * (1 - rho / 16 - F(11, q**4)) - 128 * stops)),
):
    A = 416 * vp * s
    B = F(128 * n * 224**2, 2)
    goal = 300 * 10**6
    assert A > B + goal and (A - B - goal) ** 2 > 4 * B * goal
    print("n, floor of raw term and correction, goal", n, A // 1, B // 1, goal)
assert 8 * 7 * 225 * rho / 15 + 4 * rho * (7 * v + (64 - mu) ** 2) / 8 < 2 * vh
assert F(2, 2**28672) + F(24, q**4) < F(1, 2**115)


def repeat(c, n, m):
    return moments([x * m * (32 + 96 * 2 ** (n * j)) for j, x in enumerate(c)])


proxy = [F(sum(max(a * a - b * b, 0) ** 2 for b in D), 16) for a in D]
c = cumulant(raw_moments(proxy, 20))
k = F(1271, 1000)


def kth(x, j):
    a, b = 0, 10**8
    assert b**j >= x
    while b - a > 1:
        m = (a + b) // 2
        if m**j >= x:
            b = m
        else:
            a = m
    return b


for m, target in [(1, 3549), (2, 4967), (3, 6062), (5, 7803), (80, 31057)]:
    density = rho ** (128 * m) if m != 80 else d * rho**1280
    data = repeat(c, 2, m)
    upper = min(
        (kth(250 * density * (4 * k * j) ** j * data[j], 2 * j), j)
        for j in range(1, 21)
    )
    assert upper[0] == target
    if m == 80:
        assert density * (4 * k * 6) ** 6 * data[6] / (target + 1) ** 12 + F(
            1, 2**76
        ) < F(1, 250)

profiles = [(9, 10, 1), (6, 4, 1), (2, 3, 1), (6, 2, 1), (8, 1, 2), (68, 1, 2)]
for bblm in (True, False):
    A = []
    for i, (n, m, h) in enumerate(profiles):
        z = moments(
            [
                x * h ** (2 * j) * (32 + 96 * 4**j) * 8 * m * F(1, h)
                for j, x in enumerate(c)
            ]
        )
        _, actual = setup(m, 5, h == 2)
        a = kth((20 * k) ** 5 * z[5] if i != 5 and bblm else actual[10], 10)
        A.append(a)
    S = sum(a * n for a, (n, m, h) in zip(A, profiles))
    t = kth(F(1001, 1000) * 260 * S**10, 10)
    assert t + 208 * 8 * 4816 == (9016873 if bblm else 8634694)
    for cost in (8 * 660, 3088):
        N = F(A[-1], S) * F(224 * cost * S, A[-1] * t) ** 10
        scale = max(
            F(1), 10 * d * 36 * N / 30537415881180805870269, N * 1000 / (3 * 2**75)
        )
        pay = F(1, 260) + F(140, 10**9) * (1 + scale) + F(1, 2**76) + 32 * d * N / 2**97
        assert pay < F(3849 if bblm else 3850, 10**6)
        if cost == 3088:
            assert scale == 1
        print(
            "208 images, BBLM flag, spectral cap, price in trillionths",
            bblm,
            cost,
            (pay * 10**12).__ceil__(),
        )

upper, price, tests, scale, fee = check(5, 260, 5)
assert upper == 8595011 and price < F(3845, 10**6) and scale == 1
print(
    "squared test",
    upper,
    upper + 92 * 8 * 14336,
    (price * 10**12).__ceil__(),
    [a for a, b, c, d in tests],
)


def masses(p, probs):
    z = [1 - p]
    return z + [p * x for x in probs]


for n in [1, 2, 3, 4]:
    for p in (F(0), F(1, 7), F(5, 9), F(1)):
        m = masses(p, [F(3, 7), F(4, 7)])
        outcomes = list(product(range(3), repeat=n))

        def val(w):
            return next((i * 3 + j + 1 for j, i in enumerate(w) if i), -1)

        J = F()
        for w in outcomes:
            mass = F(1)
            for x in w:
                mass *= m[x]
            J += (
                mass
                * sum(
                    m[y] * (val(w) - val(w[:i] + (y,) + w[i + 1 :])) ** 2
                    for i in range(n)
                    for y in range(3)
                )
                / 2
            )
        J2 = F(0)
        u, v = F(-1), F(1)
        for i in reversed(range(n)):
            a = (i + 4) * F(3, 7) + (i + 7) * F(4, 7)
            b = (i + 4) ** 2 * F(3, 7) + (i + 7) ** 2 * F(4, 7)
            J2 += (1 - p) ** i * (
                p * (b - a * a) + p * (1 - p) * (a * a - 2 * a * u + v)
            )
            u, v = p * a + (1 - p) * u, p * b + (1 - p) * v
        assert J == J2
print("index-dependent conditional retry formula verified")

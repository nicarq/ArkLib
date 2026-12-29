from fractions import Fraction as F
from math import comb, factorial

q = 2**32 - 99
Q = q**4
delta = F(1, 250)
v = 2**32
eta = F(99, v)
stop = F(2, 2**28672)
digit = list(range(-8, 8))
mean = F(sum(x**2 for x in digit), 16)
var = F(sum((x * x - mean) ** 2 for x in digit), 16)
assert (mean, var) == (F(43, 2), F(1513, 4))
assert (32 + 96 * 2) * mean == 4816
assert (32 + 96 * 4) * var == 157352


def lowvar(a, width):
    return a - eta * width**2


vp = lowvar(var, 64)
vh = lowvar(8 * var, 512)
assert vp > 378 and vh > 3025
L = -(8 * (v - 1) // 15)
R = 7 * (v - 1) // 15
assert R - L + 1 == v and R < (q - 1) // 2
assert L + 99 == R - q + 1
assert -R - 1 < L + 2 * 16**7
assert (
    8 * 7 * 225 * F(1, 15) + 4 * F(2, 16) * (7 * var + (64 - mean) ** 2)
) * v / q < 2 * vh
print("marginal variance minima", float(vp), float(vh))

assert sum(128**i for i in range(5)) < q // 2
active = [0, 64, 512, 704]
for i in active:
    assert set(range(11 * (i % 128), 11 * (i % 128 + 1))).isdisjoint(range(256, 640))
    assert all((11 * i + t) // 8 not in range(256, 640) for t in range(11))
    print("native label", i, "S1 slot", divmod(16768 + 11 * i, 256))
fixed = {6 * k // 256 for k in range(1, 2560) if k < 256 or k >= 640}
assert fixed == set(range(6)) | set(range(15, 60))
for r in fixed:
    assert any(
        6 * k // 256 == r and (6 * k + 5) // 256 == r
        for k in range(1, 2560)
        if k < 256 or k >= 640
    )
extra = {68, 87, 95}
assert {(16768 + 11 * i) // 256 for i in active[1:]} == extra
for i in active[1:]:
    r, c = divmod(16768 + 11 * i, 256)
    assert 1 <= c <= 245 and r > 65
    assert not any(
        (16768 + 11 * j + t) // 256 == r for j in active if j != i for t in range(11)
    )
early = fixed | extra
cells = {
    b: [
        (r, k)
        for r in sorted(early)
        for k in range(128)
        if (15808 + 128 * r + k) // 1024 == b
    ]
    for b in range(15, 30)
}
assert sum(map(len, cells.values())) == 54 * 128
assert all(not v or len(v) >= 64 for v in cells.values())
print("available physical T1 cells by S2 block", [(b, len(cells[b])) for b in cells])

choices = {}
for j in range(512):
    images = [u for u in range(300) if (3312 + 8 * u + j % 8) % 512 == j]
    assert len(images) in (4, 5)
    assert len({u % 10 for u in images}) == len(images)
    valid = [u for u in images if u % 10 >= 4 and (cells.get(u // 10) or u // 10 == 12)]
    assert valid
    chosen = max(valid, key=lambda u: len(cells.get(u // 10, [])))
    choices.setdefault(chosen // 10, []).append(j)
print("chosen columns by S2 block", [(b, len(a)) for b, a in choices.items()])
assert 12 in choices

d0 = F(v, q)
assert d0**128 < F(100001, 100000)
t1_bad = F(3, 2**4000)
assert F(v, q) ** 256 * F(1, 8**2048) < F(1, 2**4000)
prob_no_one = F(15, 16) ** (32 * 64)
prob_no_large = F(228, 256) ** (48 * 64)
assert sum(abs(a + b) >= 9 for a in digit for b in digit) >= 28
bad = d0**1024 * (prob_no_one + prob_no_large)
assert bad < F(1, 2**189)
assert bad + t1_bad + stop < F(1, 2**180)
prob_empty_plane = d0**128 * F(1, 16**128)
assert 2 * prob_empty_plane + t1_bad + stop < F(1, 2**170)
assert 24 * prob_empty_plane < 4 * bad
assert 24 * F(1, Q) + stop < F(1, 2**115)
support_t1 = 32 * F(15, 16) + 48 * (2 - F(15, 256) - F(16, 256))
assert support_t1 >= 120
s1 = 64 * (support_t1 - 128 * (d0**128 - 1 + t1_bad + stop))
s2 = 128 * (80 * (1 - d0 / 16 - F(11, Q)) - 128 * stop)
print("support lower bounds for T1 and E1", float(s1), float(s2))
assert s1 > 7679 and s2 > 9599
for m, s, D in [(64, s1, 1_680_000_000), (128, s2, 1_400_000_000)]:
    n = m * 128
    assert 2 * 416 * vp * s > D
    assert D > n * 224**2
    print(
        "m, lower sensitivity sum for chosen column after bits",
        m,
        (float(2 * 416 * vp * s) ** 0.5 - 224 * n**0.5) ** 2 / 2,
    )
print("actual benchmarks")
for m, s in [(64, s1), (128, s2)]:
    n = m * 128
    base = 2 * 416 * vp * s
    target = 300_000_000
    assert base > n * 224**2 + 2 * target
    assert (base - n * 224**2 - 2 * target) ** 2 > 8 * target * n * 224**2
    print(m, "column ES price >", target)
ncol = 12 * 14336
assert target > delta * ncol**2
assert 2 * target - delta * ncol**2 > 69000**2 / 10
assert 2 * 10 * target * F(27, 10) > 127000**2
assert 416 * vp * (1 - F(1, 2**115)) > 396**2
assert 32 * 2 * 13 * (396 - 112) > ncol

nsum = 300 * 8 * 14336
S = sum(128 * len(z) for z in cells.values())
supp = sum(len(z) for z in cells.values()) * support_t1 - S * (
    d0**128 - 1 + 16 * bad + t1_bad + stop
)
es_all = 6 * 416 * vh * supp
print("T2 ES price", float(es_all), "budget at cap", float(delta * nsum**2))
assert es_all > 6_250_000_000_000
assert supp > 830000
assert es_all > delta * nsum**2
assert 2 * es_all - delta * nsum**2 > 8_800_000**2 / 10
assert 2 * 10 * F(27, 10) * es_all > 18_000_000**2
g2 = 6 * 416 * vh * sum(1 for a in cells.values() if a) * (1 - 16 * bad - t1_bad - stop)
assert g2 > 9400**2
print("BKZ residual norm lower", float(g2) ** 0.5)
assert 32 * 19 * 9400 * 10 > nsum


def convolution(a, b):
    return [
        sum(comb(k, j) * a[j] * b[k - j] for j in range(k + 1)) for k in range(len(a))
    ]


def repeat(a, n):
    acc = [1] + [0] * (len(a) - 1)
    while n:
        if n % 2:
            acc = convolution(acc, a)
        a = convolution(a, a)
        n //= 2
    return acc


def root(x, k):
    a = 0
    b = 1
    while b**k < x:
        b *= 2
    while a + 1 < b:
        c = (a + b) // 2
        if c**k >= x:
            b = c
        else:
            a = c
    return b


def exp_lb(x, k=40):
    return sum(x**j / factorial(j) for j in range(k + 1))


assert F(1, 2) * F(1, 1 - 1 / exp_lb(F(1, 2))) < F(1271, 1000)
assert sum(F(1, factorial(j)) for j in range(5)) > F(27, 10)
assert sum(F(1, factorial(j)) for j in range(5)) + F(1, 100) < 3
assert 3**5 < 250
order = 20
L0 = F(1000421, 1000000)
k = F(1271, 1000)
for m in [1, 2, 3, 5, 80]:
    factor = d0 ** (128 * m if m < 80 else 1280) * (L0 if m == 80 else 1)
    base = [sum(max(a * a - b * b, 0) ** 2 for b in digit) for a in digit]
    moments = [F(sum(j**r for j in base), 16 ** (1 + r)) for r in range(order + 1)]
    big = [a * 4**r for r, a in enumerate(moments)]
    plus = convolution(repeat(moments, 32 * m), repeat(big, 96 * m))
    assert plus[1] == 157352 * m
    es = root(factor * plus[1] * 250, 2)
    candidates = [
        (root(factor * (4 * k * a) ** a * plus[a] * 250, 2 * a), 2 * a)
        for a in range(1, order + 1)
    ]
    bblm = min(candidates)
    bkz = min(
        (
            root(factor * 2 * (4 * k * a * 128 * m * (2 * 85) ** 2) ** a * 250, 2 * a),
            2 * a,
        )
        for a in range(1, order + 1)
    )
    warnke = root(2 * 416 * m * 64**2 * F(553, 100), 2)
    assert exp_lb(F(553, 100)) > factor * 250
    print(
        "m, delta=.004 thresholds above 4816*m, ES, BBLM, BKZ, Warnke",
        m,
        es,
        bblm,
        bkz,
        warnke,
    )
    if m == 80:
        t, p = bblm
        assert (
            factor * (2 * k * p) ** (p // 2) * plus[p // 2] / (t + 1) ** p + F(1, 2**76)
            < delta
        )
        print("nine-block BBLM bound", 9 * (4816 * m + t + 1))
        assert d0**1280 * L0 < F(1001, 1000)
    if m == 1:
        assert bblm[0] < 3600


def positive_proxy(m, half):
    size = m * 8
    a = 16 if half else 32
    b = 48 if half else 96
    scale = 2 if half else 1
    amp = [F(sum((x * x - mean) ** r for x in digit), 16) * scale**r for r in range(13)]
    amp2 = [u * 2**r for r, u in enumerate(amp)]
    plain = convolution(repeat(amp, a * size), repeat(amp2, b * size))
    first = [h * scale ** (2 * r) for r, h in enumerate(moments[:7])]
    second = [h * 4**r for r, h in enumerate(first)]
    val = convolution(repeat(first, a * size), repeat(second, b * size))
    return plain, val


profiles = [(9, 10, 0), (6, 4, 0), (2, 3, 0), (6, 2, 0), (8, 1, 1), (68, 1, 1)]
assert sum(m * r for r, m, _ in profiles) == 208
assert sum(m * r for r, m, _ in profiles[:4]) == 132
assert min(
    F(x, 46095619198) for x in [84296800 * 2, 162804297, 336818195, 87289022 * 2]
) > F(3, 1000)


def budget(p, bblm):
    row = []
    for i, (count, m, half) in enumerate(profiles):
        exact, proxy = positive_proxy(m, half)
        A = exact[p] if i == 5 or not bblm else (2 * k * p) ** (p // 2) * proxy[p // 2]
        row.append(root(A, p))
    D = sum(count * x for (count, _, _), x in zip(profiles, row))
    cutoff = root(F(1001, 1000) * D**p * 260, p)
    norm = F(row[5], D) * (F(D * 224 * 8 * 660, cutoff * row[5])) ** p
    t = max(
        F(1), 10 * L0 * 36 * norm / 30537415881180805870269, norm / (2**75 * F(3, 1000))
    )
    payment = F(140, 10**9) * (1 + t) + F(1, 2**76) + 32 * L0 * norm / 2**97
    total = F(1, 260) + payment
    print("208", bblm, p, row, cutoff + 208 * 8 * 4816, float(t), float(total))
    return cutoff + 208 * 8 * 4816, total


d, mass = budget(10, True)
assert d == 9016873 and mass < F(3849, 10**6)
d, mass = budget(10, False)
assert d == 8634694 and mass < F(3850, 10**6)
all_threshold = d + 92 * 8 * 14336
print("full T2 threshold", all_threshold)
assert 6 * 12 * 224 * (8 * mean - eta * 512) * (1 - t1_bad - 16 * bad - stop) > 2700000
assert all_threshold - 2700000 < 18000000

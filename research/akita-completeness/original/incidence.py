import re
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

table_path = Path(__file__).with_name("Roots.lean")
C = list(
    map(
        int, re.findall("-?[0-9]+", table_path.read_text().split("#[")[1].split("]")[0])
    )
)
assert len(C) == 256
S = 2**48
epsilon = F(351, S)
squared_span = 26 * epsilon
min_distance = F("7e-6")
max_offset = F("1.625e-11") / min_distance
assert 13 - epsilon > F("12.9999") and squared_span < F("3.25e-11")
assert (13 - epsilon) ** 2 - 16 - max_offset**2 > F("12.3") ** 2
assert (squared_span + max_offset**2) / F("24.6") < F("2e-12")
assert F(8, S) < (1 - 1 / F("1.0001")) / 2**17
assert min_distance < 1 / (F("1.0001") * 2**17)
assert F(".019") * F(".09") > min_distance


def pt(x, k):
    return sum(C[4 * (j + k) % 256] for j in x), sum(
        C[(64 - 4 * (j + k)) % 256] for j in x
    )


def normalize(x):
    return max(range(64), key=lambda k: pt(x, k)[0])


def reps():
    for a, b, c in combinations(range(1, 64), 3):
        x = 0, a, b, c
        if len({t % 32 for t in x}) < 4:
            continue
        if min(tuple(sorted((i - j) % 64 for i in x)) for j in x) != x:
            continue
        yield x, normalize(x)


N = 8990
q = list(reps())
assert len(q) == N and N * 64 == 16 * comb(32, 4)
T = 10**6


def up(x):
    return -(-x.numerator // x.denominator)


def Fval(u):
    return 6 * 27**3 * (1 / (F("12.9999") - u) ** 6 + 1 / F("12.3") ** 6)


f = g = 0
for x, k in q:
    a, b = pt(x, k)
    d = isqrt(a * a + b * b)
    assert d - 6 >= F(".019") * S and 1000 * (abs(b) + 4) <= 50 * (a - 4)
    rlo = F((d - 6) * T // S, T)
    rhi = F((d + 7) * T // S + 1, T)
    f += up(T * Fval(rhi))
    g += up(T * Fval(rhi) / rlo)
f = F(f, T * N)
g = F(g, T * N)
print("F, F/r", float(f), float(g), float(Fval(4)))
assert f <= F(".103") and g <= F(".071") and Fval(4) <= F(".257")
angular = 0
for k in range(2, 63):
    s = F(isqrt((S - C[4 * k]) ** 2 + C[(64 - 4 * k) % 256] ** 2) - 2, S) - F(".102")
    assert s > F(".09")
    angular += F(up(T / s), T)
print("angular", float(angular / 64))
assert angular / 64 <= F("1.39")
radii = [2, 3, 5, 7, 10, 13, 17]


def proximity(d):
    def cell(x, k):
        a, b = pt(x, k)
        return a * 2**d // S, b * 2**d // S

    counts = Counter(cell(x, k + i) for x, k in q for i in [-1, 0, 1])
    ans = 0
    for x, k in q:
        u, v = cell(x, k)
        ans += sum(counts[u + i, v + j] for i, j in product(range(-1, 2), repeat=2)) - 1
    print("close", d, ans)
    return F(ans, 64 * N * N)


close = list(map(proximity, radii))
assert close[-1] == 0
assert N * 64 == 575360
near = F(3, 64) * F(".103") * 2 ** radii[0]
near += sum(v * 2**b * F(".257") for v, b in zip(close, radii[1:]))
near *= F("1.0001")
total = near + F("1.39") * F(".071")
print("near, total", float(near), float(total))
assert near < F(".094") and total < F(".20")


def separation(e):
    return F(isqrt((10**32 * 15**15) // ((e - 2) * 16) ** 15), 10**16)


def bound(a, h):
    if a >= 21:
        return F(1)
    y = min(14, a)
    M = 2**y * comb(32 - a + y, y)
    L = 16 * comb(32 - h, 4)

    def variance(e):
        d = separation(e)
        assert d > F("2e-12")
        w = F("3.3e-11") / (d - F("2e-12"))
        return (F(".103") + w * F(".20") * F(64 * N, L)) * (e // (e - 2 * y)) / M

    V = min(variance(e) for e in range(2 * y + 2, 34, 2))
    return F(2 * 27**2, L) / F("8.99") ** 4 + F(
        isqrt((10**30 * V.numerator) // V.denominator) + 1, 10**15
    )


weights = Counter()
for a, b, c in product(range(32), repeat=3):
    d = 31 - a - b - c
    if d < 0:
        continue
    a1, *rest = sorted([a, b, c, d], reverse=True)
    h = min([v for v in rest if v >= 4], default=4) - 4
    assert a1 >= 21 or h + 4 in rest
    weights[a1, h] += comb(32, a) * comb(32, b) * comb(32, c) * comb(32, d)
assert sum(weights.values()) == comb(128, 31)
u = sum(w * bound(a, h) for (a, h), w in weights.items()) / comb(128, 31)
print("bound", float(u))
assert u < F("5.697e-6")

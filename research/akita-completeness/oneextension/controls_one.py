from collections import Counter
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
from random import Random

from incidence_one import ATOMS, incidences, maps, test_size
from spectrum_one import GRID, UNIT, Q, coefficient, prefix_sums, root


def trig(k):
    pi = D("3.141592653589793238462643383279502884197169399375105820974")
    x = 2 * pi * ((k + Q // 2) % Q - Q // 2) / Q
    v = D(1)
    a, b = D(1), D(0)
    for j in range(1, 90):
        v = v * x / j
        if j % 2:
            b += v * (-1) ** (j // 2)
        else:
            a += v * (-1) ** (j // 2)
    return a, b


def amplitude(a, b):
    return (a * a + b * b).sqrt()


def product2(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[1] * y[0] + x[0] * y[1])


def difference(x, y):
    return x[0] - y[0], x[1] - y[1]


def direct(d, u):
    h = 16**d
    one = (D(1), D(0))
    top = (D(0), D(0))
    for j, v in ((0, 85), (1, -200), (2, 119), (16, -85), (17, 136), (18, -55)):
        a, b = trig(h * u * j)
        top = top[0] + a * v, top[1] + b * v
    top = product2(top, difference(one, trig(99 * u)))
    den = product2(difference(one, trig(u)), difference(one, trig(16 * h * u)))
    den = product2(den, difference(one, trig(h * u)))
    den = product2(den, difference(one, trig(h * u)))
    return amplitude(*top) / (2 * Q * amplitude(*den))


def spectral_controls():
    rng = Random(1317)
    total = 0
    with localcontext() as ctx:
        ctx.prec = 64
        for d in range(8):
            for u in (
                1,
                Q // 2,
                Q - 1,
                *(rng.randrange(1, Q) for _ in range(6)),
                *(max(1, Q * i // 16 ** (d + 1)) for i in range(1, 13)),
            ):
                a, b = root(u)
                err = difference((D(a) / UNIT, D(b) / UNIT), trig(u))
                assert amplitude(*err) < D(32 * Q) / UNIT
                expected = max(D(0), direct(d, u) - D(99 * 43) / Q)
                value = D(coefficient(d, u)) / GRID
                assert value <= expected + D("1e-25")
                assert expected - value < D("2e-11")
                total += 1
    for n in (1, 2, 7, 13, 32):
        a = sorted([rng.randrange(1, 23) for _ in range(n)], reverse=True)
        pairs = sorted([x * y for x, y in product(a, repeat=2)], reverse=True)
        for k in range(1, n * n + 1):
            x, y = prefix_sums(a, k)
            assert x == sum(pairs[:k]) and y == sum(i * i for i in pairs[:k])
    print(
        total,
        "direct frequency checks with the third difference, all toy tensor thresholds",
    )


def lane_controls():
    for source in range(2):
        tables = maps(("even", "odd")[source])
        for m in range(4):
            logical = [int(k == 2 * m + source) for k in range(8)]
            packed = logical[:]
            for c in range(1, 4):
                packed[c] = logical[c] + logical[8 - c]
                packed[8 - c] = logical[8 - c] - logical[c]
            for t in range(4):
                row = [0] * 8
                for k, x in enumerate(packed):
                    for off in {t, -t}:
                        row[(k + off) % 8] += x * (1 if 0 <= k + off < 8 else -1)
                assert row == [matrix[t][m] for matrix in tables]
    for p in range(1, 41):
        u = p // (p & -p)
        if u > 9:
            continue
        g = gcd(6 * p, 256)
        for choice in (0, 32):
            starts = {
                256 * b % (6 * p) for b in range(choice, 32 if not choice else 60)
            }
            assert starts == set(range(0, 6 * p, g))
        v = [((11 * i + 23) % 8) - 4 for i in range(g)]
        low = [v[6 * j % g] + 8 * v[(6 * j + 1) % g] for j in range(p)]
        step = next(k for k in range(p) if 6 * k % g == 2 % g)
        for j in range(p):
            z = sum(v[(6 * j + d) % g] * 8**d for d in range(6))
            assert (
                z == low[j] + 64 * low[(j + step) % p] + 4096 * low[(j + 2 * step) % p]
            )
    print("packed matrices, all rotations and the six-digit cycle identity")


def assignment_weights(groups):
    k = max(groups) + 1
    total = 0
    for light in product((0, 1), repeat=k):
        available = [12, 4]
        n = 1
        for a in light:
            n *= available[a]
            available[a] -= 1
        n *= 2 ** sum(1 - light[g] for g in groups)
        total += n
    return total


def check_counts():
    for r in (2, 3, 4):
        totals = [0, 0, F()]
        for g in product(range(r), repeat=r):
            if list(dict.fromkeys(g)) != list(range(max(g) + 1)):
                continue
            weight = assignment_weights(g)
            for js in product(range(8), repeat=r):
                labels = list(zip(g, js, strict=True))
                sites = set(labels)
                if len(sites) == 1:
                    continue
                live = {x for x in sites if labels.count(x) == 1}
                guaranteed = any(
                    i % 2 != j % 2 and a != b
                    for (a, i), (b, j) in combinations(live, 2)
                )
                if len(live) == len(sites) == 2:
                    guaranteed |= len({j % 2 for a, j in live}) == 2
                assert test_size(Counter(labels)) == 2 + 2 * int(guaranteed)
                totals[int(guaranteed)] += weight
                if r < 3:
                    continue
                k = len(sites)
                for address in set(g):
                    k -= max(0, sum(a == address for a, j in sites) - 2)
                if len({j % 2 for j in js}) == 1:
                    totals[2] += weight * 16 * 32 ** (k - 1) * ATOMS[2 * (k - 1)]
                else:
                    totals[2] += weight * ATOMS[min(6, 2 * k)]
        assert tuple(F(x, 224**r) for x in totals) == incidences(r)
    print("independent weighted incidence with four light and twelve heavy groups")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    spectral_controls()
    lane_controls()
    check_counts()

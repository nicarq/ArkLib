from math import comb, gcd
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from functools import cache
from bridge_checks import bridge, miss
from pathlib import Path
import os
import sys

src = Path(os.environ["SRC"])
sys.path.insert(0, str(src / "fewlanes"))


import mask_law as m
from incidence import candidates, distinct, layer_counts, maps, partitions
import json

Q = 2**32 - 99
OUTER = F(251, 250)
LEVELS = [(352, 56), (448, 98)]
rho = F(1, 50)


def order(n):
    return next(j for j in range(1, n + 1) if (pow(Q, j, n) - 1) % n == 0)


def periods():
    assert all(Q % k for k in range(2, 65536))
    assert order(4096) == 1024
    checked = set()
    for p in (*range(1, 11), 12, 14, 16, 18, 20, 24, 28, 32, 36, 40):
        k = p & -p
        g = 2 * k
        length = 6 * p // g
        assert g == gcd(256, 6 * p) == gcd(1024, 6 * p)
        assert (
            length in (3, 9, 15, 21, 27) and 6 * p + 11 <= 256 and gcd(6 * p, 11) == 1
        )
        for n in range(1, length + 1):
            if length % n or n == 5:
                continue
            phi = sum(gcd(j, n) == 1 for j in range(1, n + 1))
            assert phi >= 6 or n in (1, 3)
            f = order(n)
            h = gcd(1024, f)
            assert order(4 * h) == h and gcd(n, 4 * h) == 1
            assert gcd(1024 // h, f // h) == 1
            classes = (max(phi - 5, 1) + f // h - 1) // (f // h)
            mean = F(16 * 2 * h * length**2, phi)
            assert mean ** (h * phi) < Q ** (f * classes)
            checked.add((length, n, f, h, 2 * h * phi, classes, str(mean)))
        if length == 15:
            assert any((6 * j - 2) % (5 * g) == 0 for j in range(p))
        else:
            assert all(
                n in (1, 3) or sum(gcd(j, n) == 1 for j in range(n)) >= 6
                for n in range(1, length + 1)
                if length % n == 0
            )
    for row in sorted(checked):
        print("length order extension intersection degree ideals mean square", *row)
    assert 31 * 127 < 4031 and 60 - 2 * 32 == -4
    assert 60 * 16 - 4 * 16 * 15 == 0
    assert F(61 * 16, 2**60) + miss(175, 60) < F(1, 2**50)
    assert F(61, 2**60) + miss(175, 60) < F(1, 2**53)
    assert next(k for k in range(1, 128) if pow(7, k, 128) == 1) == 16
    assert next(k for k in range(1, 128) if pow(3, k, 128) == 1) == 32
    assert F(1, 3) ** 32 * (1 + F(2, 2**320)) ** 32 < F(1, 2**50)
    assert (F(1, 7) * (1 + 6 * F(91, 100) ** 320)) ** 16 < F(1, 2**43)
    x = F(3141, 7000)
    assert 1 - x**2 / 2 + x**4 / 24 < F(91, 100)
    w = sum(128**j for j in range(5))
    assert 7 * w < Q // 2 < 8 * w
    assert all((5 * d) % 63 for d in range(-7, 8) if d)
    print("twenty periods, including the order-five difference test")


def support():
    assert (comb(64, 31) * comb(33, 10)).bit_length() - 1 == 87
    full = m.SHELL // comb(64, 31)
    assert F(full * comb(63, 30), m.SHELL) > F(484, 1000)
    assert min(m.twos(j) for j in range(64)) > F(133, 1000)
    assert comb(31, 10) <= full
    assert F(2 * comb(62, 30) * comb(30, 10), m.SHELL) > F(175, 1000)
    a, b = LEVELS[0]
    low = 64 * (miss(484, a + 4) + miss(133, b)) + 64**4 * miss(175, 4)
    rotation_loss = F(1, 2**50)
    poly = F(256 * 33 * 12, Q**4)
    assert 0 < (16**8 - 1) // 15 < Q
    all_losses = OUTER * (
        low
        + rotation_loss
        + poly
        + F(1, 2**504)
        + F(1, 2**53)
        + F(1, 2**50)
        + F(1, 2**43)
        + F(1, 2**84)
    )
    print(
        "support and exchange loss",
        float(low),
        "early selection reserve used",
        float(all_losses),
    )
    assert all_losses < F(1, 2**39)
    rates = [F(2352, 10**5), F(1975, 10**5)]
    for (a, b), c in zip(LEVELS, rates, strict=True):
        p1, p2 = bridge(a, b, 64)
        print(
            "units twos",
            a,
            b,
            "one",
            float(p1),
            "two",
            float(p2),
            "ceiling per variable",
            float(c),
        )
        assert p1 < c and p2 < c * c
    a, b = LEVELS[1]
    fail = 6 * (miss(484, a + 4) + miss(133, b))
    print("higher threshold failure", float(fail))
    for n in range(1, 5):
        bound = rates[1] ** n + fail * (rates[0] ** n - rates[1] ** n)
        assert bound <= rho**n
        print("pivots", n, "ratio to (1/50)^n", float(bound / rho**n))


def digits(v, n):
    out = []
    for _ in range(n):
        d = (v + 4) % 8 - 4
        out.append(d)
        v = (v - d) // 8
    return tuple(out)


def check_digits():
    for d in range(-64, 64):
        if d == 0:
            continue
        z = (abs(d) & -abs(d)).bit_length() - 1
        s, w = divmod(z, 3)
        assert 0 <= s <= 2
        mod = 2 ** (8 - w)
        assert mod % 64 == 0
        assert len({digits(2 * d * t, 6)[s : s + 3] for t in range(mod)}) == mod
        assert (2 * d * mod) % 8 ** (s + 3) == 0
    assert max(sum(map(abs, row)) for mat in maps("twin") for row in mat) == 4
    assert 24 * 16**4 < Q
    print("all nonzero balanced coefficients checked")
    for k in range(1, 5):
        counts = Counter()
        for indices in combinations(range(8), k):
            counts.update(layer_counts("twin", indices))
        assert min(counts) >= 2 and max(counts) <= 4
        print("projective rank counts", k, sorted(counts.items()))


@cache
def cost(indices, others):
    return min(
        1,
        sum(
            F(mult * 8**others) * rho**n
            for n, mult in layer_counts("twin", indices).items()
        ),
    )


@cache
def estimate(r, limit):
    total = diag = weight = 0
    for groups in partitions(r):
        w = distinct(tuple(sorted(Counter(groups).values())))
        for js in product(range(8), repeat=r):
            options = candidates("twin", groups, js)
            fee = min((cost(ids, min(c, limit)) for ids, c in options), default=0)
            total += w * fee
            weight += w
            if r == 4 and groups[0] == groups[1] and js[0] == js[1]:
                diag += w * fee
    assert weight == 224**r
    return F(total, weight), F(diag, weight)


def errors():
    b, c, d = (estimate(r, r - 1)[0] for r in (2, 3, 4))
    f = estimate(3, 1)[0]
    g, e = estimate(4, 2)
    print("incidences", *(float(x) for x in (b, c, d, f, g, e)))
    out = (
        F(),
        F(),
        381 * b + F(1, 1000),
        5220 * c + 8780 * f + F(1, 50),
        72000 * d + 73000 * g + 188000 * (b + e) + 1,
    )
    print("errors", *(float(x) for x in out))
    return out


if __name__ == "__main__":
    periods()
    support()
    check_digits()
    out = errors()
    Path("bias.json").write_text(json.dumps([str(z) for z in out]))

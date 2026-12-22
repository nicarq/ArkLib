import json
from collections import Counter, defaultdict
from math import ceil, comb, isqrt
from fractions import Fraction as F
from functools import cache
from lowprofile import SEL
from spancount import moments, subset
from fixed_parity import curves, check_curves
from conditional import CENTERS, SCALE


def verify_offsets():
    tab = json.load(open("parity_odd.json"))
    check_curves(tab)
    target = [[[0] * 32 for _ in range(9)] for _ in range(2)]

    @cache
    def one(x, m):
        h = Counter()
        for j in range(m + 1):
            h[((2 * j - m) * x) % 16] += comb(m, j)
        return h

    def collect(x, h, mix):
        for m in range(32 - h):
            a = Counter()
            for u, v in mix.items():
                for w, z in one(x, m).items():
                    a[(u + w) % 16] += v * z
            r = h + m
            if x < 7:
                collect(x + 2, r, a)
                continue
            assert sum(a.values()) == 2**r
            for k in range(9):
                g = target[k % 2]
                c = [0] * 9
                for u, v in a.items():
                    c[abs((u + k + 8) % 16 - 8)] += v
                mass = amount = 0
                for j in range(8, 0, -1):
                    mass += c[j]
                    amount += j * j * c[j]
                    g[j - 1][r] = max(g[j - 1][r], amount - (j - 1) ** 2 * mass)

    collect(1, 0, {0: 1})
    assert target == tab
    print(
        "verified 576 offset maxima by binomial cyclic convolutions and sign symmetry"
    )


def verify_packing():
    for k in range(16):
        for a in range(6):
            if 16 <= (8 * k - 16 * a) % 128 <= 104:
                break
        else:
            raise AssertionError
        for b in range(2, 8):
            assert 152 + (6 + b) // 8 == 153
    for n, h in [(126, 31), (122, 30), (121, 29), (114, 28)]:
        for i in range(128):
            c = sum(2 - int((i + j) % 4 == 0) for j in range(n, 128))
            assert c <= 2 * (128 - n) - (128 - n) // 4
    for u in range(9):
        for v in range(max(0, u - 1), 8):
            rem1 = sum(not (u <= i // 16 <= v) for i in range(0, 128, 4))
            rem2 = sum(
                not (u <= (4 * i + j) // 16 <= (4 * i + 68 - j) // 16 <= v)
                for i in range(16)
                for j in [1, 2, 3]
            )
            free = 128 - rem1 - 2 * rem2
            m = {(0, 0): 1}
            for n in range(13):
                assert sum(m.values()) == 128**n and F(
                    m.get((0, 0), 0), 128**n
                ) == subset(u, v, n)
                t = defaultdict(int)
                for (i, j), c in m.items():
                    if free:
                        t[i, j] += free * c
                    if i:
                        t[i - 1, j] += i * c
                    if rem1 > i:
                        t[i + 1, j] += (rem1 - i) * c
                    if j:
                        t[i, j - 1] += 2 * j * c
                    if rem2 > j:
                        t[i, j + 1] += 2 * (rem2 - j) * c
                m = t
    print(
        "verified interval parity masses through degree 12 by independent readout recursion"
    )
    print(
        "verified same side for alternate all-eight bit chunks and every shift weight"
    )


def verify_prices():
    poly = json.load(open("conditional.json"))
    assert len(poly) == 3
    tab = curves()
    assert len(tab) == 9 and all(len(row) == 129 for row in tab)
    goals = tab[:]
    for t in CENTERS:
        goals.extend([[max(0, x - t) ** k for x in tab[0]] for k in [1, 2]])
        goals.append([int(x > t) for x in tab[0]])
    for case, (rows, mu) in enumerate(zip(poly, moments(12))):
        assert len(rows) == len(goals) == 36
        prices = []
        for c, b in zip(rows, goals):
            assert len(c) == len(mu) == 13 and min(c[1:]) >= 0
            for H, w in enumerate(b):
                total = sum(x * (64 - H) ** k * 64 ** (12 - k) for k, x in enumerate(c))
                assert total >= SCALE * w * 64**12
            prices.append(sum(x * y for x, y in zip(c, mu)) / SCALE)
        row = [ceil(x) for x in prices[:9]]
        delta = [F(row[i] - row[i + 1], 224 * (2 * i + 1)) for i in range(8)]
        assert (
            1 >= max(delta) and min(delta) >= 0 and delta == sorted(delta, reverse=True)
        )
        assert row[-1] == 0
        print("class", case, "raw hinges", row)
        print("raw ceilings in 1e-5", [ceil(x * 10**5) for x in prices[:9]])
        print(
            "conditional mean, center, raw then selected hinge, positive norm, tail in millionths"
        )
        for i, t in enumerate(CENTERS):
            h, v, p = prices[9 + 3 * i : 12 + 3 * i]
            print(
                t,
                *[
                    value
                    for s in [1, SEL]
                    for value in [
                        ceil(h * s),
                        isqrt(ceil(v * s) - 1) + 1,
                        min(10**6, ceil(p * s * 10**6)),
                    ]
                ],
            )
        assert (
            row
            == [
                [6906, 6688, 6069, 5114, 3919, 2622, 1398, 454, 0],
                [7148, 6930, 6311, 5358, 4162, 2854, 1597, 581, 0],
                [7737, 7519, 6898, 5936, 4716, 3357, 2005, 829, 0],
            ][case]
        )
    print("verified all 13932 polynomial comparisons and 108 integrated prices")


if __name__ == "__main__":
    verify_packing()
    verify_offsets()
    verify_prices()

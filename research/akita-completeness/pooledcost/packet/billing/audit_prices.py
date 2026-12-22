import json
import sys
from bisect import bisect_right
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate, pairwise
from math import ceil
from pathlib import Path

from classes import profile
from endpoints import D
from guide import cv
from levels import COUNTS, DECREASE, RANGE
from packfit import moments, points
from settle import angular, guides, offers

assert __debug__
M = 10**9
L = 896


def upper(a, b):
    return -(-a // b)


def align(X, Y):
    u, v = ([0, *accumulate(w for w, x in Z)] for Z in (X, Y))
    assert u[-1] == v[-1] == M
    knots = sorted(set(u + v))
    pairs = [
        (j - i, X[bisect_right(u, i) - 1][1], Y[bisect_right(v, i) - 1][1])
        for i, j in pairwise(knots)
    ]
    cross = [
        max([y for w, x, y in pairs if x < t] or [Y[-1][1]])
        for t in range(L, 33 * L, L)
    ]
    for r, y in enumerate(cross, 1):
        assert all(a >= y if x >= r * L else a <= y for w, x, a in pairs)
    return pairs, cross


def recompute(data, Y, G, P, j, sl, rate, use, ceiling):
    X, cuts = data
    pairs, cross = align(X, Y)
    groups = [[] for i in range(32)]
    for tag, gap in cuts:
        w = profile(tag)
        terms = [(i, a) for i, a in enumerate(w) if a]
        groups[terms[0][0]].append((terms, gap))
    m = cv.COPIES[j]
    g = G[j // 2]

    def level(e):
        h, r = divmod(e, 50)
        return 50 * g[h] + r * (g[h + 1] - g[h])

    def phi(e):
        a = level(e)
        return max(a, level(e + 14336) - 50 * 14336 * rate) if use else a

    @cache
    def end(e):
        z = cv.BITS[j] + m * (e + 1) - 1
        value = sum(w * phi(z + x + y) for w, x, y in pairs)
        d = [phi(z + y + (r + 1) * L) - phi(z + y + r * L) for r, y in enumerate(cross)]
        assert all(0 <= a <= b <= 14246000 * L * 50 for a, b in pairwise(d))
        if e in (0, 8192, 14336):
            A = [0, *accumulate(d)]
            for w, x, y in pairs:
                B = max(phi(z + y + r * L) - a for r, a in enumerate(A))
                assert phi(z + x + y) == A[x // L] + B
        bonus = [0] * 33
        for i in range(31, 0, -1):
            bonus[i] = max(
                [bonus[i + 1]]
                + [
                    bonus[q[-1][0] + 1]
                    + gap * min((d[t] - d[t - 1]) // a for t, a in q)
                    for q, gap in groups[i]
                ]
            )
        return upper(value * L - bonus[1], L * 50 * M)

    def debit(e):
        return sl * m * (P[j][e] - 1)

    def descend(lo, hi):
        d = hi - lo
        v = max(
            16 * ((hi - e) * end(lo) + (e - lo) * end(hi)) - d * debit(e)
            for e in range(lo, hi + 1)
        )
        if v <= 16 * ceiling * d:
            return upper(v, d)
        if d == 64:
            return upper(v, d)
        t = (lo + hi) // 128 * 64
        return max(descend(lo, t), descend(t, hi))

    return upper(descend(0, 14336), 16)


def chords(sl):
    G, P = guides()
    assert tuple(cv.BITS) == (0, 224, 224, 0) and tuple(cv.COPIES) == (5, 4, 5, 5)
    assert (
        sum((r[0] - 1) * s * w for r, s, w in zip(P, cv.COPIES, cv.BANDS)) * sl
        <= 62000000000 * 16
    )
    assert max(map(max, P)) * 128 * 5 < 2**62
    assert max(map(max, G)) * 50 < 2**63
    assert max(map(max, P)) * 14336 < 2**63
    assert max(map(max, G)) * 50 * M * L * 256 < 2**127
    targets = {
        "endpoint": {
            (-1, 0, 259000): 0,
            (7, 5, 273000): 0,
            (63, D, 380000): 600,
            (66, D, 480000): 15000,
            (67, 1, 0): 0,
            (87, D, 695000): 220000,
        },
        "angles": {
            (65, 24, -380000): 2500,
            (55, 32, 0): 0,
            (64, 24, 380000): 10000,
            (48, 22, -695000): 20000,
            (103, 20, 595000): 15000,
            (70, 0, -588000): 5000,
        },
    }
    tables = json.loads(Path("class-table.json").read_text())
    total = 0
    for tag, need in targets.items():
        data = {}
        for line in Path(tag + ".out").read_text().splitlines():
            n, t, h, s, m, *row = map(int, line.split())
            assert sl == s
            if need.get((n, t, h)) == m:
                data[n, t, h] = row
        assert data.keys() == need.keys(), (need.keys() - data.keys(), tag)
        for n, t, h, flag, Y in offers(tag):
            if (n, t, h) not in need:
                continue
            rate = need[n, t, h]
            r = data.pop((n, t, h))
            for j, expect in enumerate(r):
                raw = max(
                    recompute(profile, Y, G, P, j, sl, rate, flag, expect)
                    for profile in tables
                )
                assert raw <= expect, (tag, n, t, h, rate, j, raw, expect)
                total += 1
        assert not data
    print("integer chord checks", total, "profiles per price", len(tables))


def prices(sl):
    D = 64**12
    mu = moments()
    db = angular(sl)
    total = slots = 0
    for h in RANGE[1:]:
        for s, j, ready, k, label, m, b, x, rule in json.loads(
            Path("prices" + str(h) + ".json").read_text()
        ):
            assert s == sl and label == "branch" and ready == 0
            top, *powers, a, c, u, v = rule
            assert b == u + v and min(*powers, a, c, u, v) >= 0
            means = mu[:2] if k == 0 else mu[2:]
            assert (
                max(
                    ceil(
                        Q(top, D)
                        + sum(
                            t * w for t, w in zip([*powers, a, c], r[1:], strict=True)
                        )
                    )
                    for r in means
                )
                == x + v * COUNTS.get(h, 0) * DECREASE
            )
            for n in range(129):
                base = top + sum(
                    (64 - n) ** i * 64 ** (12 - i) * t for i, t in enumerate(powers, 1)
                )
                for z in range(129 - n):
                    C = 128 - n - 2 * z
                    p = base + (a * C * 128 + c * C * C) * (D // 16384)
                    for f in points(h):
                        assert (
                            p + (abs(f) * u + max(0, f) * v) * D
                            >= db[f, j, m, n][z] * D
                        )
                        slots += 1
            total += 1
    print("coefficient offers", total, "physical vertex checks", slots)


if __name__ == "__main__":
    s = int(sys.argv[1])
    chords(s)
    prices(s)

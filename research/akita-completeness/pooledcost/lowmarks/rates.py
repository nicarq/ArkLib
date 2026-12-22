from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, floor

import counts as C
from counts import B
from marks import Hprofile, floor_gain, partial


def window():
    bystart = []
    for j in range(128):
        a = 0
        fixed = set()
        for n, k in C.layers():
            w = {(j + t) % 128 for t in range(8)}
            if not w & fixed:
                a += comb(n - sum(t < n for t in w), k)
            fixed.add(n)
        bystart.append(F(a, B))
    print(
        "8-window miss (local,group)",
        float(max(bystart)),
        float(max(sum(bystart[j::8]) / 16 for j in range(8))),
    )
    return bystart


special = sorted({n for n, k in C.L})


def compact(i):
    return next((2 * j - (i < e) for j, e in enumerate(special) if i <= e), 12)


POS = [compact(i) for i in range(128)]


@lru_cache(None)
def pattern(free, miss):
    t = 0
    fixed = set()
    for n, k in C.L:
        x = compact(n)
        if all(a < x or a in fixed for a in free) and not fixed.intersection(miss):
            u = sum(a < x for a in free)
            v = sum(a < x for a in miss)
            t += comb(n - u - v, k - u)
        fixed.add(x)
    return t


def hit(h, m):
    return pattern(tuple(sorted(h)), tuple(sorted(m)))


@lru_cache(None)
def two(a, b):
    return [
        [
            hit(
                ([a] if x else []) + ([b] if y else []),
                ([] if x else [a]) + ([] if y else [b]),
            )
            for y in range(2)
        ]
        for x in range(2)
    ]


@lru_cache(None)
def xorjoint(a, b):
    u, v = two(*a), two(*b)
    return sum(u[x][y] * v[1 - x][1 - y] for x in range(2) for y in range(2))


@lru_cache(None)
def xor1(a, b):
    return hit([a], [b]) + hit([b], [a])


@lru_cache(None)
def xor2(a, b, c, d):
    return (
        hit([a, c], [b, d])
        + hit([a, d], [b, c])
        + hit([b, c], [a, d])
        + hit([b, d], [a, c])
    )


@lru_cache(None)
def shared(a, b, c):
    return hit([a, c], [b]) + hit([b], [a, c])


@lru_cache(None)
def diff1(a, b):
    return hit([a], []) * hit([], [b]) + hit([], [a]) * hit([b], [])


@lru_cache(None)
def price(a, b, d):
    same = d > 0
    first = sum((xor1 if same else diff1)(x, y) for x, y in zip(a, b))
    second = 0
    for i, j in combinations(range(8), 2):
        if not same:
            second += xorjoint((a[i], a[j]), (b[i], b[j]))
        elif d == j - i:
            second += shared(a[i], a[j], b[j])
        else:
            second += xor2(a[i], b[i], a[j], b[j])
    return F(2600 * first - 650 * second, B if same else B * B)


def double():
    arr = POS * 3
    assert all(2600 * i - 325 * i * (i - 1) <= g[i] for i in range(9))
    for same in [0, 1]:
        best = bestg = 10000
        for t in range(1, 65) if same else range(128):
            vals = [
                price(
                    tuple(arr[i : i + 8]),
                    tuple(arr[i + t : i + t + 8]),
                    min(t, 8) if same else 0,
                )
                for i in range(128)
            ]
            best = min(best, *vals)
            bestg = min(bestg, *(sum(vals[j::8]) / 16 for j in range(8)))
        assert best >= 4543 and bestg >= 5004
        print("exact one quadratic", same, floor(best), floor(bestg))


g = [0, 3609, 4973, 5872, 6500, 6500, 6500, 6500, 6500]
if __name__ == "__main__":
    h = Hprofile(g)
    assert min(h) >= 3842 and min(sum(h[j::8]) / 16 for j in range(8)) >= 4417
    double()


def payments():
    from gains import colex_joint, inactive

    colex_joint()
    inactive()
    for t in range(50):
        for m in range(min(t, 10) + 1):
            assert 49 * floor_gain(t - m, 0, m) >= 6891 * t
    guaranteed = sum(
        224 * partial(n, k, 0, 0, max(0, 11 - 128 + n)) for n, k in C.L
    ) // (B * C.S)
    assert guaranteed >= 6891 and 6891 * (1 - 2 * F(62501, 10**6)) >= 6018
    print("fixed marks 49 line, 11 mixed floor", 6891, guaranteed)
    assert all(g[i] >= 3196 + 413 * i for i in range(1, 9))
    single = min(6500 * F(666, 1000), 6500 * F(686, 1000))
    assert single >= 4236
    miss = window()
    assert max(miss) <= F(156, 1000)
    assert max(sum(miss[i::8]) / 16 for i in range(8)) <= F(102, 1000)
    assert sum(comb(120, j) for j in range(23, 32)) * 1000 < 235 * B
    assert sum(comb(121, j) for j in range(24, 32)) * 1000 < 314 * B
    lam = F(comb(126, 31), B)
    q = F(31, 126)
    assert F(119, 1000) >= 1 - lam
    assert 1 - F(246, 1000) > F(72, 100)
    assert 1 - F(246 + 119, 1000) > F(72, 100) ** 2
    assert 1 - F(492, 1000) + lam * q * F(30, 125) > F(72, 100) ** 2
    for r in range(3, 15):
        assert F(comb(126 - r, 31), B) >= F(72, 100) ** r
    for r in range(15):
        assert F(comb(125 - r, 30), comb(125, 30)) >= F(72, 100) ** r
    for n, k in C.L:
        assert F(k, n) >= F(239, 1000)
    y = sum(F(max(0, n - 120) * comb(n, k), B) for n, k in C.L)
    x = sum(F(n * comb(n, k), B * 16) for n, k in C.L)
    for n in range(3, 17):
        s = 1 - F(761, 1000) ** n
        e = lam * q * n * F(72, 100) ** (n - 1) if n < 16 else F(0)
        local = (y * s + 6 * e) / 2
        group = (x * s + F(126, 16) * e) / 2
        if n == 3:
            equal = (
                F(93, 16) * (1 - F(3, 2) * F(246, 1000))
                + F(5, 2) * lam**3 * F(122, 16) * F(29, 124) ** 3
            )
            mixed = F(93, 16) - F(7, 2) * F(246, 1000) * F(31, 16)
            group = min(equal, mixed)
        a = 3196 * (1 - F(235 + 156, 2000)) + 413 * local
        b = 3196 * (1 - F(235 + 102, 2000)) + 413 * group
        print(
            n,
            "D in ppm",
            floor(10**6 * local),
            floor(10**6 * group),
            "gain",
            floor(a),
            floor(b),
        )
        assert a >= 3624 and b >= 4236 and group >= F(3834, 1000)


if __name__ == "__main__":
    payments()

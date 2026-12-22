from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import ceil, comb
from pathlib import Path

import counts as C
from binary import pivot
from counts import B
from extreme import poly
from peak import cancel, factor, nohit, rho, setup, tail
from signeddefect import defect


@lru_cache(None)
def record(n, forced, k, counts, hit):
    names = [[comb(a, l) * 2 ** (l + b) for l in range(a + 1)] for a, b in counts]
    rest = n - sum(a for a, b in counts)
    base = [
        comb(rest, j) * 2 ** (j + forced - sum(b for a, b in counts))
        for j in range(min(k, rest) + 1)
    ]
    prev = 0
    out = F(0)
    for threshold in sorted({v for row in names for v in row}):
        p = base
        for v in names:
            p = poly(p, [m if m <= threshold else 0 for m in v], k)
        nr = p[k]
        out += F(nr - prev, threshold)
        prev = nr
    assert prev == comb(n, k) * 2**31
    if hit and not any(b for a, b in counts):
        out -= comb(rest, k) * 2**31
    return out


def exact(windows, hit=False):
    total = F(0)
    for z in range(16):
        groups = [{(8 * z - u) % 128 for u in window} for window in windows]
        assert len(set.union(*groups)) == sum(map(len, groups))
        forced = set()
        for n, k in C.layers():
            counts = tuple(
                sorted((sum(i < n for i in g), len(g & forced)) for g in groups)
            )
            total += record(n, len(forced), k, counts, hit)
            forced.add(n)
    return total / (B * 2**31)


def win(a, x, y):
    return tuple((16 * a + j) % 128 for j in range(x, y + 1))


def wild(n):
    assert 9 <= n <= 16
    return F(2**n - 1, 2 ** (16 * (17 - n)))


def left(x, y):
    assert -7 <= x < 0 and 9 <= y <= 15
    return sum(
        F(2 ** (g - x), 2 ** (16 * (min(8, 16 - g) - max(0, -g))))
        for g in range(x, y + 1)
    )


def disjoint(L):
    z = [j for g in L for j in g]
    return len(z) == len(set(z))


def hist():
    h = list(map(int, Path("rank23.log").read_text().split()))
    assert h == [1, 3, 12, 48, 192, 768, 3072, 12288, 8372224]
    mass = sum(F(n, 2 ** (16 * r)) for r, n in enumerate(h) if r)
    return rho * F(comb(105, 30), B) * mass + setup


def combination_bound():
    assert all(min((16 * i + j) % 128 for j in range(16)) == 16 * i for i in range(8))
    for mask in range(1, 256):
        a = [i for i in range(8) if (1 << i) & mask]
        assert disjoint([win(i, -5, 9) for i in a])
        if len(a) == 1:
            i = a[0]
            m = [(j + 6) % 8 for j in range(8) if ((j + 6) % 8 < 6) == (i < 6)]
            assert i - 1 in m or i + 1 in m
        if len(a) == 2:
            v, w = a if (a[1] - a[0]) % 8 != 7 else a[::-1]
            assert (v - 1) % 8 not in a and (w + 1) % 8 not in a
            assert disjoint([win(v, -7, 13), win(w, -2, 15)])
    for i in range(64):
        for j in range(4):
            sites = {(33 * i + 3 * h) % 32 for h in range(11)} | {
                (28 + 8 * j + h) % 32 for h in range(8)
            }
            assert len(sites) >= 16
    f = wild(14)
    basic = pivot(14)

    def rate(t):
        raw = max(exact([win(i, -5, 9) for i in a]) for a in combinations(range(8), t))
        return raw + 16 * (rho * (f + t * wild(15) * basic) + t * setup)

    cnt3 = 16 * rate(3)
    adj = max(exact([win(0, -7, 13), win(d, -2, 15)]) for d in range(1, 7))
    adj += 16 * (rho * (f + (left(-7, 13) + left(-7, 10)) * basic) + 2 * setup)
    cnt2 = 15 * adj + rate(2)
    base = nohit(-7, 23)
    single = base + 256 * hist()
    miss = max(nohit(i, 22) for i in [-7, -6]) - base
    support = max(exact([win(0, i, i + 21)], True) for i in [-7, -6])
    support += 16 * (rho * (left(-6, 13) + left(-7, 14) * pivot(20)) + setup)
    edges = miss + support
    variable = F(2**32, C.Q * 4) + F(11, C.Q**4)
    cnt1 = single + variable * edges
    print("one core/edge coefficient/total", float(single), float(edges), float(cnt1))
    print("two off-edge/total", float(adj), float(cnt2))
    print("three or more", float(cnt3))
    raw = max(cnt1, cnt2, cnt3)
    for delta in [0, 127, 255, 319, 383, 415, 479, 511, 543, 575, 599, 639]:
        n = defect(delta)
        h = max(tail(4, 9520 - delta)[0], tail(-1, 9520 - delta)[0])
        loss = F(1, 2**244) + F(1, 2**41) * F(10**10, 10**10 - 32792826) + cancel
        adjustment = 2 * n * 512 + 512 * h + loss
        upper = factor * (raw + adjustment)
        if delta <= 479:
            assert upper < F(161, 10000)
        if delta <= 575:
            assert upper < F(21, 1000)
        print(
            "maximum",
            28672 - delta,
            "ceiling ppb",
            ceil(upper * 10**9),
            "adjustment",
            float(adjustment),
        )


if __name__ == "__main__":
    combination_bound()

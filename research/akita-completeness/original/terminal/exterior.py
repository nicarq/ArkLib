from functools import cache
from itertools import combinations, product
from math import ceil, comb, log2

import differences5 as d
import totals5 as tt
from differences5 import Q, alpha, density, excluded, root, shell
from law import F

assert __debug__

D = density / alpha**2
D3 = density / alpha**3


def c(i, r, j):
    v = i * 256 + r * 64 + j - 1108
    if not 0 <= v < 672 or v // 7 % 8 < 2:
        return 0
    return 20 if v % 7 != 6 else 8


def windows():
    yield [4, 5], range(4), range(64)
    yield [5, 6], range(2), range(64)
    for r in combinations(range(4), 3):
        yield [4, 5, 6], r, range(6, 52)


def fixed():
    for (a, b, jset), n in zip(windows(), [46, 28, 41, 42, 44, 47], strict=True):
        ix = {i * 256 + r * 64 + j for i, r, j in product(a, b, jset)}
        assert min(ix) >= 1024 and max(ix) < 1780
        assert sum(t % 8 >= 2 for t in {(x - 1108) // 7 for x in ix if x >= 1108}) == n
    assert [j for j in range(64) if c(5, 0, j)] == list(range(10, 52))
    assert all(
        c(5, 0, j) == 0 or 10 <= j + 6 - (1280 + j - 1108) % 7 <= 51 for j in range(64)
    )

    for i in (4, 5, 6):
        for r in range(4):
            for j in range(64):
                if not c(i, r, j):
                    continue
                loc = i * 256 + r * 64 + j
                top = loc + 6 - (loc - 1108) % 7
                if top % 64 < j:
                    if i in (4, 5) and top // 256 in (4, 5):
                        assert top % 64 < 5
                    assert top % 64 < 6
                if i == 5 and r == 0:
                    assert 10 <= j < 52 and top % 64 <= 51
                if i == 5 and r in (0, 1) and top // 256 == 6:
                    assert top % 64 == 2
    assert all(
        1024 <= i * 256 + r * 64 + j < 1780
        for i in (4, 5, 6)
        for j in range(6, 52)
        for r in range(4)
    )

    for r in range(4):
        ab = (5, 6) if r < 2 else (4, 5)
        assert all(sum(c(i, r, j) == 20 for j in range(64)) >= 36 for i in ab)
        assert all(max(c(i, r, j) for i in ab) > 0 for j in range(64))
        assert sum(max(c(i, r, j) for i in ab) == 8 for j in range(64)) <= 5
    assert D * (F(1, shell**2) + F(1, 2 ** (10 * 34))) < F(1, 2**226)
    delta = F(4 * comb(60, 3) * 9**7, shell)
    out = F()
    for k in (1, 2, 3):
        a = 2**k
        b = 64 // a
        z = (2 * a - 3) * (b - 5)
        bits = 8 * z + 12 * max(0, z - 10)
        w = F(sum(comb(b - 2, i) for i in range(4)), 2**bits)
        out += D * comb(6, k) * (delta + root(w, 3))
    assert out < F(1, 2**72)
    return out


def stalls(cols, n, t):
    if not n or n < t:
        return F(0)
    scale = 2**700
    a = [scale] + [0 for i in range(n - t)]
    for b in cols:
        a = [
            (a[i - 1] if i else 0)
            + ((a[i] + (1 << (b * (n - i))) - 1) >> (b * (n - i)))
            for i in range(n - t + 1)
        ]
    return min(1, F(sum(a), scale))


@cache
def sparse(m, t, small=False):
    stop = 32 if small else 64
    y = [c(5, 0, j) for j in range(5, stop) if c(5, 0, j)]
    return stalls(y[1:], 2 * m, t)


@cache
def dense(m, l, loss, t, small=False):
    stop = 32 if small else 64
    y = [
        min(max(c(i, r, j) for i in (4, 5)) for r in (1, 2, 3)) for j in range(5, stop)
    ]
    assert min(y) > 0
    k = 2 * l - loss + 1
    prefix = [8] * (len(y) - k - (0 if small else 12))
    if not small:
        prefix += y[-12:]
    assert len(prefix) == len(y) - k
    return stalls(prefix, 2 * (m - l), t)


@cache
def two(m, small=False):
    vals = []
    for l in range(min(m, 16) + 1):
        x = (
            sparse(l, 2, small)
            + dense(m, l, 0, 2, small)
            + sparse(l, 1, small) * dense(m, l, 1, 1, small)
        )
        vals.append(D * (F(2, shell) + root(x, 2)))
    return max(vals)


@cache
def three(s):
    w = F()
    for h in range(1, s + 1):
        for rset in combinations(range(4), h):
            qs = [
                min(sorted(c(i, r, j) for i in (4, 5, 6))[1] for r in rset)
                for j in range(6, 52)
            ]
            x = [q for q in qs if q]
            w = max(w, stalls(x[1:], 4 * s, s))
    return D3 * (F(6, shell) + root(w, 3))


def lostpair():
    excess = F()
    for k in range(8, 32):
        total = (
            4
            * comb(32, k)
            * sum(
                comb(32, i) * comb(32, j) * comb(32, 31 - k - i - j)
                for i in range(k + 1)
                for j in range(k + 1)
                if 0 <= 31 - k - i - j <= k
            )
        )
        excess += F(total * 2 ** (k // 2), comb(128, 31) * comb(32, k) * 2**k)
    w = 2 * sum(
        comb(35, i) * 2 ** (16 * (i + 1)) * F(630, 1024) ** (8 * (35 - i))
        for i in range(4)
    )
    return D * (4 * excess + 3 * root(w, 3))


def proj():
    fail = excluded() * (
        4 * sum(comb(16, i) * two(i) for i in range(1, 17))
        + 8 * sum(comb(8, i) * two(i) for i in range(1, 9))
        + 64 * three(1)
    )
    fail += 8 * sum(comb(8, i) * two(i, True) for i in range(1, 9))
    assert fail + 64 * lostpair() < F(2586, 10**6)
    return (fail + 64 * lostpair()) / Q


def spectral():
    print("two", [(m, round(-log2(two(m)), 3)) for m in range(1, 27)])
    print("three", [-log2(three(s)) for s in (1, 2, 3)])
    b = sum(comb(26, i) * two(i) for i in range(1, 27)) + sum(
        three(i) for i in (1, 2, 3)
    )
    price = (
        F(2, Q * d.p**2)
        + F(10**6 + 5 * excluded(), Q**2)
        + (6 * fixed() + b) / Q
        + F(1, 2**226)
    )
    assert price <= d.BOUND and excluded() < 2**47
    print("cost", -log2(fixed()), -log2(b), -log2(price), "proj", float(proj() * Q))


@cache
def charge(m, s, a, b):
    k = d.richness(s)
    generic = 0
    for x in range(k, 2 * s + 1):
        for y in range(max(m, x), x + 2 * (m - s) + 1):
            generic = max(
                generic,
                b**x
                * a ** (y - x)
                * (
                    y
                    + 2
                    + F(x**2, 4) / b**2
                    + s * (x + 1) / b
                    + F(y * y - x * x, 4) / a**2
                    + (m - s) * (y + 1) / a
                ),
            )
    j = max(d.RANK[min(d.N, s)], s - d.loss(s))
    u = max(m - j, 0)
    t = min(u, d.loss(m))
    poles = b**j * a**u * (2 * m + (a ** (-t) - 1) * F(m, t or 1))
    return min(d.UNIT, ceil(d.UNIT * (generic + poles)))


def hits(high):
    A, W = (4090, 235) if high else (13000, 760)
    a = F("0.12525")
    b = F("0.060") if high else F("0.022")
    v = 690 if high else 760
    _, m = tt.hist(high)
    assert abs(m[1]) + F(7, 100) < F(1, 5)
    assert m[2] < (v - F(7, 100)) ** 2
    h = F(1, 5 * A)
    assert a >= max(F(1, 8) + h, F(W, 4 * A))
    assert a * a >= max(h, F(W, 8 * A))
    assert b >= (F(1, 8) + h) ** 2 + F(v * v, 4 * A * A)
    assert b * b >= F(v * v, 8 * A * A) + h * h
    assert a > b
    return [
        F(sum(v * charge(m, s, a, b) for (m, s), v in row.items()), d.UNIT * 112**k)
        for k, row in enumerate(d.counts())
    ]


if __name__ == "__main__":
    d.RANK = (0, 2, 3, 4)
    d.N = 3
    d.spectral = spectral
    d.projections = proj
    d.hits = hits
    tt.main()

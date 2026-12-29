from functools import cache
from math import ceil, comb, log2

from law import F, Q, p
from projective import alpha, delta, density, root, shell

assert __debug__
UNIT = 10**40
COST = density / alpha**2
BOUND = F(1, 2**190)
RANK = (0, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13)
MAX = 26
N = 10


def positions(t, r, j):
    return t * 256 + r * 64 + j


def top(x):
    return x + 6 - (x - 1108) % 7


def layout():
    for r in range(4):
        a, b = (5, 6) if r < 2 else (4, 5)

        def usable(i, j, r=r):
            x = positions(i, r, j)
            assert 1108 <= x < 1780
            return x != top(x)

        assert sum(usable(a, j) and usable(b, j) for j in range(64) if j != 2) >= 40
        for i in [a, b]:
            assert sum(usable(i, j) for j in range(64)) >= 54
            for j in range(64):
                x = positions(i, r, j)
                y = top(x)
                if y // 256 in (a, b) and y % 256 // 64 < r:
                    assert y % 64 == 2
        for i, start, stop in [(5, 3, 64), (5, 6, 52), (6, 6, 52), (5, 3, 32)]:
            for j in range(start, stop):
                x = positions(i, r, j)
                assert 1108 <= x < 1780
                y = top(x)
                assert (
                    y // 256 not in ([5, 6] if start == 6 else [5])
                    or y % 64 >= j
                    or y % 64 < start
                )


def fixed():
    layout()
    assert COST * (F(1, shell**2) + F(1, 2 ** (10 * 39))) < F(1, 2**226)
    cost = F()
    for k, d in [(1, 4), (2, 4), (3, 3)]:
        a = 2**k
        b = 64 // a
        forced = ((d - 1) * a - d) * (b - 2 - d)
        prob = F(sum(comb(b - 2, i) for i in range(d + 1)), 2 ** (8 * forced))
        cost += COST * comb(6, k) * (delta(2, d - 1) + root(prob, d))
    assert cost < F(1, 2**75)
    return cost


def two(m, M=61):
    t = M - 1 - 2 * (m - 1)
    assert t > 0
    return density / alpha * (F(1, shell) + root(F(2, 2 ** (16 * t)), 2))


def three(s):
    k = 3 * (RANK[s] - 1)
    h = 4 * s - k
    assert h > 0 and 45 > k
    return COST * (F(2, shell) + root(F(2, 2 ** (8 * h * (45 - k))), 3))


def richness(m):
    return max(m, RANK[min(N, m)])


def loss(m):
    if not m:
        return 0
    return min(t for t in range(m) if (m - t) * comb(64, m - t) <= 2**44 * comb(m, t))


def excluded():
    count = sum(RANK[i] * comb(64, i) for i in range(1, N + 1))
    for m in range(1, MAX + 1):
        j = m - loss(m)
        count += j * comb(64, j) // comb(m, j)
    return count


def spectral():
    cost = fixed()
    e = excluded()
    bad = sum(two(i) * comb(MAX, i) for i in range(1, MAX + 1)) + sum(
        three(i) for i in range(1, N + 1)
    )
    price = (
        F(2, Q * p**2) + F(10**6 + 5 * e, Q**2) + (6 * cost + bad) / Q + F(1, 2**226)
    )
    print(
        "split, fixed set failure, signed error, log2(e)",
        [-log2(x) for x in (cost, bad, price)],
        log2(e),
        flush=True,
    )
    assert price <= BOUND
    assert e < 2**47


def lostpair():
    excess = F()
    for k in range(8, 32):
        count = (
            4
            * comb(32, k)
            * sum(
                comb(32, i) * comb(32, j) * comb(32, 31 - k - i - j)
                for i in range(k + 1)
                for j in range(k + 1)
                if 0 <= 31 - k - i - j <= k
            )
        )
        excess += F(count * 2 ** (k // 2), comb(128, 31) * comb(32, k) * 2**k)
    assert 3 * 62 + 2 * 63 < 5 * 64
    joint = 127**24 * 4**8 * F(10 * 63, 1024) ** (8 * 53)
    return COST * (4 * excess + 3 * root(joint, 3))


def projections():
    fail = excluded() * (
        4 * sum(comb(16, i) * two(i) for i in range(1, 17))
        + 8 * sum(comb(8, i) * two(i) for i in range(1, 9))
        + 64 * three(1)
    )
    fail += 8 * sum(comb(8, i) * two(i, 29) for i in range(1, 9))
    return (fail + 64 * lostpair()) / Q


@cache
def counts():
    d = {(0, 0, 0, 0): 1}
    out = []
    for k in range(35):
        masses = {}
        update = {}
        for (a, b, c, t), v in d.items():
            key = (min(MAX, a + b + c + t), min(MAX, c + t))
            masses[key] = masses.get(key, 0) + v
            for i, w in (
                ((a + 1, b, c, t), 16 - a - c),
                ((a, b + 1, c, t), 96 - 2 * (b + t)),
                ((a - 1, b, c + 1, t), a),
                ((a, b - 1, c, t + 1), 2 * b),
                ((a, b, c, t), c + 2 * t),
            ):
                if w:
                    assert w > 0
                    update[i] = update.get(i, 0) + v * w
        assert sum(masses.values()) == 112**k
        out.append(masses)
        d = update
    return out


@cache
def charge(m, s, a, b):
    k = richness(s)
    fixed = b**k * a ** max(m - k, 0)
    generic = fixed * (2 * m + 2 + s**2 / b**2 + (m * m - s * s) / a**2)
    j = max(RANK[min(N, s)], s - loss(s))
    u = max(m - j, 0)
    t = min(u, loss(m))
    poles = b**j * a**u * (2 * m + (a ** (-t) - 1) * F(m, t or 1))
    return min(UNIT, ceil(UNIT * (generic + poles)))


def hits(high):
    A, W = (4090, 235) if high else (13000, 760)
    a = F("0.12525")
    b = F("0.066") if high else F("0.022")
    V = 760**2
    d = F(1, 5 * A)
    assert a >= max(F(1, 8) + d, F(W, 4 * A))
    assert a * a >= max(d, F(W, 8 * A))
    assert b >= (F(1, 8) + d) ** 2 + F(V, 4 * A * A)
    assert b * b >= F(V, 8 * A * A) + d * d
    assert a > b
    return [
        F(sum(v * charge(m, s, a, b) for (m, s), v in row.items()), UNIT * 112**k)
        for k, row in enumerate(counts())
    ]


if __name__ == "__main__":
    spectral()
    print("zero", float(lostpair()), float(projections() * Q))
    for h in (True, False):
        print([-log2(x) for x in hits(h)[22::4]])

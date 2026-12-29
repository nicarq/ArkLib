from bisect import bisect_left
from itertools import pairwise

from early import F, charge, order, p, rr, shifted

assert __debug__


def geometry():
    columns = set()
    sources = set()
    for r in range(10):
        for face in range(4):
            off = 64 * r + 16 * face
            starts = list(range(-off % 3, 14, 3))
            assert len(starts) in (4, 5)
            assert all({j >> i & 1 for j in starts} == {0, 1} for i in range(4))
            for j in starts:
                c = (off + j) // 3
                assert 0 <= c < 256 and 3 * c == off + j and c not in columns
                columns.add(c)
                b = next(b for b in range(66, 109) if (256 * b + c - 16768) % 11 == 0)
                pos = 256 * b + c
                assert 16768 <= pos and pos + 1 < 28032
                assert pos not in sources
                sources.add(pos)
    assert len(columns) == len(sources)
    assert all(s + 1 not in sources for s in sources)
    for k in range(16):
        x = {
            128 * j + 4 * k + a + u
            for j in range(16)
            for a in range(4)
            for u in [0, 64]
        }
        assert len(x) == 128 and max(x) < 2048
        assert {v % 16 // 4 for v in x} == {k % 4}


def divergence():
    q = 2**32 - 99
    assert order == q**4
    for n, rank in [(8, 6), (16, 15)]:
        assert (15 * 15 * rank) ** rank < q ** (2 * (rank - n + 4))
    loss = F(257, 256) ** (5 * 256)
    zero = loss * F(1, 8 ** (3 * 4 * 16))
    factor = loss * F(1, 8 ** min(3 * 16, 2 * 4 * 8))
    collision = F(1024, order**2) + F(8, order) * (2 * zero + 8 * factor) + zero**2
    divergence = 2 * (q**2 - 1) * collision
    assert divergence < F(1, 2**180)
    assert 10 * 16 * 4 * 2 * 2**12 * divergence < F(1, 2**157)
    assert rr ** (2048 * 1024) < 2
    assert (1 + F(1, 2**12)) ** 40 * rr**80 < F(101, 100)


def major(y):
    x = [max(0, 50 * j - 49) for j in range(len(y))]
    knots = []
    for j, t in zip(x, y, strict=True):
        while len(knots) >= 2 and (knots[-1][1] - knots[-2][1]) * (
            j - knots[-1][0]
        ) >= (t - knots[-1][1]) * (knots[-1][0] - knots[-2][0]):
            knots.pop()
        knots.append((j, t))
    loc = [k[0] for k in knots]
    slopes = [(b[1] - a[1]) / (b[0] - a[0]) for a, b in pairwise(knots)]
    assert slopes == sorted(slopes) and slopes[0] >= 0

    def raw(v):
        assert 0 <= v <= loc[-1]
        j = max(0, bisect_left(loc, v) - 1)
        return knots[j][1] + (v - loc[j]) * slopes[j]

    delta = max(t - raw(j) for t, j in zip(y, x, strict=True))

    def val(v):
        return raw(v) + delta

    assert all(val(j) >= t for t, j in zip(y, x, strict=True))
    assert x[-1] >= 14336
    return val


def prices(g, a, norm, t, target):
    b = 512 // g
    assert b in (8, 16)

    def f(n, r, k=b):
        return charge(shifted(n, r, a, k, norm))

    c, d = f(5, 0), f(5, 224)
    fee = max(0, 64 * (f(5, 0, b // 2) / 2 - c), 16 * (f(5, 224, b // 2) / 2 - d))
    base = 120 * d + 240 * c + fee
    l, z = [
        major([f(n, r + 224 * (n == 4)) for r in range(0, 14450, 50)]) for n in (4, 5)
    ]

    def upper(x):
        return F(p.exp2up(x), p.ONE)

    def lower(x):
        k = p.ceil(x)
        return F(1 << k, 1) / upper(k - x)

    def logup(x):
        return charge(p.ceil(x * p.ONE))

    u = F(9, 8) / (1 - t)

    def M(s):
        return (sum(upper(s * u * l(224 * k * k)) for k in range(-8, 8)) / 16) ** 8

    cap = upper(8 * u * l(14336))
    constant = upper(u * (l(14336) + l(224) + 6 * l(0)))
    assert constant <= (sum(lower(u * l(224 * k * k)) for k in range(-8, 8)) / 16) ** 8
    four = (1 - t) * logup(rr**5 * M(5) * M(1) ** 3 + F(81, order) * cap**8)
    freq = [1]
    for w in [1, 2, 2, 2] * 2:
        q = [0] * (len(freq) + 64 * w)
        for j, v in enumerate(freq):
            for i in range(-8, 8):
                q[j + w * i * i] += v
        freq = q
    assert sum(freq) == 16**8 and 16 * (len(freq) - 1) == 14336
    five = (
        80
        * t
        * logup(sum(v * upper(z(16 * i) / t) for i, v in enumerate(freq)) / 16**8)
    )
    profit = F(39, 40) * g * a - base - four - five
    print(
        g,
        a,
        norm,
        t,
        *(round(float(v), 7) for v in [base, four, five, profit]),
        flush=True,
    )
    assert profit >= target


def budget():
    loss = F(101, 100)
    cost = (
        F(1, 2**151)
        + F(1, 2**160)
        + F(1, 2**969)
        + 2 * loss * F(1, 2**157)
        + loss**6
        * (
            F(1, 2**155)
            + F(512, 2**161)
            + F(2, 2**148)
            + F(1, 2**148)
            + F(512, 2**160)
            + F(88 * 2, 2**160)
        )
        + F(39, 40) ** 4096
    )
    assert cost < F(1, 2**145)


if __name__ == "__main__":
    geometry()
    divergence()
    budget()
    prices(32, F(8), 7500, F(41, 100), 149)
    prices(64, F(5), 9000, F(44, 100), 148)

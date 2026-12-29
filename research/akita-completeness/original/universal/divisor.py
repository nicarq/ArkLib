from fractions import Fraction as Q

from adapt import R, grade, logup, pair, rr, upper
from law import rec
from maskgrade import grades
from packlaw import checks

assert __debug__
q = 2**32 - 99
size = q**4
held = 20 + 2 * 16 * 81 + 7 * 8 * 36
other = 3 * 8 * 36
assert (held + other) * 2**115 < size
assert rr == Q(2**32, q)
assert Q(8, 16) * Q(14, 16) ** 7 > Q(1, 10)


def bit(x):
    return Q(1, 2**x)


def faces():
    for r in range(16, 24):
        for s in range(16):
            start = r * 1024 + 64 * s - 15808
            assert start % 64 == 0
            t = start // 128
            assert 0 <= t < 110 and (r == 23 or t < 65)
            for k in range(8):
                for j in range(8):
                    pos = (start % 128) + 16 * (k // 2) + 2 * j + k % 2
                    assert (pos // 16) * 256 + (pos % 2) * 128 == 16 * (
                        start % 128
                    ) + 128 * k
                    assert pos // 2 % 8 == j
    for r, s0 in [(14, 3), (15, 0), (29, 0)]:

        def interior(s, r=r):
            i = 1024 * r + 64 * s
            if r == 29:
                return 24128 <= i and i + 64 <= 29888
            return 12288 + 32 * 66 <= i and i + 64 <= 12288 + 32 * 109

        assert interior(s0)
        for j in range(4):
            s = s0 ^ (1 << j)
            i = 1024 * r + 64 * s
            assert (
                interior(s)
                or (r == 15 and 15808 <= i < i + 64 <= 24128)
                or (r == 29 and i >= 29888)
            )
    assert all(320 <= 3 * k % 512 < 510 for k in range(112, 160))
    x = tuple(int(112 <= j < 160) for j in range(256))
    assert (size - 1) * Q(size - 1, size - 2) ** 10 * rec(x, 1, 16) * 2**9 < bit(149)
    costs = []
    for s in range(1, 6):
        a, b = sorted([2**s, 2 ** (6 - s)])
        costs.append((1 + a * b) * bit(16 * (a - 1) * (b - 2)))
    mixed = 11 * 16 * 128 * 64 * max(costs)
    single = 11 * 16 * 128**2 * (1 + 64**2) * bit(16 * 62)
    high = 8 * 16**2 * 128 * size * Q(1, q**7)
    adjacent = 3 * 4 * 128 * (1 + 64**2) * bit(16 * 62)
    assert 4 * (mixed + single + high + adjacent) + bit(160) < bit(74)
    assert sum(pow(16, j, q) for j in range(8)) % q != 0


def price(n, credit):
    w = Q(n - 1, n)
    peak = 10 * rr
    split = 5 if n == 25 else 10
    assert (peak * held / size) ** (n - 1) * Q(held, size) <= (bit(credit) / split) ** n
    assert (peak * other / size) ** (n - 1) <= ((split - 1) * bit(credit) / split) ** n

    def scalar(g):
        b = sum(upper(11 * g(128 + 222 * x * x) / w) for x in range(-8, 8)) / 16
        return 8 * w * logup(b) / 11

    def cost(f):
        capped = 8 * sum(f(k)(14336) for k in (6, 12, 13))
        projection = sum(pair(f(k), Q(1, n)) for k in R)
        raw = sum(scalar(f(k)) for k in [*range(14, 24), 29])
        return capped + projection + raw - credit

    return cost


def main():
    faces()
    g = grades[35]
    k = checks[35][0]
    for N, u, n, e, d in [
        (10000, 30, 20, 146, 0),
        (11000, 26, 20, 137, 11),
        (12000, 20, 25, 129, 18),
        (13000, 16, 25, 123, 26),
    ]:
        y = grade(
            N,
            g[2],
            g[-2],
            [11, 8, 15, 14, 10, 16, 13],
            Q(u, 100),
            bad=True,
            alpha=Q(0),
            grid=[N],
            mu=g[-1],
            tight=True,
            bases=(k, k),
            separated=True,
            endpoint=price(n, 109 if n == 20 else 110),
        )
        assert y >= e and e + Q(n - 1, n) * d >= 146
    ordinary = 4 * bit(145)
    endpoint, prior = existing()
    assert ordinary + endpoint + prior < bit(139)
    print("fraction of 2^-139", float((ordinary + endpoint + prior) * 2**139))


def existing():
    endpoint = 16 * bit(146) + Q(105, 100) * (
        4 * bit(144) + 5 * bit(150) + bit(148) + bit(149) + bit(189)
    )
    prior = (
        bit(171)
        + 2 * bit(173)
        + bit(175)
        + bit(182)
        + Q(105, 100) * (bit(148) + 1536 * bit(160) + bit(142))
        + 4 * (bit(157) + bit(160) + 64 * bit(151) + 512 * bit(162))
        + Q(39, 40) ** 4096
    )
    return endpoint, prior


if __name__ == "__main__":
    main()

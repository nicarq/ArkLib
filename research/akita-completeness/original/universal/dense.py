from fractions import Fraction as F
from math import ceil

from m5 import charge, distribution, logup, p, pricing, row, sh, upper

assert __debug__

params = [
    (12000, 8, 153),
    (12500, 8, 144),
    (13000, 8, 134),
    (13500, 7, 123),
    (14000, 7, 115),
    (14500, 7, 106),
    (15000, 7, 95),
    (15500, 6, 84),
    (16000, 6, 76),
    (16500, 6, 66),
    (17000, 6, 56),
    (17500, 5, 47),
    (18000, 5, 39),
    (18500, 4, 29),
    (19000, 4, 22),
    (19500, 4, 14),
    (20000, 4, 5),
]


def carry(N):
    R = F(85, 4) * 2 * sh.ROWS * 224 * 2 * 31
    L = 85 * sh.SPECTRAL
    a = []
    for j in range(1, 163):
        t = sh.RATE * j
        z = N * N + R + 2 * p.sqrt_up(ceil(L * (R + 2 * N * N) * t)) + 2 * L * t
        y = min(
            ceil((z + 448 * 27925) / 42325),
            ceil((p.sqrt_up(ceil(z)) + p.sqrt_up(448 * 136**2)) ** 2 / F(65536)),
        )
        a.append((y, 1 << (162 - j)))
    a[-1] = (a[-1][0], 2)
    assert sum(w for y, w in a) == 1 << 162
    return 1 << 162, a


def seventh(y):
    if not y:
        return 0
    x = 1 << ((y.bit_length() + 6) // 7)
    while True:
        z = (6 * x + y // x**6) // 7
        if z >= x:
            return x + (x**7 < y)
        x = z


def reduced(n, r, a, g):
    y = p.kernel(n, a)
    m = 7 // g
    assert 7 / g == m and m in (1, 2, 4)

    def take(t):
        val = y[p.up(t + r, 50)] ** m << (7 - m) * p.BITS
        v = seventh(val)
        assert val <= v**7
        return v

    return take


def plan(a, N, t=F(57, 100)):
    b = F(7)

    def y(n, r, k=b):
        return charge(sh.price(n, r, a, k, N))

    c, d = y(5, 0), y(5, 224)
    fee = max(0, 64 * (y(5, 0, b / 2) / 2 - c), 16 * (y(5, 224, b / 2) / 2 - d))
    fixed = 240 * c + 120 * d + fee
    l, z = [pricing(n, a, b, N) for n in [4, 5]]
    law = distribution([1, 2, 2, 2] * 2)
    five = (
        80 * t * logup(sum(x * upper(z(16 * j) / t) for j, x in enumerate(law)) / 16**8)
    )
    four = t * row(l, 4 / t) + (1 - t) * row(l, 5 / (1 - t))
    cutoff = F(97499, 100000)
    return (cutoff * 512 * a - 16) / b - fixed - four - five


def missing():
    from grouped import tile
    from tiles import TABLE as unconditional

    occurrences = {
        8 * tile(r, b) + i for i in range(8) for r in [12, 13] for b in range(10)
    }
    assert len(occurrences) == 160
    assert {j for j in occurrences if 80 <= j < 240} == set(range(176, 240))
    prob = 1 - F(p.square_cdf(1)[4399], 2**512)
    assert prob > F(85, 100) and prob**64 * 2**16 > 1
    last = p.quantile(3) + 6 * 14336 + 14336 + 224
    assert last == 125671
    excess = max(unconditional[i] - p.TABLE[i + 88] for i in range(p.up(last, 50) + 1))
    assert excess <= 50000
    assert F(39, 40) - F(64 * excess, 512 * p.UNIT) > F(97499, 100000)
    print("fake digit plane", float(prob), excess)


def budget():
    from weighted import saved

    def r(i):
        return F(1, 2**i)

    assert 224 * (38 * 14336 + 22 * 56) < 123 * 10**6
    for T, L1, L2 in [
        (30, 625, 663),
        (40, 605, 653),
        (50, 586, 644),
        (60, 568, 634),
        (70, 551, 624),
        (80, 535, 614),
        (90, 520, 604),
        (100, 505, 594),
        (110, 491, 584),
        (123, 473, 572),
    ]:
        for L, R in [(L1, T * 10**6), (L2, T * 250000)]:
            for (n, _, _), m in zip(
                params, [m for _, _, m in params[1:]] + [0], strict=True
            ):
                assert saved(n, T * 10**6, L * 10000, R) + m >= 155, (T, L, R, n, m)
    s = F(101, 100)
    total = (
        r(157)
        + r(175)
        + s**9
        * F(105, 100)
        * (
            r(155)
            + r(160)
            + r(148)
            + 1200 * r(160)
            + 512 * r(162)
            + r(157)
            + r(153)
            + 512 * len(params) * r(155)
        )
        + F(39, 40) ** 4096
    )
    assert total < r(141)
    print("units 2^-141", float(total * 2**141))


if __name__ == "__main__":
    missing()
    budget()
    assert sh.ROWS == 11 and p.CLIP == 6300 and sh.SPECTRAL == 5000
    sh.carry = carry
    p.reduced = reduced
    for n, m, k in params:
        val = plan(F(m, 2), n)
        assert val >= k
        print("N, price in bits", n, float(val), flush=True)

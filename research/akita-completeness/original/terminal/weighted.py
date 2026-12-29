from fractions import Fraction as F
from math import factorial

from basis import order, p, prices, rr

assert __debug__
V = F(21, 80)
RATE = F(693148, 10**6)
PARAMS = [
    (9000, F(61, 8), 153),
    (9500, F(61, 8), 146),
    (10000, F(61, 8), 138),
    (10500, 7, 130),
    (11000, 7, 123),
    (11500, 7, 114),
    (12000, 7, 103),
    (12500, 6, 94),
    (13000, 6, 87),
    (13500, 6, 79),
    (14000, 5, 65),
    (14500, 5, 58),
    (15000, 5, 50),
    (15500, 5, 41),
    (16000, 4, 30),
    (16500, 4, 22),
    (17000, 4, 14),
]


def pricing():
    p.STOP = 62000
    p.kernel.cache_clear()
    for n, a, m in PARAMS:
        prices(32, F(a), n, F(57, 100), m)


def u(n):
    return F(1, 2**n)


def checks():
    for j in range(512):
        columns = {(j + 512 * b) // 48 for b in range(24)}
        opening = {(j + 512 * b) // 32 for b in range(7) if j + 512 * b < 3520}
        chosen = set()
        for r in range(10):
            counts = []
            for e in range(4):
                off = 64 * r + 16 * e
                ls = [
                    k
                    for k in range(14)
                    if (k + off) % 3 == 0 and (k + off) // 3 not in columns
                ]
                assert len(ls) >= 3
                for k in ls:
                    c = (k + off) // 3
                    assert c not in chosen
                    chosen.add(c)
                    b = next(
                        b
                        for b in range(66, 109)
                        if b not in opening and (256 * b + c - 16768) % 11 == 0
                    )
                    assert (256 * b + c - 16768) * 8 % 11 == 0
                counts.append(
                    len(ls) >= 4
                    and all({k >> h & 1 for k in ls} == {0, 1} for h in range(4))
                )
            assert (counts[0] or counts[3]) and (counts[1] or counts[2])
    q = 2**32 - 99
    assert q**4 == order
    A = F(257, 256) ** 1280
    Z = A * u(3 * 3 * 3 * 16)
    R = A * u(3 * 48)
    J = F(1024, order**2) + F(8, order) * (2 * Z + 8 * R) + Z**2
    assert 512 * 1280 * 2**12 * 2 * (q**2 - 1) * J < u(149)
    assert (1 + u(12)) ** 40 * rr**80 < F(101, 100)
    from math import comb

    assert sum(comb(2048 * 1024, i) * F(-99, 2**32) ** i for i in range(4)) > F(
        100, 105
    )
    assert (19 * 2 * 14336 + 11 * 2 * 56) * 224 < 123000000
    a = F(101, 100)
    b = F(105, 100)
    error = (
        u(148)
        + u(160)
        + u(969)
        + a * b * u(149)
        + a**6
        * (
            u(155)
            + 512 * u(161)
            + b * (len(PARAMS) + 1) * u(151)
            + u(148)
            + 512 * u(160)
            + 176 * u(160)
        )
        + F(39, 40) ** 4096
    )
    assert error < u(145)
    print("total in units of 2^-145", float(error * 2**145))


def lower_exp(x):
    return sum(x**k / factorial(k) for k in range(32))


def logup(x):
    assert x >= 1
    k = 0
    while x >= 2:
        k += 1
        x /= 2
    z = (x - 1) / (x + 1)
    return (
        RATE * k
        + 2 * sum(z**i / i for i in range(1, 18, 2))
        + 2 * z**19 / (19 * (1 - z * z))
    )


def saved(n, t, l, r=None):
    if not n:
        return F(0)
    if r is None:
        r = t
    d = n * n / V
    assert d > t > 0 and r > 0 and l > 0
    return (d - t - r * logup(1 + (d - t) / r)) / (2 * l * RATE)


def bins():
    return zip(
        [0] + [n for n, a, m in PARAMS], [m for n, a, m in PARAMS] + [0], strict=True
    )


def excess(t, l, r=None):
    return max(0, max(160 - m - saved(n, t, l, r) for n, m in bins() if n))


def table():
    assert lower_exp(RATE) > 2
    for t in [35, 40, 45, 50, 60, 70, 80, 90, 100, 110, 123]:
        out = []
        for r in (t, F(t, 4), 10):
            z = min(
                saved(n, 10**6 * t, 10**6, r * 10**6) / (160 - m)
                for n, m in bins()
                if n
            )
            k = int(100 * z)
            assert excess(t * 10**6, k * 10000, r * 10**6) == 0
            out.append(k)
        print("limits", t, *out)
    for t in [50, 60, 70, 80, 90, 100, 110, 120, 123]:
        print(
            "excess", t, *[p.ceil(excess(t * 10**6, l * 10**6)) for l in range(3, 15)]
        )


if __name__ == "__main__":
    checks()
    table()
    pricing()

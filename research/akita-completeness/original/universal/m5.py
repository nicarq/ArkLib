import sys
from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path

orig = Path(__file__).resolve().parents[1]
for loc in ["l3", "terminal", "universal"]:
    sys.path.insert(0, str(orig / loc))
import earlier
import frequency as freq
import shift as sh
from basis import distribution, logup, row, upper
from first import charge, major
from frequency import p

assert __debug__
p.STOP = 128000


def setup(v, K=4805):
    p.CLIP = (
        6050
        if v < 650
        else 6000
        if v < 800
        else 5950
        if v < 1800
        else 5900
        if v < 3200
        else 5800
    )
    p.mix.cache_clear()
    sh.compare.cache_clear()
    sh.price.cache_clear()
    earlier.BUDGET[5] = (0, 0, 0, 10800, 1000 * v)
    sh.ROWS = 5
    sh.SPECTRAL = K


def carry(N, total=10):
    R = F(85, 4) * total * 224 * 2 * 31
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


sh.carry = carry


@cache
def series(n, a, b):
    l = p.spline(n, 0, a, b, 110000)
    return tuple(
        (x, y, z - (l[i - 1][2] if i else 0), z) for i, (x, y, z) in enumerate(l)
    )


def pricing(n, a, b, N):
    mean, hinge = sh.compare(N)
    z = series(n, a, b)
    assert len(hinge) + 148 < len(z)
    unit = 100 * sh.SCALE

    def amount(j):
        x, y, _, c = z[j]
        h = x * unit * unit + y * unit * mean + c * hinge[0]
        h += sum(u * v[2] for u, v in zip(hinge[1:], z[j + 1 :]))
        return charge(p.up(h, unit * unit))

    curve = [amount((i + 1) // 2 + (3 if n == 4 else 0)) for i in range(290)]
    return major(curve)


def plan(a, b, N):
    def y(n, r, t=b):
        return charge(sh.price(n, r, a, t, N))

    c, d = y(5, 0), y(5, 224)
    c2, d2 = y(5, 0, b // 2), y(5, 224, b // 2)
    d4 = y(5, 224, b // 4)
    fee = max(
        64 * (c2 / 2 - c),
        8 * (d2 / 2 - d) + 7 * ((6 * d2 + d4) / 14 - (6 * d + d2) / 7),
        0,
    )
    fixed = 198 * c + 21 * c2 + 66 * d + 3 * d2 + 8 * y(4, 14560) + fee
    l, z = [pricing(n, a, b, N) for n in (4, 5)]
    law = distribution([1, 2, 2, 2] * 2)
    g = 512 // b
    t, u, w = F(99, 140), F(33, 280), F(7, 40)
    assert t + u + w == 1
    five = (
        72 * t * logup(sum(x * upper(z(16 * j) / t) for j, x in enumerate(law)) / 16**8)
    )
    four = t * row(l, 12 / t) + u * row(l, 2 / u) + w * row(z, 1 / w)
    price = F(39, 40) * g * a - fixed - four - five
    print(
        "price", a, N, float(fixed), float(five), float(four), float(price), flush=True
    )
    return price


def schedule(N):
    data = []
    for v in [
        800,
        1000,
        1200,
        1400,
        1550,
        1700,
        1850,
        2000,
        2250,
        2500,
        2800,
        3200,
        3600,
        4000,
        4500,
        5000,
        5500,
        6000,
        6500,
        7000,
        7500,
        8000,
        8500,
        9000,
        9500,
    ]:
        setup(v)
        a = (
            F(9, 2)
            if v < 1100
            else F(17, 4)
            if v < 2100
            else F(15, 4)
            if v < 3700
            else F(13, 4)
            if v < 6100
            else F(11, 4)
        )
        print("V", v, flush=True)
        data.append((v * 1000, max(0, int(plan(a, 8, N)))))
    print("data", data, flush=True)
    return data


def verify(data):
    t = freq.prepare()
    price = freq.envelope(data)
    high = (0, 0, 0, 0)
    for s in range(311):
        for c in range(min(224, (620 - s) // 2) + 1):
            v = 346000 + p.up(49760 * freq.bound(s, c), freq.D)
            z = freq.cap(t, s, c) + freq.T
            high = max(high, (p.up(2 * freq.T * price(v), z), v, s, c))
    from math import log2

    print("high", high, 200 - log2(high[0]), flush=True)
    return high[0]


def certify():
    from math import comb

    from early import endpoint, order, rec, rr
    from first import divergence, geometry

    freq.constants()
    geometry()
    divergence()
    endpoint()
    assert sh.exponential_under(sh.RATE, 14) > 2
    assert 6 * 1024 <= 48 * 129 and 48 * 141 <= 7 * 1024
    assert 12 * 1024 + 64 * 32 == 14 * 1024
    assert 16 * 1024 >= 15808 and 24 * 1024 <= 29888
    assert 15808 + 65 * 128 <= 24 * 1024 <= 29 * 1024 <= 29888
    for g in range(8):
        for h in range(2):
            J = {
                j
                for j in range(512)
                if not (224 <= j < 352 and j % 16 == g)
                and not (384 <= j < 416 and j % 2 == h)
            }

            def detect(j):
                return (
                    7 if 224 <= j < 352 and j % 16 < 8 else 4 if 384 <= j < 416 else 8
                )

            for intervals, counts in [
                ([range(272, 512)], (168, 35, 16)),
                ([range(192, 232), range(240, 272)], (48, 21, 0)),
            ]:
                cells = set().union(*intervals) & J
                assert (
                    tuple(sum(detect(j) == p for j in cells) for p in [8, 7, 4])
                    == counts
                )
            assert all(
                j in J and detect(j) == 8
                for j in list(range(192)) + list(range(232, 240))
            )
            loss = F(4 * comb(10, 2), order**2)
            for i in range(-1, 10):
                for z in range(1 if i == -1 else 2):
                    start, n = {
                        (6, 0): (416, 32),
                        (7, 0): (352, 32),
                        (8, 0): (240, 16),
                        (9, 1): (960, 64),
                    }.get((i, z), (448, 64))
                    live = [
                        j % 512
                        for j in range(start, start + n)
                        if i == -1 or (j >> i) & 1 == z
                    ]
                    assert start % n == 0 and len(live) in (16, 32, 64)
                    if start == 240:
                        assert tuple(
                            sum(detect(j) == p for j in set(live) & J)
                            for p in [8, 7, 4]
                        ) == (8, 7, 0)
                    else:
                        assert all(j >= 272 and j in J and detect(j) == 8 for j in live)
                    loss += (
                        (order - 1)
                        * F(order - 1, order - 2) ** 10
                        * rec((1,) * len(live), 1, 16)
                        / (order if i != -1 else 1)
                    )
            assert loss < F(1, 2**184)
    assert rr ** (2048 * 45) < F(101, 100)
    assert rr ** (128 * 300) < F(1001, 1000)
    assert sum(comb(2048 * 1024, i) * F(-99, 2**32) ** i for i in range(4)) > F(
        100, 105
    )


def total(h):
    def bit(b):
        return F(1, 2**b)

    s = F(101, 100)
    main = F(h, 2**200)
    e = (
        bit(164)
        + s**7
        * (
            64 * bit(151)
            + bit(148)
            + bit(160)
            + 512 * bit(160)
            + 80 * bit(160)
            + 512 * bit(162)
            + F(105, 100) * (main + bit(157))
        )
        + F(39, 40) ** 4096
    )
    print("in units of 2^-140", float(e * 2**140))
    assert e < bit(140)


if __name__ == "__main__":
    certify()
    total(verify(schedule(6500)))

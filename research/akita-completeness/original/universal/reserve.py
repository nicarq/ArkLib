from fractions import Fraction as F
from functools import cache

import dense
import gram5 as gram
from grouped import raw, tile
from m5 import (
    certify,
    charge,
    distribution,
    logup,
    major,
    p,
    row,
    series,
    setup,
    sh,
    upper,
)

assert __debug__
MAX_TILT = F(9, 2)
UNIT = 2**192
plain = p.kernel


@cache
def ratios():
    count = p.counts(1)
    price = []
    for i, c in enumerate(count):
        x = F(i - 96, 20)
        h = x / 4 + F(3, 5) * x**2
        if i >= 96:
            assert c > 0
            h = max(h, F(3, 4) * (502 - (c - 1).bit_length()))
        price.append(p.exp2up(1 + h))
    z = sum(c * a for c, a in zip(count, price, strict=True))
    assert max(price) * 2**512 < z * 2**128
    return [p.up(UNIT * z, w << 512) for w in price]


@cache
def kernel(n, a):
    if n in (4, 5):
        return plain(n, a)
    if n in (14, 15):
        y = plain(n - 11, a)
        r = ratios()
        return [
            p.up(max(v * w for v, w in zip(y[i : i + len(r)], r, strict=True)), UNIT)
            for i in range(len(y) - len(r) + 1)
        ]
    assert n == 24
    y = kernel(14, a)
    c = p.counts(1)
    return [
        p.up(sum(v * w for v, w in zip(y[i : i + len(c)], c, strict=True)), 2**512)
        for i in range(len(y) - len(c) + 1)
    ]


@cache
def curve(n, a, N, binary=None):
    if binary is None:
        binary = n in (4, 14)
    mean, hinge = sh.compare(N)
    z = series(n, a, F(7))
    assert len(hinge) + 148 < len(z)
    unit = 100 * sh.SCALE

    def amount(j):
        x, y, _, c = z[j]
        h = x * unit**2 + y * unit * mean + c * hinge[0]
        h += sum(u * v[2] for u, v in zip(hinge[1:], z[j + 1 :]))
        return charge(p.up(h, unit**2))

    return major([amount((i + 1) // 2 + (3 if binary else 0)) for i in range(290)])


def layout():
    S = {tile(r, b) for r in [12, 13, *raw] for b in range(4)}
    assert len(S) == 36
    A = set(range(10, 14)) | set(range(16, 24))
    B = {14, 15, 29}
    assert len(A & S) == 8 and len(B & S) == 1
    assert [
        len(set(range(a, b)) & S) for a, b in [(0, 10), (24, 29), (30, 34), (34, 64)]
    ] == [4, 3, 4, 16]
    assert (2 * 8 * 4) * 128 < 18000 - 300
    assert F(2**32, 2**32 - 99) ** (128 * 300) < F(1001, 1000)


law = distribution([1, 2, 2, 2] * 2)


def net_price(a, N):
    assert 0 < a <= MAX_TILT

    def y(n, r, j=1):
        return charge(sh.price(n, r, a, F(7, j), N))

    fee = max(
        0,
        *[
            w * (y(n, r, 2) / 2 - y(n, r))
            for n in [5, 15]
            for w, r in [(64, 0), (16, 224)]
        ],
    )
    fixed = (
        128 * y(15, 0)
        + 112 * y(5, 0)
        + 32 * y(15, 224)
        + 16 * y(5, 224)
        + 24 * y(24, 224)
        + fee
    )

    def five(n):
        f = curve(n, a, N)
        return F(4, 5) * logup(
            sum(x * upper(F(5, 4) * f(16 * j)) for j, x in enumerate(law)) / 16**8
        )

    first = 32 * five(15) + 48 * five(5)
    rest = F(9, 15) * row(curve(14, a, N), 15) + F(6, 15) * row(curve(4, a, N), 15)
    net = F(39, 40) * F(512, 7) * a - fixed - first - rest
    print("net", a, N, float(fixed), float(first), float(rest), float(net), flush=True)
    return net


def plan(a, N):
    return max(0, int(net_price(a, N)))


def initialize():
    p.kernel = kernel
    p.reduced = dense.reduced
    layout()
    certify()


steps = {
    7000: [18, 17, 17, 16, 16, 15, 15, 15, 14, 13, 13, 12, 11, 11, 10, 9, 9, 8],
    7500: [18, 17, 16, 16, 15, 15, 15, 14, 14, 13, 12, 12, 11, 10, 10, 9, 9, 8],
    8000: [17, 16, 16, 15, 15, 15, 14, 14, 13, 13, 12, 12, 11, 10, 9, 9, 8, 8],
    8500: [17, 16, 15, 15, 15, 14, 14, 13, 13, 12, 12, 11, 11, 10, 9, 9, 8, 8],
    9000: [16, 16, 15, 15, 14, 14, 14, 13, 13, 12, 12, 11, 10, 9, 9, 8, 8, 7],
    9500: [16, 15, 15, 14, 14, 14, 13, 13, 12, 12, 11, 11, 10, 9, 8, 8, 7, 7],
    10000: [15, 15, 14, 14, 13, 13, 13, 12, 12, 11, 11, 10, 9, 9, 8, 8, 7, 6],
    10500: [15, 15, 14, 13, 13, 12, 12, 12, 12, 11, 10, 10, 9, 8, 8, 7, 7, 6],
    11000: [15, 14, 14, 13, 12, 12, 12, 11, 11, 11, 10, 9, 9, 8, 7, 7, 6, 6],
    11500: [14, 14, 13, 12, 12, 12, 11, 11, 11, 10, 9, 9, 8, 8, 7, 6, 6, 5],
    12000: [14, 13, 12, 12, 12, 11, 11, 11, 10, 9, 9, 9, 8, 7, 6, 6, 6, 5],
    12500: [13, 12, 12, 11, 11, 11, 11, 10, 10, 9, 9, 8, 7, 7, 6, 6, 5, 4],
    13000: [12, 12, 11, 11, 11, 10, 10, 9, 9, 9, 8, 7, 7, 6, 6, 5, 4, 4],
    13500: [11, 11, 10, 10, 10, 9, 9, 8, 8, 8, 8, 7, 6, 6, 5, 4, 4, 3],
    14000: [11, 11, 10, 9, 9, 9, 9, 8, 8, 8, 7, 7, 6, 5, 4, 4, 3, 3],
}


def grid(price=plan, prepare=setup):
    data = {N: [] for N in gram.ns}
    for i, v in enumerate(gram.vs):
        curve.cache_clear()
        prepare(v)
        print("grade", v, flush=True)
        for N in gram.ns:
            data[N].append(price(F(steps[N][i], 4), N))
    print("grid", data, flush=True)
    return data


CAPS = [268, 250, 217, 184, 151, 120, 88, 56, 30]
SMALL = [303, 295, 287, 279, 266, 235, 203, 169, 125]


def verify(data, first=150, caps=CAPS, small=SMALL, extra=F(0)):
    from padding import DELTA, digits, geometry

    table = gram.grade(data)
    assert table[7000][0] >= first
    assert len(gram.vs) == 18 and len(gram.ns) == 15
    assert 5 * 2 * 56 * 224 == 125440
    assert 2 * 10 * 64 * 56 == 71680
    ks = [6, 5, 5, 4, 4] + [3] * 9 + [1]
    for i, (n, k) in enumerate(zip(gram.ns, ks, strict=True)):
        v = table[n + 500][k] if k > 1 else 0
        for t, a, b in zip(range(40, 121, 10), caps, small, strict=True):
            for r, l in [(t, a), (F(t, 4), b)]:
                assert n * n / gram.V > t * 10**6 + 125440 * k
                assert gram.gain(n, t, r, k) / (10000 * l + 71680 * k) + v >= 154

    density = digits()
    assert (
        density ** geometry() * F(p.exp2up(MAX_TILT * 512 * DELTA), p.ONE)
        < F(105, 100) ** 7
    )

    def cost(n):
        return F(1, 2**n)

    total = (
        extra
        + cost(171)
        + cost(165)
        + cost(173)
        + cost(182)
        + F(101, 100) ** 10
        * (
            64 * cost(151)
            + cost(148)
            + cost(160)
            + 1600 * cost(160)
            + 512 * cost(162)
            + cost(152)
            + F(105, 100) ** 2 * (cost(first) + cost(157) + 3 * 512 * 15 * cost(154))
        )
        + F(39, 40) ** 4096
    )
    print("in units of 2^-139", float(total * 2**139))
    assert total < cost(139)


if __name__ == "__main__":
    initialize()
    verify(grid())

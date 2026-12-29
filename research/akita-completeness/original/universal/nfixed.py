from decimal import ROUND_CEILING, getcontext
from decimal import Decimal as D
from functools import cache
from math import ceil

getcontext().prec = 32
getcontext().rounding = ROUND_CEILING
assert __debug__


def log(x):
    return D(x).ln().next_plus()


def exp(x):
    return D(x).exp().next_plus()


def root(x):
    return D(x).sqrt().next_plus()


LN = log(2)


@cache
def mid(c, mu, k, b):
    d = c - 4760 * k - mu**2
    x = (114 * D(b)) ** 2 / d
    return log(D(c) / d) + log(
        1 + root(x) * exp(x) * (D("1.773") + min(D("1.773"), 2 * root(x)))
    )


@cache
def top(c):
    return min(
        (log(D(t) / (t - 348 - 224 * 517)) + 15 * log(D(t) / (t - 348))) / 2
        + D(40000) / (c - t)
        for t in range(117000, c, 2000)
    )


@cache
def grid(c, m, r):
    return log(D(c) / (c - 4760 * r)) + D(r * m * m) / (c - 4760 * r)


@cache
def clean(c, k, b, m):
    return (
        grid(c, m, 18)
        + 14 * grid(c, m + 1, 1)
        + D(11 * m * m) / c
        + 8 * mid(c, m, k, b)
        + top(c)
        + D(".003")
    )


@cache
def affected(c, m):
    return mid(c, m, 8, "1.51") + grid(c, m, 8) + D(".01")


@cache
def co(c, k, b, m):
    return min(
        (a * affected(a, m) + (c - a) * clean(c - a, k, b, m)) / c
        for a in range(45000, c - 117000, 5000)
    )


@cache
def moments(k, b):
    return [(c, co(c, k, b, 57), co(c, k, b, 17)) for c in range(165000, 390001, 5000)]


@cache
def energy(s, r, z=0):
    return sum(
        n
        * log(
            1 + (1 + D(z)) * sum(exp(s * r * w * j * j) - 1 for j in range(-8, 8)) / 16
        )
        for n, w in [(32, 1), (96, 2)]
    )


@cache
def energyT():
    out = []
    for i in range(50, 465, 25):
        s = D(i) / 10**6

        def high(a, s=s):
            return (log(D(a) / (a - 1038)) + 1023 * log(D(a) / (a - D("3.1")))) / 2 + D(
                2 * 22**2
            ) * s / (1 - 2 * a * s)

        h = min(high(a) for a in range(1040, 500000 // i, 25))
        z = (
            energy(s, 18)
            + 14 * energy(s, 1)
            + energy(s, 8, ".525")
            + h
            + 616 * s
            + D(".003")
        )
        for a in [1, 2, 4, 8, 16]:
            r = energy(a * s, 8, ".63") + energy(a * s, 8, ".001")
            out.append(((z + r / 8 / a) / s, (1 + D(1) / a) / s))
    return out


@cache
def quant(k):
    g, b = next(
        (i, v)
        for n, i, v in [
            (8, 2, "1.018"),
            (20, 2, "1.081"),
            (45, 2, "1.291"),
            (100, 4, "1.212"),
            (180, 8, "1.325"),
        ]
        if n >= k + 4
    )
    p = (k + 2) * LN
    t = ceil(224 * min(v + w * p for v, w in energyT()))
    l = ceil(min(2 * c * (p + log(exp(v) + 63 * exp(w))) for c, v, w in moments(g, b)))
    w = ceil(min(2 * c * (p + log(exp(v) + 5 * exp(w))) for c, v, w in moments(g, b)))
    return t, l, w


@cache
def objective(t, l, d, s):
    X = l + d
    return [
        (Y, (t * log(D(Y) / (Y - l)) / l + s * log(D(Y - l) / (Y - X)) / d) / 2)
        for Y in [
            X + (X * i + 999) // 1000
            for i in list(range(4, 36, 4))
            + list(range(40, 180, 10))
            + list(range(180, 1000, 30))
            + list(range(1000, 4000, 150))
        ]
    ]


@cache
def gridcost(k, a, h):
    t, l, w = quant(k)
    L0 = 1432804 * a
    d = max(w + L0, l) - l + 1432804 * h
    s = 3211264 * (a + 2 * h)
    return objective(t + 110000, l + 58000, d, s)


def calc(n, a, h):
    z = D(1) / 2**162
    prior = D(0)
    for k in range(1, 163):
        v = min((r + D(-n * n * 40) / 21 / y) for y, r in gridcost(k, a, h))
        prior = max(prior, min(D(1), exp(v + D(".0001"))))
        z += prior / 2**k
    return -log(z * D("1.10") + D(1) / 2**168) / LN


def layout(k):
    cols = [k + 512 * i for i in range(60)]
    hm = [p // 16 % 3 for p in cols[:24] if 129 <= p // 48 < 141]
    assert max(hm.count(d) for d in range(3)) <= 1
    assert all(sum(p // 16 % 3 == d for p in cols[:24]) == 8 for d in range(3))
    assert sum(15808 <= p < 24128 for p in cols) <= 18
    donor = k + 29 * 1024 if k < 192 else k + 512 + 23 * 1024
    assert donor in cols and 24128 <= donor < 29888
    residual = 0
    independent = 8
    for p in cols[28:]:
        if p < 15808:
            t = (p - 12288) // 32
            if 66 <= t < 109:
                independent += 1
            else:
                residual += 1
        elif p < 24128 or 24 * 1024 <= p < 29 * 1024:
            continue
        elif p < 29888 or 29920 <= p < 30048:
            independent += 1
        elif p < 30128 or 30448 <= p < 30464 or 30528 <= p < 30536:
            residual += 1
    assert independent <= 14 and residual <= 2
    return residual


def verify():
    from collections import Counter

    assert Counter(layout(k) for k in range(512)) == {0: 296, 1: 200, 2: 16}
    from fractions import Fraction as F

    assert sum(
        (
            F(".281")
            if i == 1
            else F(".029")
            if i == 2
            else F(".0004")
            if i == 3
            else F(".000005")
        )
        / (16 * (F("3.14159") * i / 256 - (F("3.14160") * i / 256) ** 3 / 6))
        for i in range(1, 129)
    ) < F("1.51")
    assert 31 * (352 * 32 + 8 * 66 * 2048) < 517 * 256**2
    assert (7 * 136**2 + 260**2) * 114**2 < 40000 * 256**2
    assert (7 * 136**2 + 260**2) * 128 < 22**2 * 256**2
    assert 2 * sum(exp(D("-1.35558") * i * i) for i in range(1, 15)) + exp(
        D("-25.8")
    ) < D(".525")
    assert 4 * 64 * 14336 * D(1) / 818745 + 63 * exp(D(-4 * 1432804) / 780000) <= 5
    assert all(quant(k)[1] <= quant(k + 1)[1] for k in range(1, 162))
    assert all(quant(k)[2] <= quant(k + 1)[2] for k in range(1, 162))
    assert all(quant(k)[0] <= quant(k + 1)[0] for k in range(1, 162))


def table():
    for n in (
        7000,
        8000,
        9000,
        10000,
        11000,
        12000,
        13000,
        14000,
        15000,
        17000,
        20000,
        25000,
        30000,
        33000,
        34000,
        35000,
    ):
        values = [int(calc(n, 4, h) * 100) - 1 for h in (0, 1, 2)]
        print(n, *values, flush=True)


if __name__ == "__main__":
    verify()
    table()

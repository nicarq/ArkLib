from functools import cache
from math import isqrt

from nfixed import energyT
from nmom import num
from nshift import LN, D, ceil, grades, log, prices, weight


@cache
def terms(g, mode, b, r):
    a = min(1432804 * r, 112 * 224 * r * b)
    return [
        (c, 2 * c * log(v + weight(c, a, b, r) * z) + a, 2 * c * log(v + 63 * z))
        for c, v, z in prices(g, mode)
    ]


@cache
def qnew(i, mode, b, r, c1, c2):
    g = next(j for j, gr in enumerate(grades) if 4 * gr[0] >= i + 28)
    p = D(i) * LN / 4
    l = min(ceil(2 * c * (p + c1) + v) for c, _, v in terms(g, mode, b, r))
    w = min(ceil(2 * c * (p + c2) + v) for c, v, _ in terms(g, mode, b, r))
    return l, max(l + 1, w)


@cache
def e(i, c0):
    return 224 * ceil(min(v + w * (D(i) * LN / 4 + c0) for v, w in energyT()))


@cache
def cuts(option):
    a, b = option
    return log(D(100) / a), log(D(100) / b), log(D(100) / (99 - a - b))


def prof(i, b, h, option):
    mode, r = h
    c0, c1, c2 = cuts(option)
    l, x = qnew(i, mode, b, r, c1, c2)
    return (
        e(i, c0) + 110000 + (224 * 3840 if mode == 3 else 0),
        224 * 224 * r * b + (3211264 if r == 5 else 0),
        l + 58000,
        x + 58000,
    )


@cache
def probs(i):
    return 1 + isqrt(isqrt(2 ** (4 * 256 - i)))


def mass(n, h, b, op):
    val = D(0)
    prev = D(0)
    last = 2**256
    for k in list(range(1, 65)) + list(range(68, 649, 4)):
        p = probs(k)
        prev = max(prev, min(D(1), num(*prof(k, b, h, op), n)))
        val += prev * (last - p)
        last = p
    return (val + last) / 2**256


def whole(n, h, op):
    m = {
        b: mass(n, h, b, op)
        for b in (4, 9, 16, 25, 32, 36, 40, 44, 49, 52, 55, 56, 57, 58, 59, 60, 62, 64)
    }
    ks = sorted(m)
    q = 2**32 - 99

    def value(z, d):
        return max(m[b] * (z + d - a) / z for a, b in zip([0] + ks, ks))

    return (
        -log(
            min(
                max(
                    value(z, 16),
                    sum(value(z, d * d) for d in range(-8, 8)) * 2**32 / (16 * q)
                    + D(12) * value(z, 64) / q**4,
                )
                for z in range(2, 55)
            )
            * D("1.10")
            + D(1) / 2**168
        )
        / LN
    )


if __name__ == "__main__":
    assert all(probs(i) ** 4 >= 2 ** (4 * 256 - i) for i in range(1, 649))
    for n in (12000, 7000, 10000, 15000, 20000, 33000):
        print(
            n,
            *[
                int(100 * whole(n, h, (24, 24))) - 1
                for h in ((0, 5), (2, 5), (0, 4), (1, 4), (2, 4), (3, 4))
            ],
            flush=True,
        )

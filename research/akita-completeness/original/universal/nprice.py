from functools import cache
from math import log as fl

from nfixed import LN, D, ceil, exp, log, moments, quant


@cache
def bounds(k, b, h):
    t, l, _ = quant(k)
    a = min(4 * 1432804, 112 * 896 * b)
    box = l
    cost = (
        box
        if not a
        else min(
            box + a,
            min(
                a
                + ceil(
                    2
                    * c
                    * (
                        (k + 2) * LN
                        + log(
                            exp(v)
                            + exp(z)
                            * (D(4 * 112 * 896 * b) / a + 63 * exp(D(-a) / (2 * c)))
                        )
                    )
                )
                for c, v, z in moments(
                    *next(
                        (i, r)
                        for n0, i, r in [
                            (8, 2, "1.018"),
                            (20, 2, "1.081"),
                            (45, 2, "1.291"),
                            (100, 4, "1.212"),
                            (180, 8, "1.325"),
                        ]
                        if n0 >= k + 4
                    )
                )
            ),
        )
    )
    R = l + 58000
    X = max(l, cost) + 58000 + 1432804 * h
    t += 110000
    s = 224 * 896 * b + 2 * h * 3211264
    return t, s, R, X


def event(k, b, h, n):
    t, s, R, X = bounds(k, b, h)

    def raw(y):
        return (
            t * fl(y / (y - R)) / R
            + s * fl((y - R) / (y - X)) / (X - R)
            - 80 * n * n / 21 / y
        ) / 2

    y = min(
        (
            X + ceil(X * i / 1000)
            for i in (
                4,
                8,
                12,
                16,
                20,
                25,
                30,
                40,
                50,
                65,
                80,
                100,
                125,
                150,
                200,
                250,
                300,
                400,
                500,
                600,
                750,
                1000,
                1500,
                2000,
                3000,
            )
        ),
        key=raw,
    )
    return min(
        D(1),
        exp(
            (
                t * log(D(y) / (y - R)) / R
                + s * log(D(y - R) / (y - X)) / (X - R)
                + D(-80 * n * n) / 21 / y
            )
            / 2
        ),
    )


def hexp(n, h):
    mass = {}
    for b in (4, 9, 16, 25, 32, 36, 40, 44, 49, 52, 56, 58, 60, 62, 64):
        val = D(1) / 2**162
        prev = D(0)
        for k in range(1, 163):
            prev = max(prev, event(k, b, h, n))
            val += prev / 2**k
        mass[b] = val

    knots = sorted(mass)
    q = 2**32 - 99

    def upper(z):
        def val(x):
            return max(mass[b] * (z + x - a) / z for a, b in zip([0] + knots, knots))

        root = max(
            val(16),
            sum(val(d * d) for d in range(-8, 8)) * 2**32 / (16 * q)
            + D(12) / q**4 * val(64),
        )
        return root

    m = min(upper(z) for z in range(2, 80))
    return (
        -log(D("1.10") * m + D(1) / 2**168 + (D(1) / 2**126 if n < 20000 else D(0)))
        / LN
    )


if __name__ == "__main__":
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
        print(n, *[int(100 * hexp(n, h)) - 1 for h in (0, 1, 2)], flush=True)

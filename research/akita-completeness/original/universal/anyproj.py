import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from fractions import Fraction as F
from functools import cache
from math import ceil, comb

from certificate import P, cos_range, exp_up, sin_range

assert __debug__
D = 10**18
p = F(49, 200)


@cache
def density(n):
    return max(
        F(comb(128 - n, 31 - i), 2**98) / (p**i * (1 - p) ** (n - i))
        for i in range(max(0, n - 97), min(31, n) + 1)
    )


@cache
def atom(j, d):
    probs = [F(1)] + [F(0)] * (2**d - 1)
    for _ in range(j):
        probs = [
            (1 - p) * x + p / 2 * (probs[i - 1] + probs[(i + 1) % len(probs)])
            for i, x in enumerate(probs)
        ]
    assert max(probs) == probs[0]
    return probs[0]


def root(x, m):
    h = ceil(float(x) ** (1 / m) * D)
    while F(h, D) ** m < x:
        h += 1
    return F(h, D)


@cache
def guess(j, d, m):
    c = F(641, 1000) if d == 4 else F(0)
    r = c**m + (1 - c**m) * atom(j, d)
    n = min(range(80, 121, 2), key=lambda n: float(density(n + 7)) ** j * float(r) ** n)
    return root(density(n + 7) ** j * r**n, m)


def factor(J, d, m):
    return min(guess(j, d, m) for j in range(2, J + 1, 2))


@cache
def S(d):
    return F(
        ceil(
            10**8
            * sum(F(P, 2 * sin_range(512 * h // (2**d))[0]) for h in range(1, 2**d))
        ),
        10**8,
    )


def envelope(J, a):
    t = 0
    for m in range(1, 17):
        coeff = [1]
        for w in [1307, 1000, 708, 542] * 4:
            if a > 0:
                b = sum(
                    factor(J, d, m) * ((1 + F(w, 1000) * a * S(d)) ** 8 - 1)
                    for d in range(1, 5)
                )
            else:
                b = sum(
                    factor(J, d, m) * (2 ** (-d * a) - 2 ** (-(d - 1) * a))
                    for d in range(1, 5)
                )
            b = F(ceil(10**18 * b), 10**18)
            coeff = [x + b * y for x, y in zip(coeff + [0], [0] + coeff)]
        t += coeff[m]
    return t


def exp(x):
    return F(exp_up(x), P)


def angular(s):
    assert 64 * 14336 < 958**2
    assert cos_range(16)[0] >= F(995, 1000) * P
    t = F(7, 10000) * s
    den = 1 - 4760 * t
    a = 1 - exp(-((s - 1000 * t) ** 2) / (4 * t))
    c = max(t * x * x + s * (60 - F(995, 1000) * x) + 1190 * s * s for x in [500, 958])
    y = F(1002, 1000) * (
        exp(t * 3584 / den) / (a * den) + 32 * exp(c) * (1 + t * (958**2 - 500**2))
    )
    return ceil(100 * y)


def check():
    assert 2 * F(1307, 1000) ** 2 >= 2 + F(141422, 100000)
    assert 2 * F(708, 1000) ** 2 >= 1
    assert 2 * F(542, 1000) ** 2 >= 2 - F(141421, 100000)
    assert F(141421, 100000) ** 2 < 2 < F(141422, 100000) ** 2
    assert F(P, 8 * sin_range(32)[0]) < F(641, 1000)
    assert (
        min(
            sum(
                (8 * (256 * b + c - 16768)) % 11 <= 2
                for b in range(110)
                if 16768 <= 256 * b + c < 28032
            )
            for c in range(256)
        )
        == 12
    )
    for J, t in [(4, 6), (6, 9), (8, 12), (10, 13), (12, 15)]:
        a = envelope(J, F(t, 100))
        assert a < F(1, 1000)
        eta = F(2**32, 2**32 - 99) ** 2048
        assert eta * F(1000000002, 10**9) < F(10001, 10000)
        s = 3 if J == 12 else 2 if J >= 6 else 1
        b = envelope(J, -s)
        assert b < F(1, 2000)
        y = angular(F(t, 100))
        assert y <= {4: 179, 6: 210, 8: 283, 10: 320, 12: 433}[J]
        print(J, t, float(a), s, float(b), y)


if __name__ == "__main__":
    check()

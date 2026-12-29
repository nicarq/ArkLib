from fractions import Fraction as F
from functools import cache
from math import factorial, gcd

q = 2**32 - 99
assert __debug__


def coslo(x):
    return sum(
        (-1) ** j * x ** (2 * j) / factorial(2 * j) for j in range(33)
    ) - x**65 / factorial(65)


def cap(period, coeff):
    r = period // 16
    m = (q + period // 2) // period
    assert gcd(m, q) == 1
    err = F(r - 1, 2 * r) + F(8 * abs(period * m - q), period)
    a, b, c = coeff
    assert min(coeff) >= 0 and (
        a - 4 * b + 9 * c >= 0 if b >= 6 * c else 3 * c * (a - 3 * c) >= b * b
    )

    def one(d):
        z = 8 - d + err
        u = F(355, 113) * z / 8
        return d * d + sum(
            k * (1 - (coslo(j * u) if z < 8 else (-1) ** j))
            for j, k in enumerate(coeff, 1)
        )

    best = max(one(d) for d in range(9))
    return F(-(-best.numerator * 10**6 // best.denominator), 10**6)


@cache
def moments(coeff):
    t = {0: F(1)}
    out = []
    for _ in range(41):
        out.append(t[0])
        t = {
            n: sum(
                k * (t.get(n - j, 0) + t.get(n + j, 0)) / 2
                for j, k in enumerate(coeff, 1)
            )
            for n in range(min(t) - 3, max(t) + 4)
        }
    return out


def m(coeff, s):
    x = sum(coeff) * s
    assert x > 0 and x <= 2
    v = sum(
        a * s**j / factorial(j) for j, a in enumerate(moments(coeff))
    ) + 2 * x**41 / factorial(41)
    return v / sum(x**j / factorial(j) for j in range(41))


def e(x):
    assert x >= 0
    z = x / 1024
    assert z < 1
    v = sum(z**j / factorial(j) for j in range(21)) + 2 * z**21 / factorial(21)
    h = -(-v.numerator * 10**22 // v.denominator)
    return F(h, 10**22) ** 1024


def evaluate(j, b):
    coef = tuple(F(x, 2) for x in b)
    v = cap(16 ** (j + 1), coef)
    out = []
    for dose in range(19, 32):
        s = F(dose, 2000)
        A = m(coef, s) ** 32 * m(coef, 2 * s) ** 96 + F(10, q**4)
        probs = [A * e(s * (224 * v - t)) for t in range(9000, 14001, 500)]
        out.append(
            [max(0, (p.denominator // p.numerator).bit_length() - 1) for p in probs]
        )
    return v, list(map(max, zip(*out)))


if __name__ == "__main__":
    for j, bs in (
        (0, [(66, 5, 0), (66, 0, 0)]),
        (2, [(62, 11, 3)]),
        (3, [(60, 13, 5)]),
    ):
        vals = []
        for b in bs:
            v, u = evaluate(j, b)
            print(j, b, v, *u, flush=True)
            vals.append(u)
        print(j, "best", *map(max, zip(*vals)), flush=True)
    a = (60, 13, 5)
    assert all(
        cap(16 ** (j + 1), tuple(F(x, 2) for x in a))
        <= cap(16**4, tuple(F(x, 2) for x in a))
        for j in range(4, 8)
    )

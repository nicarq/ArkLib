from functools import cache
from math import isqrt

from lowerpair import F, digit, down, unit, up, wave

assert __debug__


def root(x):
    return F(isqrt((x * unit**2) // 1) + 1, unit)


@cache
def aliases(n):
    def value(k):
        return digit(k)[1]

    def single(i):
        return value(n + 16 * i) + value(n + 16 * i + 128)

    def pair(i, j, c):
        return up(
            sum(
                value(n * (1 + c) + 16 * (i + j) + t)
                * value(n * (1 - c) + 16 * (i - j) + t)
                for t in (0, 128)
            )
        )

    rows = [[single(i) for i in range(8)]] + [
        [pair(i, j, c) for i in range(8) for j in range(8)] for c in (0, 1)
    ]
    factors = [(down(x[0] ** 4), up(sum(y**4 for y in x))) for x in rows]
    data = []
    r = value(n)
    q = value(n + 128)
    u = value(2 * n)
    for s in range(32):
        for b in range((31 - s) // 2 + 1):
            p = 31 - s - 2 * b

            def term(index, s=s, p=p, b=b):
                return (
                    factors[0][index] ** s
                    * factors[1][index] ** p
                    * factors[2][index] ** b
                )

            tail = up(term(1) - term(0))
            ordinary = down(r ** (s + 2 * p) * u**b)
            odd = up(
                (
                    (r + q) ** s * (r * r + q * q) ** p
                    - (r - q) ** s * (r * r - q * q) ** p
                )
                * u**b
                / 2
            )
            even = up(
                (
                    (r + q) ** s * (r * r + q * q) ** p
                    + (r - q) ** s * (r * r - q * q) ** p
                )
                * u**b
                / 2
            )
            short = up(
                (r * r + q * q + 2 * q**3 / r) ** (s // 2)
                * (r + q**3 / r**2) ** (s % 2)
                * (r**4 + q**4) ** (p // 2)
                * r ** (2 * (p % 2))
                * u**b
            )
            data.append(
                (
                    tail,
                    odd,
                    even - ordinary,
                    short,
                    short - ordinary,
                    ordinary + F(1, unit),
                )
            )
    t, o, e, a, d, v = map(max, zip(*data, strict=True))
    error = t + o**4 + e**4 + 4 * a**3 * d
    phase = F(44, 7) * n * F(15, 512)
    return up(2 * error + phase * v**4 * (1 + phase / 2))


def difference():
    total = 0
    for n in range(1, 9):
        coeff = 1 / wave(n * 8)[0]
        total += coeff * aliases(n) / (2 if n == 8 else 1)
    return up(total * F(".014163") * F(15, 16))


def verify():
    delta = difference()
    print("Middle-digit conditional displacement", float(delta))
    print([round(float(aliases(n)), 6) for n in range(1, 9)])
    assert delta < F(".01413")
    norm = F("1.759e-6")
    p = F(85, 4) * 2 * 4 * 31**2 * norm / 256**2
    assert (root(22 * norm) + root(p)) ** 2 < F(".000073")


if __name__ == "__main__":
    verify()

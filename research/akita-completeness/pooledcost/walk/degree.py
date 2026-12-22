from fractions import Fraction as F
from math import ceil, isqrt, factorial, comb


def up(x, u=10**15):
    return F(isqrt(ceil(x * u * u) - 1) + 1, u) if x else F()


a, b, gamma = F(3, 5), F(37, 25000), F(200, 199)
d = a + b
S = 512 * 10**9
g = S - a * 509958579976
rr = 5 * gamma / g
s = rr * S


def verify():
    coeffs = [F(1), -F(355, 226)] + [F(0)] * 19
    for j in range(1, 11):
        coeffs[2 * j] = F((-1) ** (j + 1), (2 * j - 1) * factorial(2 * j))
    worst = F(1)
    for i in range(60):
        shift = [
            sum(coeffs[j] * comb(j, k) * i ** (j - k) / 10**j for j in range(k, 21))
            for k in range(21)
        ]
        bern = [
            sum(shift[j] * F(comb(k, j), comb(20, j)) for j in range(k + 1))
            for k in range(21)
        ]
        worst = min(worst, min(bern))
    print("Bernstein minimum on 60 subintervals", worst, float(worst))
    assert worst >= -F(349, 1000)
    assert F(349, 1000) + F(6, 1024) + F(1, 2050) < F(356, 1000)
    assert 1 / (3 - F(27, 6 * 1024**2)) < F(356, 1000)


def loss(n, full=True):
    assert n >= 1024
    A = F(2 * n + 1, 2 * n * (n + 1))
    L = F(356, 1000 * n)
    R = F(1, n * (n + 2))
    U = F(1, 2 * n * (n + 1))
    B = 2 * (U + R)
    D = (A + L) / 2
    t = a / (2 * d)
    if full:
        return s * F(106, 333) * (
            B * (1 - t) + up(D * D * b / d + (t * B) ** 2, 10**24)
        ) + 2 * rr / (n * n)
    return s * F(106, 333) * (B + D * up(b / d)) + 2 * rr / (n * n)


def main():
    verify()
    print("n, new uniform width in ppb, simpler width, prior width")
    for n in [
        1024,
        1360,
        1376,
        1377,
        1400,
        1536,
        2000,
        2048,
        4096,
        8192,
        16384,
        65536,
        262144,
        2383611,
    ]:
        print(
            n,
            ceil(10**9 * loss(n)),
            ceil(10**9 * loss(n, False)),
            ceil(10**9 * s * up(b / d / n) / 4),
        )
    for full in [True, False]:
        n = next(n for n in range(1024, 4000) if 10**9 * loss(n, full) <= 100309)
        print(
            "first sufficient degree in this comparison",
            full,
            n,
            ceil(10**9 * loss(n, full)),
            ceil(10**9 * loss(n - 1, full)),
        )


if __name__ == "__main__":
    main()

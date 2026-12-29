import sys
from fractions import Fraction as Q
from functools import cache
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))

from certificate import CYL, MASS, P, cos_range
from dual import root
from earlier import abs_hat


@cache
def price(m, L):
    c = [max(abs(x) for x in cos_range(512 * j // L)) for j in range(L)]
    y = sum(z**m for z in c)
    z = 0
    for n, k, f, w in CYL:
        v = sum(((n - k) * P + k * x) ** m for x in c)
        a = v**n * y ** len(f)
        b = (L * (n * P) ** m) ** n * (L * P**m) ** len(f)
        z += w * root(a * (10**10) ** m, b, m)
    return Q(z, MASS * 10**10) ** m


def check():
    f = [abs_hat([1] * 16, i) for i in range(256)]
    M = [
        max(sum(f[(i + 16 * j) % 256] for j in range(0, 16, k)) for i in range(256))
        for k in [1, 2, 4, 8]
    ]
    for x, y in zip(M, [186, 69, 14, 2]):
        assert x**128 < 2**y
    for m in [32, 36, 40, 44]:
        beta16 = price(m, 8) * 2 ** (16 + 7)
        beta8 = price(m, 4) * 2**7
        beta4 = price(m, 2) * 2**7
        beta2 = Q(1, 2**91)
        err = sum(b * x**128 for b, x in zip([beta16, beta8, beta4, beta2], M))
        print(
            m,
            [
                (x.denominator // x.numerator).bit_length() - 1
                for x in [beta16, beta8, beta4, beta2, err]
            ],
        )
    assert err < Q(1, 2**47)
    C = sum(
        comb(16, j)
        * sum((-1) ** a * comb(8 * j, a) * comb(128 - 8 * j, 31 - a) for a in range(32))
        ** 2
        for j in range(17)
    )
    assert C * 2**13 < 2**212
    prices = [
        price(44, 8) * 2 ** (16 + 112),
        price(44, 4) * 2**112,
        Q(1, 2**98),
        Q(1, 2**13),
    ]
    for t in range(1, 9):
        q = 32 // t
        assert 2 * t * q <= 64
        print(t, q)
    err = sum(b * x**64 for b, x in zip(prices, M))
    print(float(err))
    assert err < Q(1, 4096)


if __name__ == "__main__":
    check()

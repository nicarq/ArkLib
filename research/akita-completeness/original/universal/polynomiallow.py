from functools import cache
from math import ceil, log2

from blocklow import CUTS, subgroup
from dyadic import cell, rep
from weightedlow import charge

assert __debug__

A = (60, 100, 80, 16)
B = (60, 130, 105, 22)
C = (60, 100, 95, 17)
U = 2000
DEN = U**4


@cache
def moments(coeffs, h, l, n):
    c = [0] + [v * U ** (3 - j) for j, v in enumerate(coeffs)]
    poly = [1]
    x = [1]
    vals = cell(h, l)
    for j in range(1, 49):
        prod = [0] * (len(poly) + 4)
        for i, a in enumerate(poly):
            for k, v in enumerate(c):
                prod[i + k] += a * v
        poly = prod
        x.append(sum(v * w for v, w in zip(poly, vals)))
    assert min(x) >= 0
    return rep(tuple(x), n)


@cache
def spectra(coeffs, n):
    prev = (0,) * 49
    rows = []
    for t in CUTS:
        z = moments(coeffs, *subgroup(t), n)
        assert all(x >= y for x, y in zip(z, prev))
        rows.append(tuple(x - y for x, y in zip(z, prev)))
        prev = z
    return tuple(zip(*rows))


def price(coeffs, n, e, l):
    weights = [charge(e, l, j) for j in [0] + [t + 1 for t in CUTS[:-1]]]
    trials = []
    for i, v in enumerate(spectra(coeffs, n)):
        if not i or i % 2:
            continue
        y = sum(a * b for a, b in zip(v, weights)) * 2**148
        u = ceil(2 ** ((log2(y.numerator) - log2(y.denominator)) / i) / (n * DEN))
        if u > 100000:
            continue
        assert y <= (u * n * DEN) ** i
        trials.append((u, i))
    return min(trials)


def main():
    for coeffs in (A, B, C):
        for e, l in [(7, 5), (8, 5), (7, 6), (8, 6), (4, 4), (2, 2), (12, 0)]:
            u = price(coeffs, 128, e, l)
            v = price(coeffs, 64, e, l)
            print(coeffs, e, l, u, v, 7 * u[0] + v[0])
        nominal = 0
        for a in range(8):
            n = 64 if a == 4 else 128
            nominal += price(coeffs, n, 7 + int(a < 4), 5 + int(1 <= a <= 4))[0]
        print("dense", coeffs, nominal, 40000)


if __name__ == "__main__":
    main()

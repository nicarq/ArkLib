"""Independent checks on the correction, dependent locations and digit moments."""
from fractions import Fraction as F
from itertools import product
from math import comb

import allowance as b
import relations as r


def check_curve(band):
    a, v, rate, pivot = b.polynomials(band)
    raw = b.ref.COEFFICIENTS[band]
    mean = b.ref.plane("residual", band)[0]
    assert pivot == 6980
    best = None
    for energy in range(14337):
        n = energy-4816
        x = F(n, 400)
        true = F(b.ref.quartic(band, energy), 400**4)-1000*mean
        assert true == b.evaluate(a, x)
        y = v[0] + x*(v[1]+x*v[2])
        expected = (x-1)**2*(x-5)*(raw[3]+(x+7)*raw[4])
        error = b.evaluate(b.CORRECTION, x)**2
        assert true-y == expected and true <= y+rate*error
        if expected > 0:
            best = max(best or (F(0), -1), (expected/error, energy))
    assert best == (rate, pivot)
    assert expected > 0 and best[0] > rate*F(999, 1000)


def check_moments(weights):
    powers = [1] + [0]*12
    count = 1
    for w in weights:
        digit = [sum((w*(2*i*i-43))**k for i in range(-8, 8)) for k in range(13)]
        powers = [sum(comb(k, j)*powers[j]*digit[k-j] for j in range(k+1))
                  for k in range(13)]
        count *= 16
    expected = tuple(F(x, count*800**k) for k, x in enumerate(powers))
    assert r.distribution(weights) == expected


def check_split():
    mod = 7
    points = list(product(range(mod), repeat=2))
    branches = ((1, 3), (2, 2))
    outputs = set()
    for x, y in points:
        z = (3*x+5*y+2) % mod
        outputs.add((x, y, z))
        for u, v in branches:
            a, t = 5 + u*x*x + v*z*z, u+v
            left, right = 5 + t*x*x, 5 + t*z*z
            assert t*a == u*left + v*right
            for band in range(4):
                p = b.ref.COEFFICIENTS[band]
                def f(energy):
                    return b.evaluate(p, F(energy-100, 20))
                assert t*f(a) <= u*f(left) + v*f(right)
    assert len(outputs) < mod**3
    assert all(len({(row[i], row[j]) for row in outputs}) == mod**2
               for i, j in ((0, 1), (1, 2), (0, 2)))
    assert len({(x, z) for x, _, z in outputs if x == z}) == mod


def report():
    for band in range(4):
        check_curve(band)
    print("57348 grid comparisons and four tight correction factors")
    leaves = {r.INITIAL}
    for _ in range(2):
        leaves.update({q for row in leaves for q in r.merges(row)})
    assert len(leaves) == 12
    for leaf in sorted(leaves):
        check_moments(leaf)
    print("integer digit moments through order 12 on every shape with at most two merges")
    check_split()
    print("49 affine triples, both replacements, four convex prices")
    paired = [((i % 2),)*4 for i in range(16)]
    independent = list(product(range(2), repeat=4))
    assert all(sum(row[j] for row in paired) == sum(row[j] for row in independent)
               for j in range(4))
    assert sum(map(all, paired)) == 8*sum(map(all, independent))
    print("equal single-word laws with an eightfold difference in a four-word test")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()

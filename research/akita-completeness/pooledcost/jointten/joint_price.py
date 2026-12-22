from fractions import Fraction as F
from functools import cache
from math import ceil, comb

from groups import physical
from hinge import earlier, exact, mass, whole_density
from rowbounds import upper_root
from tariffs import dotpoly, mag, polypowers, spec
from window_prices import SCALE, SHARE, polynomial
from window_rank import OBSERVATIONS, linked, loss, regular

SECOND = exact[(2,)]
FIRST = (F(0), F(1))
SQUARE = (-SECOND, F(0), F(1))


def merge(u, v):
    return tuple(
        sum(comb(k, j) * u[j] * v[k - j] for j in range(k + 1)) for k in range(len(u))
    )


@cache
def reference(base, n):
    polys = tuple(polypowers(base, n))
    grid = tuple(dotpoly(exact, p) for p in polys)
    remainder = tuple(dotpoly(mass, p, True) for p in polys)
    paired = tuple(abs(x) + 2 * y for x, y in zip(grid, remainder, strict=True))
    assert (grid[0], grid[1], remainder[0]) == (1, 0, 0)
    return grid, paired


def scale(vector, r):
    return tuple(y * r**i for i, y in enumerate(vector))


def tests(base, n, weights):
    raw, pair = reference(base, n)
    grid = linked_mass = (1,) + (0,) * n
    assert min(weights) >= 0
    for v in weights:
        grid = merge(grid, scale(raw, v))
        linked_mass = merge(linked_mass, scale(pair, v))
    full = (sum(weights) * mag(base)) ** n
    return grid[n], full, linked_mass[n]


def correction(weights):
    d = sum(weights)
    assert min(weights) >= 0
    return 8 * d * exact[(6,)], d * sum(t**6 for t in spec), 16 * d * mass[(6,)]


@cache
def risks(b):
    cap = 2048 + OBSERVATIONS[b]
    paired = (cap + OBSERVATIONS[b]) // 2
    assert cap <= 5880 and paired <= 4856
    return sum(loss(regular(cap), cap, 1)[-2:]), sum(
        loss(linked(paired), paired, 2)[-2:]
    )


def test_price(b, norms, share, errors=None):
    ordinary, full, paired = norms
    first, second = risks(b) if errors is None else errors
    assert min(norms) >= 0 and 0 < share < 1
    return earlier * (whole_density * ordinary + first * full + second * paired) / share


def parts(mu, n):
    u = upper_root(mu, n, 10**6)
    assert u > 0
    return (n - 1) * u / n, mu / (n * u ** (n - 1))


def terms(b, multipliers, share, errors=None, coefficients=polynomial):
    a, r, c, d = zip(
        *[
            tuple(w * x for x in coefficients(i))
            for w, i in zip(multipliers, physical(b), strict=True)
        ],
        strict=True,
    )
    offset = 8 * (sum(a) + SECOND * sum(c))
    quartic = parts(test_price(b, tests(FIRST, 4, r), share, errors), 4)
    square = parts(test_price(b, tests(SQUARE, 2, c), share, errors), 2)
    last = test_price(b, correction(d), share, errors)
    assert offset > 0 and last >= 0
    return (offset, F(0)), quartic, square, (F(0), last)


def cost(b, multipliers, share):
    return tuple(sum(p) for p in terms(b, multipliers, share))


def adjusted(b, omit):
    return tuple(3 if u in omit else 1 for u in range(10 * b, 10 * b + 10))


def responses(omit, share):
    return sum(sum(cost(b, adjusted(b, omit), share)) for b in OBSERVATIONS) / 1000


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(
        "power and paired norm bound in millionths for sums of linear and centered square terms"
    )
    for base, n in ((FIRST, 4), (SQUARE, 2)):
        print(n, *(ceil(10**6 * v) for v in reference(base, n)[1]))
    print("paired sixth degree error per sign in millionths", ceil(10**6 * mass[(6,)]))
    print("block and both error bounds in units of 2^-80")
    for b in OBSERVATIONS:
        print(b, *(ceil((1 << 80) * v) for v in risks(b)))
    for omitted in ((), (98, 99)):
        print("extra copies at", omitted)
        print("block, center, quartic, square, sixth in billionths")
        for b in OBSERVATIONS:
            print(b, *(ceil(10**6 * v) for v in cost(b, adjusted(b, omitted), SHARE)))
        total = responses(omitted, SHARE)
        print("total in billionths", ceil(SCALE * total))

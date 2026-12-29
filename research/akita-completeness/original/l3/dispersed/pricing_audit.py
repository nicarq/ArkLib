import sys
from fractions import Fraction as F

from zero import SRC

sys.path[:0] = [
    str(SRC / x)
    for x in ("freeprefix", "overlap", "population", "bridge", "separate", "centered")
]
from math import ceil

from column_law import weights
from groups import moments
from hinge import density, earlier, whole_density

laws = weights(1, 1)
p = tuple(
    F(i, 10**15) for i in (580796111909, 327846576866, 53922644222, 0, 0, 0, 1360907618)
)
w = laws[-1][-1]
assert all(z == w for b, _, z in laws if b == 29)
assert F(59, 10000) <= w <= F(16, 1000)
print("old last weight", w)


def cost(h):
    return sum(
        earlier
        * whole_density
        * max(
            z * h * p[0],
            z
            * h
            * sum(u * v * (20 / (z * h)) ** k for k, (u, v) in enumerate(zip(p, y))),
        )
        for b, y, z in laws
        if b != 29
    )


print("old", ceil(10**9 * cost(1)))
for i in range(12, 26):
    v = F(i, 1000)
    h = (1 - 10 * v) / (1 - 10 * w)
    early = cost(h)
    last = (
        earlier
        * 10
        * (
            density
            * v
            * sum(
                u * a * (20 / v) ** k
                for k, (u, a) in enumerate(zip(p, moments("half", (0,))))
            )
            + F(1, 2**59)
        )
    )
    print(i, ceil(10**9 * early), ceil(10**9 * last), ceil(10**9 * (early + last)))


def bound(v):
    grid = moments("half", (0,))
    h = (1 - 10 * v) / (1 - 10 * w)
    early = cost(h)
    last = (
        earlier
        * 10
        * (
            density
            * v
            * sum(u * a * (20 / v) ** k for k, (u, a) in enumerate(zip(p, grid)))
            + F(1, 2**59)
        )
    )
    xs = [
        F(224 * t, 400000)
        for t in [390656, 659910, 461232, 412203, 363817, 315534, 267366, 217111]
    ]
    g = (
        sum(
            sum(
                F(abs(t), 10**6) * x**i
                for i, t in enumerate((-66547, 420846, 68036, 5711, 229))
            )
            for x in xs
        )
        / 2560
    )
    spectral = v * sum(a * (20 * g / v) ** i for i, a in enumerate(p))
    assert spectral < 2**111
    Y = ceil(10**9 * (early + last)) + 8301
    H = ceil(2307 + F(200, 199) * (F(10**9, 65536) + 1686358 + Y))
    print(v, ceil(10**9 * early), ceil(10**9 * last), Y, H)
    return H


assert bound(w) == 2362051
assert bound(F(23, 1000)) == 2353463

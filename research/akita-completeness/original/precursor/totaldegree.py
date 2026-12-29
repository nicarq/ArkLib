from functools import cache
from math import factorial

import integrate as it
import lastcells
import seedprices
import thinrate

assert __debug__
R = 60
B = 114
RATE = 22
P = it.ODD / it.P
Q = it.Q
N = it.N
up = it.up
W = 10**110
IDX = range(R + 1)
FA = [factorial(i) for i in IDX]
KT = [B**i for i in IDX]
DEN = [FA[i] * Q for i in IDX]
assert B <= 4096 * it.F(9927, 10000) * it.P and R <= 60


@cache
def moments(mode, h, bad, x):
    last = value = 0
    out = [W]
    for r, pairs in it.terms(mode, h, bad).items():
        a = min(c + s * x for s, c in pairs if s <= RATE * r)
        for i in range(last + 1, r + 1):
            v = up((r - i) * value + (i - last) * a, r - last)
            out.append(up(W * KT[i] * it.mass(v), DEN[i]))
        last, value = r, a
    assert last == R
    return out


def conv(a, b):
    return [up(sum(a[i] * b[r - i] for i in range(r + 1)), W) for r in IDX]


def include(y, face, bad, x, variable, last_cap=None):
    for (mode, h), n in it.faces.layout(face).items():
        if (mode == 0) == variable:
            if mode == 2 and last_cap is not None:
                a = moments(0, h, bad, last_cap)
            else:
                a = moments(mode, h, bad, x)
            for _ in range(n):
                y = conv(y, a)
    return y


@cache
def fixed(face, bad, last_cap):
    odd = [up(W * KT[r] * P.numerator**r, FA[r] * P.denominator**r) for r in IDX]
    return include(odd, face, bad, 0, False, last_cap)


@cache
def bound(face, x, bad, last_cap=None):
    y = include(fixed(face, bad, last_cap), face, bad, x, True)
    base = it.mass(-B * N)
    costs = [Q]
    for i in IDX[1:]:
        costs.append(up(base * sum(y[:i]), W) + up(Q * FA[i] * y[i], W * KT[i]))
    return min(costs)


def grid(i):
    return [bound(it.faces.MAIN, x, i) for x in lastcells.sc.BREAKS]


def boolean(i, x):
    return max(bound(f, x, i) for f in (it.faces.BROAD, it.faces.EARLY))


def check():
    assert len(lastcells.sc.BREAKS) == 141
    assert {200000, lastcells.sc.CAP}.issubset(lastcells.sc.BREAKS)
    seedprices.verify(it)
    assert R == seedprices.MAX_POWER and RATE == seedprices.RADIUS
    result = lastcells.bill(
        True, separate=True, native=True, price_grid=grid, face_price=boolean
    )
    general = lastcells.bill(True, separate=True, price_grid=grid, face_price=boolean)
    assert general < it.F(304, 1000)
    assert result < it.F(3, 10)


if __name__ == "__main__":
    it.Z.update(it.table())
    it.prepare()
    check()
    thinrate.check(bound)

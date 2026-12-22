from fractions import Fraction as F
from functools import cache
from math import ceil, comb

from early_quotes import book, carried, fm, full, pm, quote, single_side, t
from five_inputs import pair


@cache
def signed(n, m, a, b, p, j):
    return book.phase(m, a, 1, p, n[0], False, j)


@cache
def one(n, m, p, j):
    u = book.phase(m, m, 1, p, n, False, j)
    v = book.phase(m, 4 * m, 1, p, 4, False, j)
    return tuple(
        error_room(book.up(x * y, book.UNIT), m * p) for x, y in zip(u, v, strict=True)
    )


@cache
def error_room(x, r):
    target = 2**101 * x**r + book.UNIT**r
    v = ceil(book.UNIT * ((x / book.UNIT) ** r + 2.0**-101) ** (1 / r))
    while 2**101 * v**r < target:
        v += 1
    while 2**101 * (v - 1) ** r >= target:
        v -= 1
    assert 2**101 * (v - 1) ** r < target <= 2**101 * v**r
    return v


fm.phase = signed
single_side.phase = one


@cache
def error(k):
    return tuple(
        sum(comb(r, j) * pair(j, k) * 56000 ** (r - j) for j in range(1, r + 1))
        for r in range(5)
    )


def signed_mean(p, n, side, k):
    rates = {s: t.root(t.DENSITY / p, s, 10**8) for s in pm.ORDERS}
    fun = (
        (lambda m, s: single_side.kernel(n, m, s, True))
        if side
        else (lambda m, s: fm.upper_kernel((n, True), m, s))
    )
    y = list(fun(0, 1))
    for m in range(1, 5):
        for r in range(m, 5):
            y[r] += min(rates[s] * fun(m, s)[r] for s in pm.ORDERS if m * s <= 64)
    fourth = y[4] + 6 * fm.LOW[2] * y[2] + 4 * fm.LOW[3] * y[1] + fm.LOW[4]
    return tuple(
        t.root(t.up(x), 4, t.SCALE)
        for x in (
            fourth + error(k)[4] * rates[2],
            y[4],
            fm.LOW[4] + error(k)[4] * rates[2],
        )
    )


@cache
def high(p):
    p0 = min(p, F(1, 8))
    cells = full.cells(p0, False)
    u, r = (
        sum(n * cells[k][idx] for k, n in [(4, 25), (2, 8), (6, 28)]) for idx in (0, 1)
    )
    d = carried.EDGE * carried.SCALE * min(60 * 103000, r) + 11
    h = carried.ORIGIN + carried.SLOPE * min(60 * 14336, u)
    return d + max(0, h - 400)


@cache
def curve(n, side, k):
    vals = []
    for p in t.GRIDP:
        a, b, c = signed_mean(p, n, side, k)
        q = high(p)
        vals.append(t.up(a + q + carried.LOW * (16 * b + c)))
        if p in (1, F(1, 64), F(1, 1024)):
            print(
                "event", p, "combined", ceil(vals[-1]), "core", ceil(a), "high", ceil(q)
            )
    return t.tops(vals, 53000)


def exposure(n, side, k):
    G = quote.G
    vmax = F(5, 3) * (t.S - G / 100)
    weight = sum(t.N[i] * t.M[i] * t.P[i][-1] for i in range(4))
    point = F(204, 10**12) + F(1, 2**256)
    knots = curve(n, side, k)

    def bill(mass):
        cost = F(42622, 10**6) * mass
        for z, amt in knots:
            take = min(mass, weight * amt)
            cost += take * max(F(), t.BETA * (F(z, 1600) ** 4 - 1))
            mass -= take
            if mass == 0:
                break
        assert mass == 0
        return cost

    def cap(mass):
        return t.S - (F(3, 5) + t.BETA) * mass

    lo, hi = F(), vmax
    for _ in range(65):
        mid = (lo + hi) / 2
        if cap(mid) >= bill(mid):
            lo = mid
        else:
            hi = mid
    amount = max(bill(hi), cap(lo))
    load = F()
    fees = F()
    delta = F(42622, 10**6)
    for z, size in knots:
        slope = delta + t.BETA * max(F(), F(z, 1600) ** 4 - 1)
        step = weight * size
        if fees + step * slope >= cap(load + step):
            x = (cap(load) - fees) / (slope + F(3, 5) + t.BETA)
            assert 0 <= x <= step and lo <= load + x <= hi
            assert cap(load + x) == fees + x * slope
            assert ceil(
                10**9 * (cap(load + x) + t.S * point) * 5 * quote.TRANS / quote.G
            ) == ceil(10**9 * (amount + t.S * point) * 5 * quote.TRANS / quote.G)
            break
        load += step
        fees += step * slope
    else:
        raise ArithmeticError
    price = 5 * quote.TRANS / quote.G * (amount + t.S * point)
    print(
        "late singles, low blocks, allowance at crossing, price in ppb",
        n,
        k,
        ceil(lo),
        ceil(10**9 * price),
        flush=True,
    )


def label(i):
    return (16768 + 11 * i) // 256


def audit():
    assert __debug__
    from os import environ
    from sys import path

    path.insert(0, environ["SRC"] + "/lowcost")
    from singlelow import T, one_slot

    assert (one_slot() / T) ** 21 < F(1, 2**358)
    assert T * F(2**32, t.Q) ** (21 * 512) < F(201, 200)
    assert T * F(2**32, t.Q) ** (4 * 128) < F(201, 200)
    assert T * (218 * F(1, 2**289) + 1536 * 8 * F(1, 2**1023)) < F(1, 2**256)
    assert (F(1, 2**32 - 99) ** (1024 * 20) * 8 ** (2048 * 103)) < F(1, 2**1023)
    assert 32 * 20 > 6 * 103
    assert 32 * 25 > 6 * 129
    assert (F(1, 2**32 - 99) ** (1024 * 25) * 8 ** (2048 * 129)) < F(1, 2**1023)
    assert T * F(2**32, t.Q) ** (5 * 128) < F(201, 200)
    assert T * (218 * F(1, 2**289) + 2048 * 10 * F(1, 2**1023)) < F(1, 2**256)
    assert carried.ORIGIN + carried.SLOPE * 25 * 14336 > 400
    assert 51000 + t.HI - 400 < 53000
    for r in range(68, 109):
        touch = {
            i
            for i in range(1024)
            if 16768 + 11 * i < 256 * (r + 1) and 16768 + 11 * i + 11 > 256 * r
        }
        whole = {
            i for i in touch if label(i) == r and 16768 + 11 * i + 11 <= 256 * (r + 1)
        }
        assert len(touch) <= 25 and len(whole) >= 22

    def rows(v):
        return [(1024 * b + v - 15808) // 128 for b in range(24, 29)]

    for j in range(512):
        v = 171 * j % 512
        sides = [v, v + 512, (v - 171) % 512, (v - 171) % 512 + 512]
        chosen = [x for w in sides for x in rows(w)]
        assert min(chosen) >= 68 and max(chosen) <= 108 and len(set(chosen)) == 20
        for h in chosen:
            assert all(sum(x != h for x in rows(w)) >= 4 for w in sides)
            assert sum(all(rows(w)[i] != h for w in sides) for i in range(5)) >= 4
    assert sum(t.N) == 512
    print("tail-free local lists and residual densities checked")


if __name__ == "__main__":
    audit()
    for n, side, k in [(4, True, 1), (5, True, 1)]:
        exposure(n, side, k)

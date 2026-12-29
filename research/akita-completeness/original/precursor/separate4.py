import sys
from itertools import combinations
from math import ceil, comb, log2
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "terminal"))
import bias
import columns5
import narrowgrid as ng
from cert4 import rate
from charges4 import RANK, hits
from law import F, Q, exp, p, sqrt_up
from powers5 import fit, shiftpoly
from projective import root
from rare5 import tailfn

from terminal import Q as unit
from terminal import explow

assert __debug__
L = 2**129
cost = 4100
cap = 32 * 2**16
BASE = F(3423, 2)
COIN = F(200, 4096)
BOUND = F(1, 2**190)


def positions():
    assert 4096 * ng.rr ** (16 * 128) < cost
    const = cost * (F(10, L * L) + root(F(1, 16 ** (4 * 63)), 2))
    assert const < F(1, 2**238)
    forbid = 10 * F(Q - 1, p - 1) * 9**8 / L**2
    for r in range(4):
        selected = (7, 8, 10) if r < 2 else (6, 7, 10)
        tiles = (
            (0, 1, 8, 9, 10, 11, 12, 13) if r % 2 == 0 else (2, 3, 4, 5, 6, 7, 14, 15)
        )
        j2 = [8 * t + i for t in tiles for i in range(8)]
        assert len(set(j2)) == 64
        for j in j2:
            assert sum(ng.active(512 * i + 128 * r + j) for i in selected) >= 2
        assert (
            min(sum((t >> i) & 1 == b for t in j2) for i in range(7) for b in (0, 1))
            >= 16
        )
        split = sum(
            forbid + root(ng.rectangle(r, s, j2), 4)
            for k in (1, 2, 3)
            for s in combinations(range(7), k)
        )
        assert cost * split < F(1, 2**68)


def rankbill():
    z = F(0)
    for m, n in enumerate(RANK[1:], 1):
        h = 4 * m - 3 * (n - 1)
        t = 63 - 4 * m + h
        assert 1 <= h and 1 <= t <= 63
        z += comb(16, m) * (F(20, L) + root(F(comb(63, t), 16 ** (4 * h * t)), 3))
    z *= cost
    main = (
        F(2, Q * p**2)
        + F(10**6 + 6 * cap, Q**2)
        + F(7, Q * 2**68)
        + F(1, 2**238)
        + z / Q
    )
    print("rank", -log2(z), "regular", -log2(main))
    assert main < BOUND
    assert RANK[16] == 20 and 3 * (20 - 11) > 20
    face = cost * (F(5, L) + root(F(15, 16 ** (4 * 10)), 2))
    assert 4 * face + F(4 * 8, Q) < F(1, 2**48)


def constant():
    assert 63**8 < 2**48
    assert (4 * 4 * 15 + 2 * 31) // 32 + 1 == 10
    return cost * 64 * 63**8 * (F(5, L) + 4 * F(10, 16) ** 126)


def design(high, ranks=RANK, bound=BOUND):
    A, m, degrees = (4090, 42, (21,)) if high else (13000, 24, (3, 7, 12))
    data = [
        tuple(map(int, s.split()))
        for s in Path("listbins.hist").read_text().splitlines()
    ]
    hist = [(v, x[high]) for v, *x in data]
    assert sum(n for _, n in hist) == p
    mu = round(F(sum(k * n for k, n in hist), p))
    v = [sum((k - mu) ** i * n for k, n in hist) for i in range(m + 1)]
    assert abs(F(v[1], 16 * p)) + F(7, 100) < F(1, 5)
    assert F(v[2], 256 * p) < (F(690 if high else 760) - F(7, 100)) ** 2
    raw = bias.conv(
        bias.power(v, 32), bias.power([x * 2**k for k, x in enumerate(v)], 96)
    )
    grid = [F(t, p**128 * (16 * 7000) ** k) for k, t in enumerate(raw)]
    ratios = hits(high, m, ranks)
    tests = []
    for d in degrees:
        poly = fit(grid[: 2 * d + 1], d)
        square = bias.mul(poly, poly)
        delta = sum(
            abs(c) * F(A * 224, 7000) ** k * (bound + ratios[k] / Q)
            for k, c in enumerate(square)
        )
        s = F(0)
        for j in range(d + 1):
            u = [comb(i, j) * x for i, x in enumerate(poly) if i >= j]
            s += sqrt_up(bias.dots(bias.mul(u, u), grid)) * F(7 * 224, 100 * 7000) ** j
        b = 0
        while min(shiftpoly(poly, F(b, 5))) <= 0:
            b += 1
        tests.append((F(b, 5), poly, F(ceil(10**45 * (delta + s * s)), 10**45)))
        print("upper", high, d, "start", b, "error", float(delta), "iid", float(s * s))

    def value(x):
        y = F(x - 896 * (F(mu, 16) + 4), 4 * 7000)
        return min(
            [F(1)]
            + [
                v / sum(c * y**i for i, c in enumerate(b)) ** 2
                for a, b, v in tests
                if y >= a
            ]
        )

    return value


def curve(x):
    t = rate(max(x, 1700000))
    if t:
        return COIN * F(unit, explow(t))
    z = F(40, 10**6) * (x - 1700000) - F("64.25")
    assert z >= 0
    return min(F(1), COIN * exp(z, True))


def total(*, native=False, point_price=curve):
    if native:
        columns5.price()
        ranks, bound = columns5.R, columns5.AVERAGE
    else:
        positions()
        rankbill()
        ranks, bound = RANK, BOUND
    mid = design(False, ranks, bound)
    upper = design(True, ranks, bound)
    full = tailfn(8)
    half = tailfn(4)
    last = main = many = few = inactive = F(0)
    for x in range(1534000, 3400000, 2000):
        price = point_price(x + 2000)
        assert last <= price <= 1
        w = price - last
        main += F(ceil(10**105 * w * min(1, 4 * min(mid(x), upper(x)))), 10**105)
        many += F(ceil(10**105 * w * full(x)), 10**105)
        y = x - 112 * (5124 - BASE)
        few += F(ceil(10**105 * w * (half(y) if y > 896 * BASE else 1)), 10**105)
        if native:
            inactive += F(ceil(10**105 * w * half(x)), 10**105)
        last = price
        if price == 1:
            break
    assert last == 1
    vals = [
        F(1, 2**142),
        main,
        4 * cap * many / Q,
        (4 * 32 + 1) * few / Q,
        constant() / Q,
    ]
    if native:
        vals.extend([inactive * columns5.MISSING, columns5.REMOVED_ERROR / 2**133])
    print("energy", [float(2**133 * x) for x in vals], float(2**133 * sum(vals)))
    return 2**133 * sum(vals)


if __name__ == "__main__":
    assert total() < F(304, 1000)
    assert total(native=True) < F(419, 1000)
    assert F(419 + 528, 1000) + F(1, 2**1000) < 1
    assert F(304, 1000) + F(508, 1000) < 1

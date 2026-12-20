from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, comb, prod
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Checks require Python assertions.")

src = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(src / "highcost"), str(src / "lowcost")]
import high
import tailsingle as low
from binary_low import loss
from singlelow import radical
from slots import improve, controls

N = 10**9
S = 512 * N
M = 509958579976
ALPHA = F(3, 5)
G = S - ALPHA * M
BETA = F(37, 25000)
FACTOR = F(1000, 199) / G
PREFIX = F(251, 250)
CAPS = [m * p[-1] for m, p in zip(high.M, high.P)]
M2 = 157352
M4 = 74125360508
C = F(5, 258048)
AP = F(14, 100000)
HP = F(1055, 1000000)
V = 620000
LO = 565
HI = 1473
KNOTS = (LO, 950, 1050, 1100, 1150, 1200, 1250, 1300, 1400, HI)
GRID = high.GRIDP
MAXH = 110
THRESHOLDS = (F(1), F(19, 20), F(9, 10), F(17, 20), F(4, 5), F(3, 4), F(7, 10), F(3, 5))


def check_constants():
    assert N == high.PROB and S == high.S and BETA == high.BETA
    assert G == high.G and FACTOR == high.FACTOR
    high.schedule()
    assert (
        low.reference()[1] == 0
        and low.reference()[2] == M2
        and low.reference()[4] == M4
    )
    assert 2 * M4 >= V * M2 and V < 12 * M2
    assert min(3173 - HI - guard for guard in GUARDS) ** 2 > V and 3173 > HI + max(
        GUARDS
    )
    assert max(GUARDS) + 57232 <= high.WALLEND
    for z in range(-8, 8):
        minabs = max(0, 256 * abs(z) - 136)
        assert 258048 * z * z <= 5 * minabs**2 + 325312
    assert 448 * 325312 <= LO * 258048
    assert AP**2 >= C * C * 52
    assert LO + HP * 60 * 14336 <= HI
    n = 2**98
    forced = set()
    layers = []
    for k in range(31, 0, -1):
        if not n:
            break
        m = max(i for i in range(k, 129) if comb(i, k) <= n)
        layers.append((m, k, forced.copy()))
        n -= comb(m, k)
        forced.add(m)
    assert n == 0

    def inc(sites):
        return F(
            sum(
                comb(m - t, k - t)
                for m, k, f in layers
                if all(i < m or i in f for i in sites)
                and (t := sum(i < m for i in sites)) <= k
            ),
            2**98,
        )

    counts = [sum(inc([j]) for j in range(r, 128, 4)) for r in range(4)]
    assert all(abs(x - F(31, 4)) <= F(16, 100) for x in counts)
    assert 62 - min(counts) <= F(54408, 1000) and HP >= C * F(54408, 1000)
    print("colex residue means", *(round(float(x), 9) for x in counts))
    m = F(246, 1000)
    for r in range(1, 7):
        assert inc(range(r)) <= m**r
        assert F(comb(128 - r, 31 - r), comb(128, 31)) <= m**r
    mins = [F(1)] + [
        F(sum(comb(j - r, k - r) for j, k, _ in layers if j >= 121 and k >= r), 2**98)
        for r in range(1, 5)
    ]
    pmin = min(prod(mins[j] for j in partition) for partition in low.parts(4))
    assert 256 * pmin >= F(4, 5)
    assert 256 * F(24, 32) * pmin >= F(3, 5)
    x, y, z = [256 * m**i for i in [2, 3, 4]]
    c4 = 12 * z - 3 * F(3, 5) + max(0, x - 9 * z, 6 * y - 18 * z) / 16
    assert c4 < F(99, 10) < F(1774, 1000) ** 4
    print(
        "fourth coefficient",
        float(c4),
        "colex cycle lower",
        float(256 * F(24, 32) * pmin),
    )
    chi = sum(comb(6, i) * (-1) ** i * prod(range(1, 2 * i, 2)) for i in range(7)) // 8
    assert chi == 755
    c6 = (
        chi
        * 16**2
        * (F(1, 16) + F(2, 16) * F(15, 16))
        * (F(1, 16) + F(4, 16) * F(15, 16))
    )
    assert c6 <= 5**6
    print("sixth coefficient", float(c6))

    def hyper(r):
        return sum(
            comb(32, j) * comb(96, 31 - j) * (F(j) - F(31, 4)) ** r / F(2**98)
            for j in range(32)
        )

    assert hyper(2) < 7
    assert hyper(4) < F(31, 10) ** 4 and (F(31, 10) + F(16, 100)) ** 4 <= 147
    assert hyper(6) < F(36, 10) ** 6
    assert (11 - C * 28672 * F(16, 100)) ** 4 >= C**4 * 147 * (28672 * 60 * 14336) ** 2
    assert C * 60 * 14336 * F(376, 100) < 64
    print("center and diagonal costs", LO, HP, 11, 64)
    assert F(4, 1000) * 600**3 - F(5, 10**6) * 600**4 <= 10**6
    assert F(1774, 1000) ** 4 > c4
    assert F(2**32, high.Q) ** 1024 <= F(1001, 1000)


@cache
def dimension(u, v):
    if v == 3:
        return comb(128, u)
    return sum(
        comb(128, i) * sum(comb(128 - i, j) for j in range((2 * u - i) // 2 + 1))
        for i in range(2 * u + 1)
    )


@cache
def errors(h):
    out = {}
    for r, u in [(1, 0), (1, 1), (2, 0), (1, 3), (2, 2), (3, 1), (4, 0)]:
        branches = []
        for b in (h, -1):
            epsilon = radical(improve(b)) if b > 0 else 0
            rho = F(2**32, high.Q) ** 1024 if b < 0 else F(1)
            err = sum(
                (
                    radical(F(dimension(u, v))) * loss(v, k)
                    + min(
                        radical(F(dimension(u, v))),
                        radical(F(comb(128, 31), 2**98) * radical(F(dimension(u, v)))),
                    )
                    * epsilon
                )
                * x
                for v, row in enumerate(low.absolute(r))
                for k, x in enumerate(row)
                if k and x
            )
            branches.append(radical(rho * PREFIX) * err)
        out[r, u] = high.up(max(branches), 10**11)
    return out


@cache
def sources(profile):
    f, n, t, s = profile
    assert 0 <= f <= 25 and 0 <= n <= 8 and 0 <= t <= 28 and 0 <= s <= 110
    rows = []
    for r, u, q in high.source_bounds():
        upper = 224 * min(64, (83776 + 3 * 31 * 16 * s * q) / 126976)
        a = AP * (103000 * f + n * min(103000, 8 * upper) + t * r)
        h = min(HI, LO + HP * (14336 * f + n * upper + t * u))
        rows.append((a, h))
    return rows


def envelope(rows, cap):
    assert len(rows) == len(GRID)
    scale = 10**6
    out = []
    total = cap * GRID[-1]
    out.append((cap, GRID[-1]))
    for i in reversed(range(len(GRID) - 1)):
        p, q = GRID[i : i + 2]
        need = p * min(cap, rows[i + 1])
        if need > total:
            x = min(cap, high.up((need - total) / (p - q), scale))
        else:
            x = 0
        total += x * (p - q)
        assert total >= need
        out.append((x, p - q))
    assert sum(t for _, t in out) == 1
    return sorted(out, reverse=True)


def endpoints(seq):
    x = 0
    for y, length in seq:
        x += length
        yield x, y
    assert x == 1


@cache
def lists(profile):
    a, h = zip(*sources(profile))
    first = endpoints(envelope(a, AP * 60 * 103000))
    second = endpoints(envelope(h, HI))
    u, x = next(first)
    v, y = next(second)
    p, end = F(), GRID[-1]
    k = len(GRID) - 1
    out = []
    while p < 1:
        t = min(u, v, end)
        z = high.root(1 / GRID[k + 1], 2, 10**7) if k < len(GRID) - 1 else 2**30
        assert t > p
        out.append((p, t, x, max(LO, y), z))
        p = t
        if p == 1:
            break
        if u == p:
            u, x = next(first)
        if v == p:
            v, y = next(second)
        if end == p:
            k -= 1
            end = GRID[k]
    return out


@cache
def fourth(a, z, h, opening):
    b = errors(h)

    def err(r, u):
        return b[r, u] * z * (1, a + 11, (2 * a + 11) ** 2, (5 * a + 64) ** 3)[u]

    raw = 16 * M4 + 24 * M2 * (a * a + 121) + (F(1774, 1000) * a + 11) ** 4
    raw += sum(comb(4, r) * 2**r * err(r, 4 - r) for r in range(1, 5))
    second = 4 * M2 + a * a + 121
    err2 = 4 * (err(1, 1) + err(2, 0))
    mean = 2 * err(1, 0)
    f = raw + V * V - 2 * V * second + 2 * V * err2
    if opening:
        n = 157353
        f += F(5, 10**6) * raw + 10**6 + 6 * n * (second + err2) - 2 * V * n + 3 * n * n
        f += (8 * n * 397 + 4 * V * F(1, 1000)) * mean
    return high.up(f, 1)


@cache
def wall(i):
    jumps = []
    prev = F()
    for k, (x, y) in enumerate(high.wall(i)):
        if x and x * prev.denominator > y * prev.numerator:
            prev = F(x, y)
            jumps.append((k, prev.numerator * 25000, prev.denominator * 37))
    return jumps


@cache
def knots(i, guard):
    entries = [(k - guard, n, d) for k, n, d in wall(i) if k <= 57232 + guard]
    out = []
    for u in KNOTS:
        w = 1 << 160
        for k, n, d in entries:
            t = (k - u) ** 2 - V
            assert t > 0 and k > u
            w = min(w, t * t * d // n)
        out.append(F(1, w))
    return out


def tariff(i, guard, h):
    for (u, v), (a, b) in zip(pairwise(KNOTS), pairwise(knots(i, guard))):
        if u <= h <= v:
            return ((v - h) * a + (h - u) * b) / (v - u)
    raise ArithmeticError(h)


@cache
def rows(profile, h0, opening, i, guard):
    out = []
    for p, q, a, h, z in lists(profile):
        assert LO <= h <= HI and z > 0
        f = fourth(a, z, h0, opening and i < 2)
        out.append((q - p, high.up(f * tariff(i, guard, h), 10**10)))
    return out


def fees(profile, h0, opening, i, guard):
    data = rows(profile, h0, opening, i, guard)
    return [
        CAPS[i] * high.N[i] * sum(w * max(0, x - b) for w, x in data) * BETA
        for b in THRESHOLDS
    ]


GUARDS = (-200, -100, 0, 50, 100, 150, 200, 300)


def main():
    check_constants()
    controls()
    for h in (4, 5, 6, 7, 8, -1):
        print(
            "channel errors", h, {k: float(x) for k, x in errors(h).items()}, flush=True
        )
    for i in range(4):
        print("tariff jumps", i, len(wall(i)), "minimum k", wall(i)[0][0], flush=True)
    print("credit shares", *THRESHOLDS, flush=True)
    for profile in [(25, 8, 28, 110), (11, 5, 6, 12)]:
        for h0 in (4, 5, 6, 7, 8, -1) if profile[0] == 25 else (5, 8):
            for opening in (True,):
                for guard in GUARDS:
                    costs = [fees(profile, h0, opening, i, guard) for i in range(4)]
                    final = [
                        ceil(
                            N
                            * FACTOR
                            * (
                                sum(row)
                                + S
                                * (PREFIX * 218 / F(2**289) + 512 * 2 * 7 * GRID[-1])
                            )
                        )
                        for row in zip(*costs)
                    ]
                    print(profile, h0, opening, guard, *final, flush=True)


if __name__ == "__main__":
    main()

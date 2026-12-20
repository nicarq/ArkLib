from fractions import Fraction as F
from functools import cache
from itertools import pairwise, product
from math import ceil, factorial

from carried import (
    CARRY,
    DIAGONAL,
    EDGE,
    LOW,
    MODES,
    ORIGIN,
    RAW,
    SCALE,
    SLOPE,
    bounds,
    costs,
    price,
)

from fullcost import price as full
from fullcost.price import control, quote, t


def check_scalar():
    assert ORIGIN == F(6405, 32) and CARRY == F(85, 4096)
    assert SLOPE == F(2267, 2150400) and SCALE == F(601, 4300800)
    assert SCALE**2 >= 52 * RAW**2 and LOW == 315 * RAW / 5
    assert 38080 + EDGE * SCALE * 60 * 103000 + DIAGONAL + 523 + CARRY * 19040 < 41000
    assert ORIGIN + SLOPE * 60 * 14336 < 1557
    for x, y, d in product(range(-8, 8), repeat=3):
        carry = 16 * y + x
        z = carry + 256 * d
        gap = 5 * z * z + 315 * (16 * y * y + x * x) - 258048 * d * d
        assert 272 * gap == (17 * z + 63 * carry) ** 2 + 80640 * (x - y) ** 2
        assert RAW * z * z + LOW * (16 * y * y + x * x) >= d * d
    assert 5 * 409**2 + 313 * (16 * 6**2 + 7**2) < 258048 * 4
    print("checked 4096 triples, rejected coefficient 313", flush=True)


def check_projections():
    size = 0
    for n in (11, 12, 13):
        for exponent in t.ORDERS:
            whole = t.book.moments(n, 1, exponent, 2)
            middle = t.book.moments(n, 1, exponent, 0)
            for m in range(5):
                if m * exponent > 64:
                    continue
                low = t.book.ZERO
                for i in range(m + 1):
                    cell = t.book.cell(m, max(i, m - i), 1, exponent, n, True)
                    low = t.book.plus(low, t.book.times(cell[i], cell[m - i]))
                for r in range(5):
                    assert whole[m][r] >= middle[m][r]
                    assert whole[m][r] >= F(factorial(r) * low[r], t.book.UNIT)
                    size += 1
    print("checked embedded character bounds on both planes", size, flush=True)


def check_repeated_layout():
    assert 15360 <= 64 * 256 and 65 * 256 <= 16768
    for c in range(256):
        labels = [
            divmod(256 * r + c - 16768, 11)
            for r in range(65, 110)
            if 16768 <= 256 * r + c < 16768 + 11 * 1024
        ]
        assert len(labels) == 44
        assert all(sum(u == k for _, u in labels) == 4 for k in range(11))
    slots = [(256 * r - 16768) % 11 for r in range(66, 77)]
    assert sorted(slots) == list(range(11))
    seen = set()
    for j in range(128):
        words = set()
        for u, lane in product(slots, range(16)):
            plane, index = divmod(2048 * u + 16 * j + lane, 256)
            group, digit = divmod(plane, 11)
            word = 256 * group + index
            assert (word, digit) not in seen
            seen.add((word, digit))
            words.add(word)
        assert len(words) == 128
    assert len(seen) == 11 * 2048
    print(
        "checked repeated-slot multiplicities and opening digits", len(seen), flush=True
    )


@cache
def step_profiles(counts, even):
    n = (60 - sum(counts)) // 2
    old = (60 - 2 * n) * t.PEAK
    previous = 0
    total = [F() for _ in range(3)]
    grid = []
    for p in reversed(t.GRIDP):
        if p > F(1, 8):
            grid.append(grid[-1])
            continue
        a, b, h = full.estimate(p, (counts, even), n)
        u = (h - t.LO) / full.SLOPE
        for j in range(3):
            total[j] += (p - previous) * old ** (2 * j + 2)
        old, previous = a / t.K, p
        r, s, w = [t.root(v / p, 2, t.SCALE) * SCALE**d for d, v in enumerate(total, 1)]
        mu, v, g, f = t.scales(p, n)
        core = f + 4 * r * g + 6 * s * v + (4 * w * mu + EDGE**2 * s * s) * EDGE**2
        second = s + 2 * r * mu + v
        point = F(t.root(core**3, 4), 250) + 157353 * (
            6 * second + 3176 * mu + 3 * 157353
        )
        add = DIAGONAL + 19 + EDGE * SCALE * b / t.K + CARRY * t.root(f, 4, t.SCALE)
        values = (
            add + t.root(core + point, 4, t.SCALE),
            add + t.root(core, 4, t.SCALE),
            ORIGIN + SLOPE * u,
        )
        grid.append(tuple(F(ceil(y * t.SCALE), t.SCALE) for y in values))
    data = grid[::-1]
    assert data == bounds(counts, even)
    highs = control.list_check([v - ORIGIN for _, _, v in data], t.HI - ORIGIN)
    opening = control.list_check([v for v, _, _ in data], t.CAP)
    plain = control.list_check([v for _, v, _ in data], t.CAP)
    return highs, opening, plain


@cache
def weights():
    costs()
    return (
        control.guard(control.costs()),
        control.guard(control.costs(True)),
        tuple(control.prices(i) for i in range(4)),
    )


@cache
def compare(i, row, even):
    a, b, d = step_profiles(row, even)
    x, y, z = weights()
    bins = (a, b if i < 2 else d, x, y, z[i])
    segments = list(pairwise(sorted({0}.union(*bins), reverse=True)))
    previous = [None] * 5
    direct = charge = F()
    for hi, lo in segments:
        previous = [m.get(hi, v) for m, v in zip(bins, previous, strict=True)]
        h, n, g, r, cell = previous
        center = max(t.LO, h + ORIGIN)
        (u, p), (v, q) = next(
            ((u, p), (v, q))
            for (u, p), (v, q) in pairwise(t.tariff(i))
            if u <= center <= v
        )
        budget = p + (q - p) * (center - u) / (v - u)
        ratio = (n / budget) ** 4
        direct += (hi - lo) * g * cell * F(ceil(ratio * 10**18), 10**18)
        charge += (hi - lo) * r * cell * F(ceil(max(0, ratio - 1) * 10**18), 10**18)
    return direct, charge


def report():
    check_scalar()
    check_repeated_layout()
    check_projections()
    weights()
    print("price ceilings in ppb including exceptions", flush=True)
    for even in (False, True):
        for mode in MODES:
            direct = full.EXTRA + F(1, 2**490)
            response = full.EXTRA * 5 * quote.TRANS * t.S / quote.G
            totals = [direct, response, direct, response]
            rows = full.cases(mode)
            assert sum(rows.values()) == 512
            for (i, row), n in rows.items():
                x, y = price(i, row, even)
                u, v = compare(i, row, even)
                assert 0 <= u <= x and 0 <= v <= y
                factor = n * quote.TRANS * t.BETA * t.M[i] / quote.G
                for j, value in enumerate((x, y, u, v)):
                    totals[j] += factor * value
            a, b, c, d = [ceil(value * 10**9) for value in totals]
            assert (a, b) == (c, d)
            print(
                "even", even, "mode", mode, "exhaustion", a, "response", b, flush=True
            )
    print(
        "recomputed profiles and reverse integrations",
        step_profiles.cache_info().currsize,
        compare.cache_info().currsize,
    )


if __name__ == "__main__":
    report()

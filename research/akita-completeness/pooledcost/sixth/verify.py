from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().parent))

from shifts import ORDERS, book, grouped, middle_transform, shift_law
from charge import columns, carried, pm
from pooledcost.sixth.tariff import BANDS, LEVELS, PRICES
from pooledcost.spread.verify_prices import minorants, weak

assert __debug__
SIZE = 10**50
UNIT = book.UNIT
GRID = book.GRID
PAIR = [16 * (-g % 8) + u for g in range(8) for u in range(16)]


def projection():
    assert all(i == PAIR[PAIR[i]] and (i - PAIR[i]) % 32 == 0 for i in range(128))
    assert sum(i == j for i, j in enumerate(PAIR)) == 32
    for p in range(128):
        quartets = [{(p - j) % 128 for j in range(i, 128, 32)} for i in range(32)]
        assert sorted(set.union(*quartets)) == list(range(128))
        assert all(len(gr) == 4 and set(PAIR[k] for k in gr) == gr for gr in quartets)
        for omitted in combinations(range(121, 126), 2):
            dropped = {(p - j) % 128 for j in (*omitted, 126, 127)}
            kept = set(range(128)) - dropped
            single = sum(j == PAIR[j] for j in kept)
            half = sum(PAIR[j] in dropped for j in kept)
            both = sum(j < PAIR[j] and PAIR[j] in kept for j in kept)
            r = 32 - single
            assert 0 <= r <= 4 and (half, both) == (4 - r, 44 + r)
    assert 3 * 245 <= 5 * 190
    print("All positions and ten omissions in the four-shift calculation")


def places():
    low = Counter()
    early = [[] for _ in range(512)]
    costs = [[0] * 10 for _ in range(512)]
    for r, h, d in product(range(109), range(16), range(8)):
        v = 15808 + r * 128 + 16 * (h // 2) + 2 * d + h % 2
        if 33 <= r < 60:
            early[(3 * v + 1) % 512].append(r)
    for c in range(1408, 2560):
        if 6 * c // 256 == (6 * c + 5) // 256:
            low[6 * c // 256] += 1
    assert set(low) == set(range(33, 60)) and sum(sorted(low.values())[:4]) > 151
    for v in range(30720):
        if v < 12288:
            i = v // 16 % 3
        elif v < 15808:
            i = 3 + (v >= 14208) + (v >= 14368)
        elif v < 29760:
            if v // 1024 in range(24, 29):
                continue
            i = 6
        elif 30128 <= v < 30448 or 30464 <= v < 30528:
            i = 7
        else:
            i = 8 + (v >= 30536)
        costs[(3 * v + 2) % 512][i] += 1
    checks = Counter()
    for j, rows in enumerate(early):
        g = min(r % 8 for r in rows)
        assert sorted(rows) == [r for r in range(33, 60) if r % 4 == g]
        v = next(k for k in range(512) if (3 * k + 2) % 512 == j)
        checks[BANDS[j], 12 <= j // 8 <= 13, v // 32, g, tuple(costs[j])] += 1
    assert checks == columns()
    print("Forward scan of every S2 address, 27 rows and 512 columns")


def ceildiv(v, d):
    return -(-v // d)


def exp_bound(x, up):
    numerator, denom = x.numerator, x.denominator * 64
    assert 2 * numerator <= denom and numerator >= 0
    degree = 31 + up
    val = SIZE
    for j in range(degree, 0, -1):
        val = SIZE - (
            val * numerator // (j * denom)
            if up == (j % 2 == 1)
            else ceildiv(val * numerator, j * denom)
        )
    for _ in range(6):
        val = ceildiv(val**2, SIZE) if up else val**2 // SIZE
    return val


def coefficients():
    grid = middle_transform()
    for d in range(7):
        seq = []
        for z in range(0, 256, 2):
            low = (z + 8) % 16 - 8
            mid = ((z - low) // 16 + 8) % 16 - 8
            seq.append((2 * mid**2 - 43) ** d)
        for k in range(65):
            if k and k % 16 == 0:
                assert len({sum(seq[j::8]) for j in range(8)}) == 1
                continue
            if not d and k:
                assert len(set(seq)) == 1
                continue
            lo = hi = 0
            for j, a in enumerate(seq):
                c, b = book.cos_bound(2 * k * (2 * j + 1))
                lo += min(a * c, a * b)
                hi += max(a * c, a * b)
            assert k or lo >= 0
            if k in (1, 3):
                assert hi < 0
            assert (1 + (k != 0)) * max(-lo, hi) * UNIT <= (
                grid[k][d] * GRID * 128 * 2**d * factorial(d)
            )
    print("Centered powers through six in the half-shift cosine basis")


def transforms():
    cases = sorted(
        {
            (m, m * s * n)
            for m, s, n in product(range(1, 7), ORDERS, range(1, 5))
            if m * s <= 64
        }
    )
    for load in sorted({t for _, t in cases}):
        points = []
        for lo, hi in book.COSS:
            lower = exp_bound(F(49 * load * (GRID - lo), 800 * GRID), False)
            upper = exp_bound(F(49 * load * (GRID - hi), 800 * GRID), True)
            assert 0 < lower <= upper <= SIZE
            points.append((lower, upper))
        for k, price in enumerate(shift_law(load)):
            acc = 0
            for j, (lower, upper) in enumerate(points):
                c = book.COSS[j * k % 128][1]
                acc += max(c * lower, c * upper)
            assert acc * UNIT <= 128 * GRID * SIZE * price
    print("Directed Taylor bounds for 128 frequencies at every grouped load")
    for m, load in cases:
        source = shift_law(load)
        assert list(source[1:]) == list(source[:0:-1])
        for k in {1, 3, 64, (m * 13 + load * 17) % 64 + 1}:
            row = book.vectors(m)[k]
            pairs = sum(
                a * b * row[(i + j) % 128] * row[(i - j) % 128]
                for i, a in enumerate(source)
                for j, b in enumerate(source)
            )
            singles = sum(a * b for a, b in zip(source, row, strict=True))
            half = sum(
                a * b for a, b in zip(source, book.vectors(2 * m)[k], strict=True)
            )
            assert grouped(m, load)[k] == (
                min(UNIT, ceildiv(singles, UNIT)),
                min(UNIT, ceildiv(half, UNIT)),
                min(UNIT, ceildiv(pairs, UNIT**3)),
            )
    print(
        "Unfolded frequency pairs at selected labels for all",
        len(cases),
        "loads and orders",
    )


def caps():
    q = 2**32 - 99
    assert F(200) < carried.ORIGIN < carried.ORIGIN + carried.SLOPE * 60 * 14336 < 1557
    assert (
        38080
        + F(248456, 100000) * carried.SCALE * 60 * 103000
        + F(290403, 100000)
        + 9520
        + F(85 * 19040, 4096)
        < 51000
    )
    assert 800 * 5151 > 224**3 * 3 * 198 * F(85, 2) ** 3 / q + F(
        9 * (224 * 1200) ** 3, q**4
    )
    assert pm.norms(0, False)[24] <= pm.norms(4, False)[24]
    print("Height, norm, opening sign and guard envelopes")


def reverse():
    coeffs = [(3434, 521, 95), (3562, 494, 100), (3388, 506, 108), (3395, 506, 109)]
    cnt = 0
    for i, (a, b, d) in enumerate(coeffs):
        m = (5, 4, 5, 5)[i]
        base = (24080, 24304, 19488, 19264)[i] + m - 1
        goal = [
            [(a * 1000 - b * h - d * e) ** 6 * 5000 for e in range(14337)]
            for h in (200, 1557)
        ]
        power = [
            [37 * ((k - h) * 1000) ** 6 for k in range(76273)] for h in (200, 1557)
        ]
        count = 0
        for l in range(2850, -1, -1):
            fee = 5 * LEVELS[l]
            origin = 50 * l - 49 - base
            low = max(0, ceildiv(origin - 76272, m))
            for e in range(low, 14337):
                w = (PRICES[i][e] - 1) * m
                delta = fee - 3 * w
                if delta <= 0:
                    break
                k = origin - m * e
                assert 1557 < k <= 76272
                assert goal[0][e] * delta <= power[0][k] * w
                assert goal[1][e] * delta <= power[1][k] * w
                count += 1
        print("Reverse tariff scan", i, count, flush=True)
        cnt += count
    assert cnt == 76773101


if __name__ == "__main__":
    projection()
    places()
    caps()
    coefficients()
    transforms()
    minorants()
    reverse()
    weak("two_blocks.log", 350)

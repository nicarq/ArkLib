from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, pairwise
from math import ceil
from sys import path

from costs import CAP, integrate, placements, prices, profiles
from five_inputs import SRC, book, carried, full, quote, t
from five_moments import LOW, MASS, bound, errors, kernel, signed, upper_kernel
from witnesses import BASE_LOSS, Q, examples, periods, support

path.insert(0, str(SRC / "jointcost"))
from normals import slots

control = full.control


def classified(position):
    if position < 12288:
        return (position // 16) % 3
    if position < 15808:
        row = (position - 12288) // 32
        return 3 if row < 60 else 4 if row < 65 else 5
    if position < 29760:
        return 6
    k = position - 29696
    if 432 <= k < 752 or 768 <= k < 832:
        return 7
    return 8 if k < 840 else 9


def geometry():
    forward = {}
    for row in range(109):
        for word in range(16):
            for digit in range(8):
                index = 15808 + 128 * row + 16 * (word // 2) + 2 * digit + word % 2
                forward[divmod(index, 1024)] = row, word
    assert len(forward) == 109 * 128
    checks = {kind: Counter() for kind in ("pairs", "triple")}
    dense_count = boundary = 0
    for j in range(512):
        low, mid, high = [
            next(v for v in range(512) if (3 * v + d) % 512 == j) for d in range(3)
        ]
        late = list(range(24, 29))
        grids = {}
        for v in (low, mid, high):
            start = 15 if (15, v) in forward else 16
            selected = list(range(start, start + 7)) + late
            cells = [forward[b, v + 512 * i] for b in selected for i in range(2)]
            early, tail = cells[:14], cells[14:]
            assert all(0 <= r < 60 for r, w in early)
            assert all(68 <= r <= 108 for r, w in tail)
            assert all(s - r == 4 for (r, w), (s, t0) in pairwise(early))
            assert len({r % 11 for r, w in tail}) == 10
            assert sorted(Counter(r % 3 for r, w in early).values()) == [4, 5, 5]
            for a in range(5):
                for b in range(5 - a):
                    loads = Counter()
                    for i, (r, w) in enumerate(early):
                        loads[r % 3] += a if i % 2 else b
                    assert max(loads.values()) <= 3 * max(a, b) + 2 * min(a, b)
            grids[v] = selected
        for b in late:
            for side in (0, 512):
                assert (forward[b, low + side][1] + forward[b, mid + side][1]) % 2
        assert any(
            len(
                {
                    forward[b, v + s][0] % 11
                    for b in pair
                    for v in (low, mid)
                    for s in (0, 512)
                }
            )
            == 8
            for pair in combinations(late, 2)
        )
        old = Counter()
        new_d = 0
        early_high = Counter()
        for b in range(30):
            for v in (high, high + 512):
                code = classified(b * 1024 + v)
                if b not in grids[mid]:
                    old[code] += 1
                elif code == 5:
                    new_d += 1
                else:
                    assert code == 6
                    row = forward[b, v][0]
                    if row < 60:
                        early_high[row % 3] += 1
                    else:
                        assert row == 60 or 68 <= row <= 108
        count = sum(early_high.values())
        assert count in (13, 14) and new_d <= 1
        assert sorted(early_high.values()) == ([4, 5, 5] if count == 14 else [4, 4, 5])
        dense_count += new_d
        boundary += count == 13
        band = sum(j >= x for x in (80, 240, 272))
        values = tuple(old[k] for k in range(10))
        for kind, tallies in checks.items():
            groups = [12] + [2] * 5 if kind == "pairs" else [13, 3, 3, 3]
            groups += [2] if count == 14 else [1] * (2 - new_d)
            tallies[band, values, tuple(groups), bool(new_d), j // 8 in (12, 13)] += 1
    assert (dense_count, boundary) == (64, 128)
    assert all(placements(k) == c for k, c in checks.items())
    print("placements, dense, boundary", 512, dense_count, boundary, flush=True)


def digits():
    y = [2 * ((((2 * k + 8) // 16 + 8) % 16) - 8) ** 2 - 43 for k in range(128)]
    assert y == y[::-1]
    for r in range(1, 5):
        assert sum(x**r for x in y) >= 0
        for freq in (1, 3):
            s = 0
            for j, x in enumerate(y):
                lo, hi = book.cos_bound(2 * freq * (2 * j + 1))
                s += x**r * (hi if x**r >= 0 else lo)
            assert s < 0
    assert (
        3 * 16 < 64
        and 2 * 448 * sum(row[1] for row in book.transform(False)) <= MASS * book.UNIT
    )
    ref = [
        F(sum((2 * x * x - 43) ** r for x in range(-8, 8)), 2**r * 16) for r in range(5)
    ]
    assert ref == [1, 0, F(1513, 4), 5151, F(5300209, 16)]
    weights = [64 + 192 * 2**r for r in range(5)]
    assert LOW[2] == weights[2] * ref[2] and LOW[3] == weights[3] * ref[3]
    assert (
        LOW[4] == weights[4] * ref[4] + 3 * (weights[2] ** 2 - weights[4]) * ref[2] ** 2
    )
    err = F(99, Q)
    observed = [
        ref[r] + 2 * err * F(85, 2) ** r + F(9 * 1200**r, Q**4) for r in range(1, 5)
    ]
    assert all(x < y for x, y in zip(observed, (F(1, 1000), 379, 5152, 331500)))
    assert observed[2] + 14000 < 20000 and 331500**3 < 14000**4
    assert observed[1] ** 2 + 6 < 145000 and observed[0] * observed[2] < 6
    assert all(
        F(85, 2) ** r + F(1, 1000) * F(85, 2) ** (r - 1) < 43**r for r in range(1, 5)
    )
    assert F(43, 2) * F(85, 2) ** 2 + 5152 < 43**3
    assert (
        38080
        + carried.EDGE * carried.SCALE * 60 * 103000
        + 11
        + 9520
        + carried.CARRY * 19040
        < CAP
    )
    assert t.SELECT * F(2**32, Q) ** (24 * 128) < t.DENSITY
    print(
        "signed scalar tests, low reference and projected opening bounds",
        *LOW,
        flush=True,
    )


def pricing_inputs():
    for kind in ("pairs", "triple"):
        for k in t.ORDERS:
            for m in range(1, 5):
                if k * m > 64:
                    continue
                upper = kernel(kind, m, k)
                net = upper_kernel(kind, m, k)
                assert all(0 <= a <= b for a, b in zip(net, upper))
                assert (net == upper) == (m % 2 == 0)
        for p in t.GRIDP:
            if p > F(1, 8):
                continue
            vals, mid, _ = bound(kind, p)
            second, fourth, high = signed(kind, p)
            assert second <= vals[1] and fourth <= vals[3] and high <= mid
    print("signed and absolute comparisons", *(ceil(x) for x in errors()), flush=True)


@cache
def weights():
    carried.costs()
    return (
        control.guard(control.costs()),
        control.guard(control.costs(True)),
        tuple(control.prices(i) for i in range(4)),
    )


@cache
def reverse(kind, i, counts, groups, dense, even, rank):
    rows = profiles(kind, counts, groups, dense, even, rank)
    heights = control.list_check([h for a, b, h in rows], t.HI - carried.ORIGIN)
    norms = control.list_check([a if i < 2 else b for a, b, h in rows], CAP)
    direct, response, marked = weights()
    bins = (heights, norms, direct, response, marked[i])
    prev = [None] * 5
    bounds = [F(), F()]
    for hi, lo in pairwise(sorted({0}.union(*bins), reverse=True)):
        prev = [b.get(hi, v) for b, v in zip(bins, prev, strict=True)]
        height, norm, d, r, w = prev
        h = max(t.LO, carried.ORIGIN + height)
        (x, a), (y, b) = next(
            ((x, a), (y, b)) for (x, a), (y, b) in pairwise(t.tariff(i)) if x <= h <= y
        )
        rate = (norm / (a + (b - a) * (h - x) / (y - x))) ** 4
        bounds[0] += (hi - lo) * d * w * t.up(rate, 10**18)
        bounds[1] += (hi - lo) * r * w * t.up(max(0, rate - 1), 10**18)
    rounded = integrate(kind, i, counts, groups, dense, even, rank)
    assert all(0 <= a <= b for a, b in zip(bounds, rounded))
    return bounds


def report():
    support()
    periods()
    examples()
    slots()
    geometry()
    digits()
    pricing_inputs()
    weights()
    for kind in ("pairs", "triple"):
        for even in (False, True):
            for rank in (None, 5, 6, 7, 8, 12, 16):
                direct = BASE_LOSS + F(1, 2**490)
                response = BASE_LOSS * 5 * quote.TRANS * t.S / quote.G
                for (i, counts, groups, dense, affected), n in placements(kind).items():
                    x, y = reverse(
                        kind, i, counts, groups, dense, even, rank if affected else None
                    )
                    factor = quote.TRANS * t.BETA * t.M[i] * n / quote.G
                    direct += factor * x
                    response += factor * y
                a, b = prices(kind, even, rank)
                assert (a, b) == (ceil(t.PROB * direct), ceil(t.PROB * response))
                print(
                    kind,
                    "even",
                    even,
                    "rank",
                    rank,
                    "direct",
                    a,
                    "response",
                    b,
                    "plus reserve",
                    3704842 + b,
                    flush=True,
                )
    print("reverse integrations", reverse.cache_info().currsize)


if __name__ == "__main__":
    report()

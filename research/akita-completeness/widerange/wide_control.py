from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, pairwise
from math import ceil

from wide_guard import (
    carried,
    direct_guard,
    empty_budget,
    endpoints,
    full,
    inverse,
    maximum,
    quantities,
    quote,
    t,
    weights,
)
from wide_layout import WIDTHS, height, layouts, placements
from wider import CAP, col, event_bounds, prices


@cache
def slot_counts(v, rows, e0):
    cells = Counter()
    for u in range(v, 30720, 512):
        if u < 12288:
            cells[u // 16 % 3] += 1
        elif u < 15808:
            r = (u - 12288) // 32
            if r in rows or r >= (60 if e0 else 65):
                cells[5 if r >= 65 else 8] += 1
        elif u < 29888:
            r = (u - 15808) // 128
            if r not in rows and r < (60 if e0 else 65):
                continue
            if not 24 <= u // 1024 <= 28:
                cells[6 if r < 109 else 8] += 1
        elif 30128 <= u < 30448 or 30464 <= u < 30528:
            cells[7] += 1
        elif u < 30536:
            cells[8] += 1
    return tuple(cells[i] for i in range(10))


def enumerate_layout(rows, e0):
    active = set(range(12)) | {29}
    for r in [*rows, *range(60 if e0 else 65, 110)]:
        for offset, stride in ((12288, 32), (15808, 128)):
            active.update((offset + stride * r + a) // 1024 for a in range(stride))
    zero = tuple(sorted(set(range(30)) - active))
    live = Counter()
    splits = Counter()
    for image in range(300):
        if image // 10 not in active:
            continue
        for i in range(8):
            j = (3312 + 8 * image + i) % 512
            live[j] += 1
            if 290 <= image < 294:
                splits[j] += 1
    assert splits == Counter(range(32))
    shape = Counter()
    for v in range(512):
        j = (3 * v + 2) % 512
        state = "none"
        if j < 240:
            if j // 8 in zero:
                state = "empty"
            else:
                state = "weak" if 96 <= j < 112 else "normal"
        band = 0 if j < 80 else 1 if j < 240 else 2 if j < 272 else 3
        shape[band, live[j], bool(splits[j]), state, slot_counts(v, rows, e0)] += 1
    return zero, shape


def energy_grid(length):
    step = 128 // length
    arr = [1]
    for i in range(length):
        w = step if i % 4 == 0 else 2 * step
        out = [0] * (len(arr) + 64 * w)
        for d in range(-8, 8):
            offset = d * d * w
            for k, count in enumerate(arr):
                out[offset + k] += count
        arr = out
    assert len(arr) == 14337 and sum(arr) == 16**length
    return list(accumulate(arr))


@cache
def site(i, k, split):
    m = t.M[i]
    a = []
    for cdf in (quote.CDF, list(accumulate(quote.half_grid())))[: 1 + split]:
        out = {}
        last = 0
        for p, q in pairwise(t.GRIDP):
            need = (1 - q / quote.DENS) * cdf[-1]
            while cdf[last] < need:
                last += 1
            price = 1 + t.P[i][ceil(F(last * k, m))]
            out[p] = price
        out[t.GRIDP[-1]] = 1 + t.P[i][ceil(F(14336 * k, m))]
        a.append(out)
    z = {p: F(m * ((k - split) * a[0][p] + split * a[-1][p]), k) for p in t.GRIDP}
    assert endpoints(weights(i, k, split)) == z
    return z


@cache
def from_end(width, e0, counts, index):
    values = event_bounds(width, e0, counts)[index]
    cap = t.HI - carried.ORIGIN if index == 3 else CAP
    return full.control.list_check(list(values), cap)


@cache
def reverse(width, e0, i, k, split, state, counts):
    kind = {"normal": 0, "weak": 1, "none": 2, "empty": 2}[state]
    bins = (
        from_end(width, e0, counts, kind),
        from_end(width, e0, counts, 3),
        endpoints(direct_guard(width, e0)),
        endpoints(inverse(True)),
        site(i, k, split),
    )
    prev = [None] * 5
    direct = fee = F()
    for hi, lo in pairwise(sorted({0}.union(*bins), reverse=True)):
        prev = [b.get(hi, x) for b, x in zip(bins, prev, strict=True)]
        norm, z, d, r, w = prev
        h = max(t.LO, carried.ORIGIN + z)
        if state == "empty":
            budget = empty_budget(i)
        else:
            (x, a), (y, b) = next(
                (a, b) for a, b in pairwise(t.tariff(i)) if a[0] <= h <= b[0]
            )
            budget = a + (b - a) * (h - x) / (y - x)
        ratio = (norm / budget) ** 4
        direct += (hi - lo) * w * d * t.up(ratio, 10**18)
        fee += (hi - lo) * w * r * t.up(max(0, ratio - 1), 10**18)
    mult = t.PROB * quote.TRANS * t.BETA / quote.G
    ans = direct * mult, fee * mult
    front = col(width, e0, i, k, split, state, counts)
    assert all(0 <= b - a < F(1, 10**6) for a, b in zip(ans, front, strict=True))
    return ans


def check(width, e0):
    tested = set()
    rows_max = 0
    mu = maximum(width, e0)
    for (rs, starts), (zero, shape, indices) in zip(
        placements(width).items(), layouts(width, e0), strict=True
    ):
        assert (zero, shape) == enumerate_layout(rs, e0)
        assert all(x <= y for x, y in zip(quantities(zero), mu, strict=True))
        assert indices == starts
        for first in starts:
            slots = range(6 * first, 6 * min(first + width, 2560))
            assert rs == tuple(sorted({x // 256 for x in slots}))
            rows_max = max(rows_max, max(Counter(x % 256 for x in slots).values()))
            tested.add(first)
    assert tested == set(range(2560))
    assert rows_max + 45 + 5 * e0 == height(width, e0)
    assert list(prices(width, e0, col)) == list(prices(width, e0, reverse))
    print("verified", width, e0, len(tested), "max early count", rows_max, flush=True)


if __name__ == "__main__":
    assert energy_grid(128) == list(quote.CDF)
    assert energy_grid(64) == list(accumulate(quote.half_grid()))
    print("verified both energy grids", flush=True)
    for width in WIDTHS:
        for e0 in (False, True):
            check(width, e0)
    print("reverse checks", reverse.cache_info().currsize)

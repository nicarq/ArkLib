from fractions import Fraction as F
from functools import cache

import bound
import charged_profiles as cp
import single_side
from charged_profiles import book, carried, fm, include_bias, pm, t
from five_inputs import full, quote


@cache
def phase(kind, m, a, b, s, j):
    (n, groups), signed = kind
    assert (n, groups) == (0, 0) or 1 <= groups <= n <= 7
    late = book.phase(m, a, 1, s, 5, False, j)
    early = book.phase(m, groups * a, 1, s, n, False, j) if n else (book.UNIT,) * 65
    pair = tuple(book.up(x * y, book.UNIT) for x, y in zip(late, early, strict=True))
    if b or not signed:
        return pair
    low = book.phase(m, 4 * m, 1, s, 4, False, j)
    return tuple(
        book.up(x * include_bias(y, m * s), book.UNIT)
        for x, y in zip(pair, low, strict=True)
    )


fm.phase = phase


@cache
def single(k, counts):
    rows = []
    for p in t.GRIDP:
        p0 = min(p, F(1, 8))
        cells = full.cells(p0, False)
        u, r = (
            sum(n * pair[j] for n, pair in zip(counts, cells, strict=True))
            for j in range(2)
        )
        w, z = t.new_cells(p0, 10)
        d = carried.EDGE * carried.SCALE * (r + t.root(w * z, 2)) + 11
        h = t.up(carried.SLOPE * (u + w))
        (mu, _, _, abs4), _, low4 = single_side.moments(k, p, False)
        (_, second, _, fourth), middle4, _ = single_side.moments(k, p, True)
        norm = (
            fourth
            + F(4, 1000) * t.root(abs4**3, 4)
            + 6 * 157353 * second
            + 4 * 4300000 * mu
            + 3 * 157353**2
        )
        carry = carried.LOW * (
            16 * t.root(middle4, 4, t.SCALE) + t.root(low4, 4, t.SCALE)
        )
        rows.append(
            (
                t.up(t.root(fourth, 4, t.SCALE) + d + carry),
                t.up(t.root(norm, 4, t.SCALE) + d + carry),
                h,
            )
        )
    return tuple(
        t.tops(list(r), cap)
        for r, cap in zip(
            zip(*rows, strict=True),
            (pm.CAP, pm.CAP, t.HI - carried.ORIGIN),
            strict=True,
        )
    )


@cache
def whole_guard():
    return quote.denoms(pm.norms(0, True))


bound.guard = whole_guard


@cache
def value(i, key, weak):
    plain, opening, levels = cp.curves(*key) if len(key) > 2 else single(*key)
    total = F()
    for p, w, r, x, z in quote.join(
        pm.weights(i, False),
        bound.guard(),
        plain if weak or i >= 2 else opening,
        levels,
    ):
        h = carried.ORIGIN + z
        if weak:
            ratio = (x + max(0, h - 620)) / 1500
        else:
            ratio = x / bound.rate(i, h, False)
        total += p * w * t.up(r * max(0, ratio**4 - 1), 10**12)
    return 10**9 * quote.TRANS * t.BETA * total / quote.G

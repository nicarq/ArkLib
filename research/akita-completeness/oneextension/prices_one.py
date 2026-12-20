from fractions import Fraction as F
from math import ceil, comb
from pathlib import Path
from sys import path

from incidence_one import FEW, SRC, Q, errors

HERE = Path(__file__).resolve().parent
path.insert(0, str(SRC / "fiveactive"))
path.insert(0, str(FEW))

from costs import full
from price_openings import (
    CAP,
    OUTER,
    carried,
    placements,
    prices,
    profile_lists,
    quote,
    rates,
    t,
)


def point_loss():
    prefactor = (
        OUTER * t.PROB * quote.TRANS * t.BETA * t.M[1] * 16 * t.P[1][-1] * 5 / quote.G
    )
    scale = prefactor / t.ceiling(1, t.HI) ** 4
    fee = F()
    for r in range(1, 5):
        affine = F(9 * 1200**r, Q**4)
        test = F(12 * 1200**r, Q**3)
        pair = F(12 * 6 * 120**2 * 331500, Q**3)
        fee += comb(4, r) * CAP ** (4 - r) * 224**r * (affine + test + pair)
    return scale * fee


def columns(kind):
    by_digit = {}
    for j in range(96, 112):
        middle, high = (171 * (j - d) % 512 for d in (1, 2))
        assert middle < 448 and high < 448
        counts = list(full.shape(high))
        counts[6] += 2
        groups = (12,) + (2,) * 6 if kind == "pairs" else (13, 3, 3, 3, 2)
        shape = (1, tuple(counts), groups, False, True)
        by_digit.setdefault(shape, []).append(j % 8)
    assert {k: len(v) for k, v in by_digit.items()} == {
        k: n for k, n in placements(kind).items() if k[-1]
    }
    return by_digit


def inserted_rates(kind, even, terms):
    costs = [[F()] * 5 for _ in range(2)]
    reference = [[F()] * 5 for _ in range(2)]
    for (band, counts, groups, dense, weak), digits in columns(kind).items():
        rows = profile_lists(kind, counts, groups, dense, even)
        lists = tuple(
            t.tops(row, limit)
            for row, limit in zip(
                rows, (CAP, CAP, CAP, t.HI - carried.ORIGIN), strict=True
            )
        )
        factor = t.PROB * quote.TRANS * t.BETA * t.M[band] * OUTER / quote.G
        mult = [sum(terms[d][r] for d in digits) for r in range(5)]
        raw = [[F()] * 5 for _ in range(2)]
        for mass, mean, norm, fourth, z, w, d, r in quote.join(
            *lists, carried.quantile(band), *carried.costs()
        ):
            unit = (
                factor * mass * w / t.ceiling(band, max(t.LO, carried.ORIGIN + z)) ** 4
            )
            for power, value in enumerate((fourth**3, norm**2, mean, 1), 1):
                x = unit * comb(4, power) * 224**power * value
                raw[0][power] += x * d
                raw[1][power] += x * r
        for b in range(2):
            for power in range(1, 5):
                reference[b][power] += raw[b][power] * len(digits)
                costs[b][power] += raw[b][power] * mult[power]
    assert tuple(tuple(ceil(v) for v in row) for row in reference) == rates(kind, even)
    return costs


def replay():
    fee = point_loss()
    assert 0 < fee < 1
    print("point and Fourier price in trillionths of a ppb", ceil(10**12 * fee))
    terms = errors()
    for kind in ("pairs", "triple"):
        for even in (False, True):
            base = prices(kind, even)
            rows = inserted_rates(kind, even, terms)
            for i, key in enumerate(("direct", "response")):
                total = base[i] + ceil(sum(rows[i]) + fee)
                print(
                    kind,
                    "even",
                    even,
                    key,
                    "base",
                    base[i],
                    "ceilings",
                    *(ceil(x) for x in rows[i][2:]),
                    "total",
                    total,
                    flush=True,
                )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    replay()

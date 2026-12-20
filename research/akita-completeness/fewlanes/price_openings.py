from fractions import Fraction as F
from functools import cache
from math import ceil, comb
from os import environ
from pathlib import Path
from sys import path

from incidence import errors as lane_errors
from mask_law import OUTER, H, Q

HERE = Path(__file__).resolve().parent
SRC = Path(environ.get("SRC", HERE.parent)).resolve()
environ["SRC"] = str(SRC)
environ.setdefault("TARIFF", str(HERE / "tariff.json"))
path.insert(0, str(SRC / "fiveactive"))

from costs import CAP, placements, prices, profiles, resources
from five_inputs import carried, quote, t
from five_moments import bound, signed
from weak import errors as weak_errors

if not __debug__:
    raise RuntimeError("Use assertions.")


@cache
def profile_lists(kind, counts, groups, dense, even):
    items = profiles(kind, counts, groups, dense, even)
    data = resources(counts, groups, dense, even)
    values = []
    for p, (d1, d2, d3, b, h), (opening, plain, z) in zip(
        t.GRIDP, data, items, strict=True
    ):
        p = min(p, F(1, 8))
        (mu, v, _, _), _, _ = bound(kind, p)
        second, _, _ = signed(kind, p)
        s = second + 2 * mu * d1 + d2
        first = (1 + carried.CARRY) * mu
        root = t.root(s, 2, t.SCALE) + b + 11 + carried.CARRY * t.root(v, 2, t.SCALE)
        assert h == z
        values.append((t.up(first), t.up(root), plain, h))
    means, norms, fourths, heights = map(list, zip(*values, strict=True))
    return means, norms, fourths, heights


@cache
def rates(kind, even):
    result = [[F()] * 5 for _ in range(2)]
    n = 0
    for (i, counts, groups, dense, affected), number in placements(kind).items():
        if not affected:
            continue
        assert i == 1
        n += number
        rows = profile_lists(kind, counts, groups, dense, even)
        caps = (CAP, CAP, CAP, t.HI - carried.ORIGIN)
        lists = tuple(t.tops(row, limit) for row, limit in zip(rows, caps, strict=True))
        mult = t.PROB * quote.TRANS * t.BETA * t.M[i] * number * OUTER / quote.G
        for mass, mean, norm, fourth, z, w, d, r in quote.join(
            *lists, carried.quantile(i), *carried.costs()
        ):
            rate = t.ceiling(i, max(t.LO, carried.ORIGIN + z))
            unit = mass * mult * w / rate**4
            for power, val in enumerate((fourth**3, norm**2, mean, 1), 1):
                term = unit * comb(4, power) * 224**power * val
                result[0][power] += term * d
                result[1][power] += term * r
    assert n == 16
    return tuple(tuple(ceil(x) for x in row) for row in result)


def point_loss():
    scale = (
        OUTER * t.PROB * quote.TRANS * t.BETA * t.M[1] * 16 * t.P[1][-1] * 5 / quote.G
    )
    scale /= t.ceiling(1, t.HI) ** 4
    error = sum(
        F(12 * (2 * H[r] + 1) ** r, Q**4)
        * comb(4, r)
        * CAP ** (4 - r)
        * (224 * 43) ** r
        for r in range(1, 5)
    )
    fourier = sum(
        F(9 * 1200**r, Q**4) * comb(4, r) * CAP ** (4 - r) * 224**r for r in range(1, 5)
    )
    return scale * (error + fourier)


def charge(kind, even, errors):
    base = prices(kind, even)
    fees = rates(kind, even)
    return tuple(
        value
        + ceil(sum(a * b for a, b in zip(cost, errors, strict=True)) + point_loss())
        for value, cost in zip(base, fees, strict=True)
    )


def report():
    assert 0 < point_loss() < 1
    print("point contribution below one ppb")
    for source in ("pairs", "triple"):
        for even in (False, True):
            print(
                source,
                "even",
                even,
                "raw rates including transfer",
                *rates(source, even),
                flush=True,
            )
            tests = [(f"rank-{rank}", weak_errors(rank)) for rank in (4, 5, 6)]
            for label in ("even", "odd", "twin", "both"):
                if even and label != "even":
                    continue
                for free in (False, True):
                    test = label + ("-free" if free else "-fixed")
                    tests.append((test, lane_errors(label, free)))
            for test, errors in tests:
                direct, response = charge(source, even, errors)
                pooled = response + 3704842
                print(
                    source,
                    "even",
                    even,
                    "test",
                    test,
                    "direct",
                    direct,
                    "response",
                    response,
                    "plus reserve",
                    pooled,
                    flush=True,
                )
                if source == "triple" or test not in ("even-fixed", "odd-fixed"):
                    assert response < 295158


if __name__ == "__main__":
    report()

import os
import json

import sys
from pathlib import Path
from fractions import Fraction as F
from math import ceil, comb

here = Path.cwd()
src = Path(os.environ["SRC"])
sys.path.insert(0, str(src / "fewlanes"))
from price_openings import CAP, Q, OUTER, t, quote, point_loss, rates, prices
from incidence import bounds, errors
from price_openings import carried, placements, profile_lists
from costs import BASE_LOSS, integrate


def loss():
    c = OUTER * t.PROB * quote.TRANS * t.BETA * t.M[1] * 16 * t.P[1][-1] * 5 / quote.G
    c /= t.ceiling(1, t.HI) ** 4
    return c * sum(
        F(12 * Q + 9, Q**4) * 1200**r * comb(4, r) * CAP ** (4 - r) * 224**r
        for r in range(1, 5)
    )


def precise(bias):
    caps = (CAP, CAP, CAP, t.HI - carried.ORIGIN)
    base = [BASE_LOSS + F(1, 2**490), BASE_LOSS * 5 * quote.TRANS * t.S / quote.G]
    fees = [[F()] * 5 for _ in base]
    total = affected = 0
    for (i, count, groups, dense, sensitive), number in placements("triple").items():
        total += number
        scale = quote.TRANS * t.BETA * t.M[i] * number / quote.G
        for j, v in enumerate(integrate("triple", i, count, groups, dense, False)):
            base[j] += scale * v
        if not sensitive:
            continue
        affected += number
        assert i == 1
        rows = profile_lists("triple", count, groups, dense, False)
        terms = [t.tops(row, cap) for row, cap in zip(rows, caps, strict=True)]
        for mass, mean, norm, fourth, z, w, direct, response in quote.join(
            *terms, carried.quantile(i), *carried.costs()
        ):
            ceiling = t.ceiling(i, max(t.LO, carried.ORIGIN + z))
            weight = scale * OUTER * mass * t.PROB * w / ceiling**4
            for power, x in enumerate((fourth**3, norm**2, mean, 1), 1):
                value = weight * comb(4, power) * 224**power * x
                fees[0][power] += value * direct
                fees[1][power] += value * response
    assert total == 512 and affected == 16
    assert tuple(ceil(v * t.PROB) for v in base) == prices("triple", False)
    assert tuple(tuple(ceil(x) for x in fee) for fee in fees) == rates("triple", False)
    ceilings = []
    for starting, fee in zip(base, fees, strict=True):
        value = (
            starting * t.PROB
            + loss()
            + sum(x * y for x, y in zip(fee, bias, strict=True))
        )
        print(
            "base, rates, total in millionths of a billionth",
            ceil(starting * t.PROB * 10**6),
            *(ceil(x * 10**6) for x in fee[1:]),
            ceil(value * 10**6),
        )
        ceilings.append(ceil(value))
    return tuple(ceilings)


if __name__ == "__main__":
    print("point loss new, old in ppb", float(loss()), float(point_loss()), flush=True)
    assert 0 < loss() < 1
    print(
        "incidences in billionths",
        *(ceil(10**9 * x) for x in bounds("twin", False)),
        flush=True,
    )
    bias = errors("twin", False)
    print("costs x1000", *(ceil(10**3 * x) for x in bias), flush=True)
    fee = rates("triple", False)
    print("rates", fee, flush=True)
    base = prices("triple", False)
    print("base", base, flush=True)
    out = tuple(
        value + ceil(sum(a * b for a, b in zip(cost, bias, strict=True)) + loss())
        for value, cost in zip(base, fee, strict=True)
    )
    print("direct and D ceilings ppb", out)
    assert out[1] <= 82910
    sharper = tuple(F(x) for x in json.loads((here / "bias.json").read_text()))
    assert all(a <= b for a, b in zip(sharper, bias, strict=True))
    exact = tuple(
        value + ceil(sum(a * b for a, b in zip(cost, sharper, strict=True)) + loss())
        for value, cost in zip(base, fee, strict=True)
    )
    print("improved direct and D ceilings ppb", exact)
    assert exact == (3056359, 46916)
    exact = precise(sharper)
    print("final direct and D ceilings ppb", exact)
    assert exact == (3056316, 46647)
    for tag, base in (
        ("twin", exact[1]),
        ("unit", 97324),
        ("twin-odd", 82910),
        ("both", 29994),
    ):
        for count, ratio, overhead in [
            (0, 1000000, 0),
            (1, 1010414, 303),
            (4, 1040720, 833),
        ]:
            print(tag, "split", count, "D ppb", ceil(F(base * ratio, 10**6)) + overhead)

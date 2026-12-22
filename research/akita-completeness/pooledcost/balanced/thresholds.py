from fractions import Fraction as Q
from hashlib import sha256
from math import ceil
from pathlib import Path
import json

from high import budget, constants, counts1, density2, eps, floor, goal, high, K, root4
from opening import BANDS, J, L, LIMIT, STEP, intervals

assert __debug__


def hull(values, powers):
    corners = []
    for value, power in zip(values, powers, strict=True):
        if corners and corners[-1][0] == power:
            corners.pop()
        while len(corners) > 1:
            a, b = corners[-2]
            x, y = corners[-1]
            if (y - b) * (power - x) > (value - y) * (x - a):
                break
            corners.pop()
        corners.append((power, value))
    return corners


def slope(bands, powers, target):
    heights = 0
    widths = []
    for size, row in zip(BANDS, bands, strict=True):
        corners = hull(row, powers)
        assert corners[0][0] == 0
        heights += size * corners[0][1]
        for (a, b), (x, y) in zip(corners, corners[1:]):
            if b < y:
                widths.append((Q(y - b, x - a), size * (y - b)))
    assert heights < target
    for rate, delta in sorted(widths, reverse=True):
        heights += delta
        if heights >= target:
            return rate
    raise ValueError("Unreachable slope target")


def moment(bands, powers, radius):
    target = radius * 512 * L
    rate = slope(bands, powers, target)
    weight = rate.numerator
    unit = rate.denominator
    intercept = 0
    for size, row in zip(BANDS, bands, strict=True):
        intercept += size * max(
            unit * z - weight * b for z, b in zip(row, powers, strict=True)
        )
    assert weight > 0 and target * unit > intercept
    return (target * unit - intercept) / (weight * 512)


def floor_root(power, value):
    low, top = 0, 1
    while top**power <= value:
        top *= 2
    while low + 1 < top:
        center = (low + top) // 2
        if center**power <= value:
            low = center
        else:
            top = center
    assert low**power <= value < (low + 1) ** power
    return low


def certificates():
    data = Path("quotes.json").read_bytes()
    assert (
        sha256(data).hexdigest()
        == "20e93cb9bf403c24c8bc3e2f67556d7289e0b1731407f85ae2a0a8c7fc594dd5"
    )
    bands = json.loads(data)
    assert len(bands) == 24
    curves = {}
    tests = [(4, shift) for shift in range(0, 4001, 1000)] + [(6, 0), (8, 0)]
    for k, s in tests:
        powers = [max(0, x - STEP + 1 - s) ** k for x in range(0, LIMIT + 1, STEP)]
        floors = []
        prices = []
        for (l, u, radius, _, _), values in zip(intervals(), bands, strict=True):
            bound = moment(values, powers, radius)
            floors.append(floor_root(k, bound))
            prices.append(bound / (u - floor))
        scale = floor_root(k, min(prices))
        cutoff = floor_root(k, budget(0) * scale**k)
        cost = eps + density2 * (floor + Q(cutoff, scale) ** k)
        assert cost <= goal
        print(
            "power",
            k,
            "shift",
            s,
            "scale",
            scale,
            "sufficient norm",
            cutoff,
            "ppb",
            ceil(J * cost),
        )
        print("per interval", *floors)
        if k == 4:
            curves[s] = floors
            low = cutoff - K
            fee = Q(cutoff**3 * K, scale**4)
            raw = budget(fee) * J // 1
            assert cutoff > K and raw >= 0
            assert fee + Q(cutoff**3 * low, scale**4) == Q(cutoff, scale) ** 4
            assert (
                eps + density2 * (floor + fee + Q(raw, J))
                <= goal
                < eps + density2 * (floor + fee + Q(raw + 1, J))
            )
            print("low shift", s - 966, "sufficient norm", low, "raw budget ppb", raw)
    return curves


def thresholds(curves, theta, detail=False):
    cuts = []
    for j, (l, u, _, _, _) in enumerate(intervals()):
        x = root4((u - floor) * K**4 / theta)
        h = ceil(high(x))
        assert h >= high(x) and x**4 * theta >= (u - floor) * K**4
        cuts.append([bounds[j] - h for bounds in curves.values()])
        if detail:
            print(l, u, x, h, *cuts[-1])
    gates = [min(column) for column in zip(*cuts, strict=True)]
    base = eps + density2 * (floor + theta)
    remaining = budget(theta) * J // 1
    assert 0 <= remaining and base + density2 * Q(
        remaining, J
    ) <= goal < base + density2 * Q(remaining + 1, J)
    print(
        "fee ppm",
        int(theta * 10**6),
        "subevent ppb",
        ceil(base * J),
        "available ppb",
        remaining,
        "cutoffs",
        *gates,
    )


if __name__ == "__main__":
    constants(counts1())
    assert 966 * 126976 >= 448 * 83776 + 3 * Q(54408, 1000) * 520800
    curves = certificates()
    for n in [500, 1000, 1500, 2000, 2500, 3000, 3500, 3900]:
        thresholds(curves, Q(n, 10**6), detail=n == 2000)

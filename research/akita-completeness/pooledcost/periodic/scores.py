from fractions import Fraction as F
from math import ceil
from pathlib import Path
import sys

import evaluator as e

sys.path.insert(0, str(e.src / "fourword/residual"))
from capture_check import compare, spectral
from envelope import MILLION, grids, root_upper
from examples import energies, image_prices


def row(name, table, rates, bands):
    h = e.evaluate(
        name, e.first, earlier_ok=True, proposal_ok=True, tensor_required=True
    )
    assert h.valid and h.enabled and h.mult > 0
    energy = energies(Path(f"{name}.bin"), 6144)
    shape = spectral(Path(f"{name}.s2"))
    weights, avg = image_prices(energy, rates, bands)
    assert weights == h.weights
    low, middle = [
        [sum(energy[k] for k in range(j, 3072, 512) if k % 3 == d) for j in range(512)]
        for d in range(2)
    ]
    totals = [F()] * 3
    for j, (energy, correlation) in enumerate(shape):
        k, cap = 1, 14336
        if j < 240:
            start = j // 8 * 8
            part = slice(start, start + 8)
            k = sum(weights[part]) // max(weights[part])
            cap = next(c for c in (5500, 6000, 14336) if max(avg[part]) <= c)
        prices, fee = table[bands[j], cap, k]
        y = low[j] + middle[j]
        assert y == h.Y[j]
        radius = root_upper(low[j - 2]) + 16 * root_upper(middle[j - 1])
        for i, value in enumerate(compare(prices, fee, y, radius, energy, correlation)):
            totals[i] += weights[j] * F(ceil(MILLION * value), MILLION)
    assert h.T <= totals[0] / h.V < h.T + F(1, MILLION)
    print(name, "ceilings in ppm", *(ceil(x / h.V) for x in totals), "P", h.P)


if __name__ == "__main__":
    table, _, rates, bands = grids()
    for example in ("one", "other", "full"):
        row(example, table, rates, bands)

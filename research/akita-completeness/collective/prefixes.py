"""Upper scores over all possible residual placements on the 70 archived histories."""
from fractions import Fraction as F
from math import ceil

from mixture import C, H, P, PPB, UNIT, boundaries, counts, lanes, plane, prior, weights
from pack import read


def envelope(x):
    z = max(-F(1, 4), x)
    return P + C*(z + F(4, 3)*z*z) + F(5, 4)*z**8


def column_saving(cells):
    saving = 0
    for j in range(512):
        energies = cells[(j-3312)%512::512]
        band = prior.t.band(j)
        assert len(energies) == prior.BANDS[band][2]
        price = prior.rates(band)
        individual = sum(price[e] for e in energies)
        pooled = len(energies)*price[sum(energies)//len(energies)]
        saving += max(0, individual-pooled)
    return saving


def residual(cells):
    worst = best = 0
    for block in range(30):
        prices = []
        for row, i in enumerate(lanes(block)):
            start = block*80+row*8
            values = prior.rates(i)
            fee = sum(values[energy] for energy in cells[start:start+8])
            prices.append(fee - 8*plane("residual", i)[0])
        remaining = counts(block)[2]
        worst += sum(sorted(prices, reverse=True)[:remaining])
        best += sum(sorted(prices)[:remaining])
    return best, worst


def report():
    samples = read()
    weight = sum(w for part, w in weights().items() if part.kind == "residual")
    fixed, _ = boundaries()
    assert C/3 > 10*F(1, 4)**7
    print("prefix, min and max sum above residual means, saving, largest ppb before and after")
    passed = set()
    before = set()
    for name, cells in sorted(samples.items()):
        best, worst = residual(cells)
        saving = column_saving(cells)
        old = min(1, weight*envelope(H*worst/weight))
        score = min(1, weight*envelope(H*(worst-saving)/weight))
        assert score <= old
        print(name, best, worst, saving, ceil(PPB*old), ceil(PPB*score))
        if fixed + old < F(4, 1000):
            before.add(name)
        if fixed + score < F(4, 1000):
            passed.add(name)
    print("before", len(before), "after", len(passed), "misses", *sorted(samples.keys()-passed))
    print("distinct image arrays", len(set(map(tuple, samples.values()))))
    print("comparison threshold with no source excess ppb", PPB*(F(4, 1000)-fixed)//1)
    print("sum above means in billions and clipped score ppb")
    for s in (-100, -25, 0, 5, 10, 15, 20, 40, 80, 160, 240):
        print(s, ceil(PPB*min(1, weight*envelope(H*s*UNIT/weight))))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()

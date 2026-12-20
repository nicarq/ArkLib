import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path

ROOT = Path.cwd().parents[1]
sys.path.insert(0, str(ROOT))
from frequencies import prices

cost = prices.cost
ref = cost.ref
PPB = 10**9


def base_costs():
    values = prices.levels()
    saved = {}
    known = residual = mass = 0
    count = 0
    for group, w in ref.weights().items():
        fee = w * max(cost.quote(group, w, choice) for choice in group.options)
        if group.kind != "residual":
            known += fee
            continue
        residual += fee
        if not 23 <= group.block <= 28:
            continue
        count += 1
        for (band,) in group.options:
            if (band, w) not in saved:
                saved[band, w] = prices.bound(band, w, values)
        mass += 10 * w * max(saved[b, w] for (b,) in group.options)
    assert count == 36 and ref.inventory() == cost.M
    selected = cost.EARLY * mass
    assert selected < 2**75
    prices_only = cost.EARLY * (
        ref.prior.DENSITY * known + cost.grid.DENSITY * residual
    )
    cutoff = cost.T**4096
    earlier = sum(F(1, 2**i) for i in (76, 159, 91))
    return prices_only + cutoff + earlier, selected


def report():
    base, selected = base_costs()
    prior = F(2, 2**131) + F(7, 2**124)
    paired = F(1, 2**138) + F(1, 2**148)
    monomial = F(1, 2**197) + F(8, 2**1568) + F(1, 2**133)
    mixed = F(1, 2**129)
    scalar = sum(F(1, 2**i) for i in (169, 107, 132))
    total = selected * (prior + paired + monomial + mixed + scalar)
    assert total < F(1, 2**32)
    joint = base + total
    print("selected Fourier weight ceil", ceil(selected))
    print("previous cube fee in 1e-15 units", ceil(10**15 * selected * prior))
    print("combined comparison fee in 1e-15 units", ceil(10**15 * total))
    print("reference with comparisons in ppb", ceil(PPB * joint))
    margin = 4_000_000 - ceil(PPB * joint)
    coefficient = 5 * cost.EARLY * cost.GAMMA * cost.S / cost.GAP
    print("remaining ppb", margin, "sufficient pooled raw ppb", margin // coefficient)
    assert margin == 100313 and margin // coefficient == 8006


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()

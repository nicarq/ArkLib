import sys
from fractions import Fraction as F
from math import ceil, comb
from pathlib import Path

ROOT = Path.cwd().parents[1]
sys.path.insert(0, str(ROOT))
from faces.price import PPB, base_costs, cost, prices
from interiors import ends


def powers(*bits):
    return sum(F(1, 2**b) for b in bits)


def report():
    base, selected = base_costs()
    old = (
        2 * powers(131)
        + 7 * powers(124)
        + powers(138, 148, 197, 133, 129, 169, 107, 132)
        + 8 * powers(1568)
    )
    assert ceil(PPB * (base + selected * old)) == 3899687
    choices = 14 * sum(comb(2048, 2 * i) for i in (1, 2, 3))
    eighth = F(72, 100) * powers(99)
    aligned = F(796, 1000) * powers(98)
    assert choices * F(3147954053, 10**12) ** 3072 < eighth**256
    assert 43 * 2**43 * F(19, 25) ** 4096 < aligned**16
    assert 2 * 1024 * (2**32 - 100) + 14 < 2**43
    tests = 6 * 4 * 6**9 * 9 * 4 * 128**2 * 4
    assert tests < 2**50 and tests * F(251, 250) * powers(137) < powers(86)
    orientations = 6 * 4 * 512 * 128 * 36**2 * 4 * 9 * 1024
    assert orientations < 2**47
    assert 16 * 2**47 * F(251, 250) * powers(137, 3645) < powers(84)
    starts = 6 * 4 * 512 * 4 * 9
    different = starts * 7 * 5**9 * 128**2 * 1024
    seven = starts * 36 * 128 * 256
    six = seven * 128 * 36
    earlier_five = starts * 128 * 8 * 128 * 36**2 * 1024
    assert different < 2**67 and seven < 2**43
    assert six < 2**52 and earlier_five < 2**57
    extensions = different + seven + six + earlier_five
    assert extensions * F(251, 250) * powers(137, 3645) < powers(69)
    outside = 24 * 4 * 512**2 * 4 * 2 * 512 * 11 * 8
    inside = 36 * 512 * 4 * 128 * 2 * 64 * 512 * 11 * 8
    assert outside * F(251, 250) * powers(137) < powers(92)
    assert inside * F(251, 250) * powers(137) < powers(90)
    assert powers(66, 64, 62, 86, 64, 96, 84, 69, 92, 90) < powers(60)
    restricted = 48 * 10 * F(251, 250)
    charges = {
        "previous comparisons": old * selected,
        "equality and ranks three and four": selected
        * (powers(138, 104, 128, 104, 132) + eighth),
        "two interiors and two endpoints": selected * powers(232, 166, 107, 105),
        "starting ranks": selected * (powers(184, 246, 493) + aligned),
        "before exposure": selected * (powers(128, 368, 800, 126) + 20 * powers(194)),
        "pivot and lift": selected * powers(100) + restricted * powers(50),
        "local offsets": powers(35, 34),
        "counted exceptions": powers(60),
        "end blocks": ends.price(prices),
    }
    for name, charge in charges.items():
        print(name, "ceil quadrillionths", ceil(10**15 * charge))
    full = sum(charges.values())
    print("all comparisons and new exceptions ceil quadrillionths", ceil(10**15 * full))
    total = ceil(PPB * (base + full))
    print("joint reference ppb", total)
    margin = 4_000_000 - total
    coefficient = 5 * cost.EARLY * cost.GAMMA * cost.S / cost.GAP
    print("remaining ppb", margin, "sufficient pooled raw ppb", margin // coefficient)
    assert total == 3899826 and margin == 100174 and margin // coefficient == 7995


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()

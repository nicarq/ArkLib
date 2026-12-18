from fractions import Fraction as F
from hashlib import sha256
from math import ceil
from pathlib import Path
import runpy
import sys

from errors import NEW

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "shiftprice"))
prices = runpy.run_path(str(ROOT / "shiftprice/prices.py"))
from mask_cross import joint, complete, placement
from integrate import c, grid, ETA, UNIT, denominator, fourth_up, tariff_fourth


def charges():
    assert not c.aggregate.cache_info().currsize
    c.PAIRS = tuple((a,) for a in range(4))
    assert list(c.parts(300))[-4:] == [[(0,)]]*4
    mean = c.baseline()
    first, second, sixth = c.aggregate(300)
    ratio, _, h = c.parameters(mean)
    first, second, sixth = first*h, second*h**2, sixth*h**6
    transfer = grid.START*grid.RHO
    tail = transfer*sixth/ETA**6
    inverse = fourth_up(transfer*(1+4*first+20*second+1000*sixth))
    costs = [fourth_up(transfer*tariff_fourth(i))*c.BANDS[i][2] for i in range(5)]
    cutoff = 2400*transfer*F(c.MASS-c.square_cdf(1)[c.CAP], c.MASS)
    reserve = cutoff+F(1, 2**77)+grid.TAIL+c.OPENING+F(1, 2**39)+c.EXCEPTION+NEW
    assert mean == 511903766800 and reserve < F(1, 10**6)
    assert inverse <= F(1053, 1000) and tail+reserve <= F(147, 10**6)
    ceilings = (1934520417, 866939792, 895619524, 858345219, 3541087230)
    assert all(a <= b for a, b in zip(costs, ceilings, strict=True))
    print("baseline, reciprocal per billion", mean, ceil(inverse*UNIT))
    print("column fourth norms", *(ceil(x) for x in costs))
    penalty = 0
    for j, i in enumerate(prices["COLUMNS"]):
        moments = joint(3, 11, *placement(j))
        penalty += costs[i]*complete(moments, i < 2)/prices["capacity"](i)
    variable = penalty*inverse*ratio/mean
    total = variable+tail+reserve
    print("variable, tail, reserves per trillion", *(ceil(10**12*x) for x in (variable, tail, reserve)))
    print("joint L3 allowance per trillion and ppm", ceil(total*10**12), ceil(total*10**6))
    assert ceil(total*10**6) == 6748


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert sha256(Path("levels.txt").read_bytes()).hexdigest() == (
        ROOT / "slices/hits.log").read_text().splitlines()[-1].split()[-1]
    denominator()
    prices["setup"]()
    checks = sum(grid.verify(i) for i in range(5))
    assert checks == 11122725
    print("price inequalities", checks)
    charges()

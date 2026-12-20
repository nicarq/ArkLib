"""Lift the fixed trial quotes to charges on the pre-search L2 history."""
from bisect import bisect_left
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"middlebound"))
from replay import compute, support as s
from pack import read
from mixture import counts, lanes

PPB = 10**9
R = int(s.TRIAL*PPB)
K = int(s.T*s.N*s.UNIT)
SLOPES = (5, 3, 3, 3)


def segment(points, numerator, denominator):
    price = s.at(points, numerator, denominator)
    target = -(-numerator//denominator)
    if target >= points[-1][0]:
        return price, price, price
    pos = max(1, bisect_left(points, (target,)))
    (x, u), (z, v) = points[pos-1:pos+1]
    den = z-x
    a = u*z-v*x
    assert a >= 0 and a*denominator+(v-u)*numerator <= price*den*denominator
    return price, a//den, -(-a//den)


def offer(centre, width, variance, cap):
    index = max(0, -(-centre//50))+1
    if 50*index >= s.TOP:
        return (s.LEVELS[-1],)*3
    return min(segment(s.frontier(index, k, cap),
                       s.RATIO.numerator*(s.UNIT*variance+k*width**4), s.RATIO.denominator)
               for k in s.KS[cap])


def charge(price, lo, hi):
    a = lo if price < K else hi
    assert 0 <= lo <= hi <= price
    return min(PPB, -(-R*(price-a)//(K-a))) if a < K else PPB


def extremes(cells):
    lo = hi = 0
    for block in range(30):
        n, h, _ = counts(block)
        values = []
        for row, band in enumerate(lanes(block)):
            start = 80*block+8*row
            total = sum(cells[start:start+8])
            values.append(SLOPES[band]*(total-8*4816) if total else 0)
        values.sort()
        lo += sum(values[:n+h])
        hi += sum(values[10-n-h:])
    return lo, hi


def report(executable):
    improved = compute(executable)
    prior = (ROOT/"collective/support.log").read_text().splitlines()[1:-1]
    known = {r[0]: int(r[1]) for r in map(str.split, prior)}
    later = (ROOT/"middlebound/replay.log").read_text().splitlines()[2:-2]
    known.update({r[0]: int(r[3]) for r in map(str.split, later)})
    data = read()
    assert data.keys() == known.keys()
    print("history price floorA ceilA ppb minScore maxScore worstResidual")
    values = {}
    for name, cells in sorted(data.items()):
        if name == "zero_s0":
            assert not any(cells)
            price, lo, hi = 0, 0, 0
        else:
            rows = list(s.rows(name, offer, additional=improved.get(name)))
            assert len(rows) == 512
            price, lo, hi = map(sum, zip(*rows))
        assert price == known[name]
        lower, upper = extremes(cells)
        value = charge(price, lo, hi)
        assert (value >= R) == (price >= K)
        values[name] = value-lower
        print(name, price, lo, hi, value, lower, upper, values[name], flush=True)
    print("worst residual", max(values.values()), max(values, key=values.get))
    for gap in (0, 100000, 200000, 300000, 500000, 750000, 1000000, 1500000):
        print("gap", gap, "residual strictly below trial minus gap", sum(v < R-gap for v in values.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report(Path(sys.argv[1]).resolve())

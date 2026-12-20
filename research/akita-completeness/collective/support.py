"""Least affine upper prices on the discrete penalty grid at a fixed trial probability."""
from bisect import bisect_left
from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
EXACT = ROOT / "columnlaw/exact"
sys.path.insert(0, str(EXACT))
import charge as source
from price import LEVELS, N, TOP, UNIT, grid

TRIAL = F(3997, 10**6)
T = F(623, 625)
GAMMA = F(200, 199)
RATIO = GAMMA / TRIAL
KS = {4710: (2, 4, 6, 10, 16, 32), 7520: (2, 4, 8, 16), 0: (1,)}


def hull(points):
    out = []
    for x, y in points:
        while len(out) >= 2:
            a, b = out[-2]
            c, d = out[-1]
            if (y-d)*(c-a) < (d-b)*(x-c):
                break
            out.pop()
        out.append((x, y))
    return tuple(out)


@cache
def frontier(index, k, cap):
    penalty = grid(k, cap)
    data = list(zip(penalty, LEVELS[index:]))
    points = hull(data)
    assert points[0] == data[0] and points[-1] == data[-1]
    edge = 1
    for x, y in data:
        while x > points[edge][0]:
            edge += 1
        a, b = points[edge-1]
        c, d = points[edge]
        assert a <= x <= c and a < c and b <= d and (y-b)*(c-a) <= (d-b)*(x-a)
    for (a,b), (c,d), (e,f) in zip(points, points[1:], points[2:]):
        assert (d-b)*(e-c) >= (f-d)*(c-a)
    return points


def at(points, num, den):
    goal = -(-num//den)
    if goal >= points[-1][0]:
        return points[-1][1]
    hi = max(1, bisect_left(points, (goal,)))
    a, b = points[hi-1]
    c, d = points[hi]
    assert a*den <= num <= c*den
    value = b - (-(num-a*den)*(d-b)//((c-a)*den))
    assert (value-b)*(c-a)*den >= (num-a*den)*(d-b)
    return value


def quote(centre, width, variance, cap):
    assert min(width, variance) >= 0
    index = max(0, -(-centre//50))+1
    if 50*index >= TOP:
        return LEVELS[-1]
    return min(at(frontier(index, k, cap), RATIO.numerator*(UNIT*variance+k*width**4),
                  RATIO.denominator) for k in KS[cap])


def options(c, gamma, op, qx, additional=()):
    shift = op[0]-c["opening_c"] if op else 0
    old_n = 0 if op else c["opening_n"]
    low = [0]+c["low"]
    row = [0]+c["harm"]
    par_ok = c["parity"] >= 500
    wb = source.second_width(*c["second"])
    upper = -(-10004*(gamma+1)//10000)
    offers = [(0, (c["lm_var"], c["lm_fourth"]))]
    offers += [(s, source.mixed(low, qx, row, gamma, s))
               for s in sorted({gamma*f//8 for f in range(9)})]
    offers.extend(additional)
    for s, moments in offers:
        if moments is None:
            continue
        vz, qz = moments
        v = (source.up_sqrt(vz)+source.up_sqrt(c["high_var"]))**2
        u = source.root4(qz)+c["high_root"]
        m0 = min(source.up_sqrt(vz), low[4]+max(upper-s, s-gamma))
        fourth = source.with_point(u, v, m0, op, old_n)
        width = source.root4(fourth)+(19 if par_ok else 0)
        centre = c["u"]+shift+c["images"]-(224 if par_ok else 0)-s
        yield centre, width+wb, c["v"]-18903, 4710
        yield centre, width, c["v"], 7520
    _, vm, middle = c["raw_mid"]
    u = c["high_root"]+middle+source.root4(qx)
    v = (source.up_sqrt(c["high_var"])+source.up_sqrt(vm)+source.up_sqrt(low[3]))**2
    width = source.root4(source.with_point(u, v, low[4], op, old_n))
    yield c["joint_u"]+shift+c["images"], width, 0, 0


def rows(name, price=quote, *, additional=None):
    """Use optional column-indexed shifts and bounds on the raw second and fourth moments of X+A+s."""
    cols, ops, empty = source.inputs(None, name)
    def lookup(suffix):
        path = EXACT / suffix / (name+"."+suffix)
        lines = path.read_text().splitlines() if path.is_file() else ()
        return {int(s.split()[0]): s for s in lines}
    mod4, mod8 = lookup("mod4"), lookup("mod8")
    path = EXACT / "mod8" / (name+".cell")
    cell = {int(s.split()[0]): s for s in path.read_text().splitlines()} if path.is_file() else {}
    assert sorted(cell) == sorted(empty)
    for col in cols:
        j = col["j"]
        i = 171*j % 512
        par = [i]+col["par"]
        qx = source.low_fourth(par)
        if i in mod4:
            qx = min(qx, source.low_fourth_mod4(mod4[i], par))
        if i in mod8:
            qx = min(qx, source.low_fourth_mod8(mod8[i], par))
        if i in cell:
            qx = min(qx, source.low_fourth_zero_cell(cell[i]))
        gamma = source.GAMMA[name][171*(j-1) % 512]
        extra = additional.get(j, ()) if additional else ()
        offers = set(options(col, gamma, None, qx, extra))
        if j < 240:
            offers.update(options(col, gamma, ops[j], qx, extra))
        yield min(price(*offer) for offer in offers)


def report(names):
    assert TRIAL+T**4096 < F(1, 250)
    assert LEVELS == sorted(LEVELS) and LEVELS[-1] == N*UNIT
    passed = set()
    print("history, total price, ppb of unit per column, below threshold")
    for name in names:
        values = list(rows(name))
        assert len(values) == N
        total = sum(values)
        if name == "zero_s0":
            assert all(c["images"] == 0 for c in source.inputs(None, name)[0])
            assert LEVELS[0] == 0
            total = 0
        ok = total < T*N*UNIT
        if ok:
            passed.add(name)
        print(name, total, ceil(F(total, N)), int(ok), flush=True)
    print("tested", len(names), "matched including the zero root", len(passed),
          "misses", *sorted(set(names)-passed))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report(sys.argv[1:] or sorted(source.DIRS))

import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from direct_baseline import _middle, _read_prices, SCALE
from low_ceiling import _convex
from six.prices import _bound, _tails


def _solve(d, V, last=48):
    y, h, g = np.mgrid[0:129, 0:9, -22:43].reshape(3, -1)
    modes = [np.cos(np.pi*a*y/128) for a in range(1,49)]
    basis = [np.ones_like(g), g*g, g, -g,
             *np.diff(np.array([*modes[:4], np.zeros_like(y)]), axis=0),
             *(h >= k for k in range(1,9)), *(z*v for v in modes[4:last] for z in (1,-1))]
    matrix = np.asarray(basis).T
    price = _convex(_read_prices())[1]/SCALE
    base = d + 448*(22+g+h*h)
    cost = (price[base + 448*_middle(y)**2] + price[base + 448*_middle(-y)**2])/2
    objective = [1, 3.7, .0084, .0084, 0, 0, 0, 0, *map(float, _tails(V)),
                 *([.045, .045] + [.018]*86)[:2*(last-4)]]
    rows = list(np.argsort(-cost)[:3])
    for _ in range(100):
        result = linprog(objective, -matrix[rows], -cost[rows])
        assert result.success
        gap = cost - matrix @ result.x
        if gap.max() < 1e-7:
            p = np.rint(result.x*SCALE).astype(int).tolist()
            harmonics = [l-r for l,r in zip(p[16::2],p[17::2],strict=True)]
            return [p[1], p[2]-p[3], *p[4:16], *harmonics, *([0]*(48-last))]
        rows.extend(np.argpartition(-gap, 12)[:12])
    raise ArithmeticError((d,V))


if __name__ == "__main__":
    if sys.argv[1:] == ["compare"]:
        table = _convex(_read_prices())[1]
        for end in (4, 8, 16, 24, 32, 48):
            print(end, _bound(table,24000,31000,_solve(24000,31000,end)),flush=True)
        sys.exit()
    for d, V in [(24000,31000), (25000,31000), (24500,40000), (21000,106000)]:
        print(d, V, *_solve(d,V), flush=True)

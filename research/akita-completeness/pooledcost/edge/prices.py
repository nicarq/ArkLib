from os import environ
import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path

root = Path(environ["SRC"])
sys.path.insert(0, str(root / "fourword/residual"))
import certificate as c


def prices():
    guide, rates, _ = c.prices(Path(environ["TARIFF"]))
    rows = []
    for i in range(4):
        limit, q = list(c.ratios(i, guide, rates))[-1]
        assert limit == 14336
        v0 = 30 * c.MASS
        if i < 2:
            curve = []
            for v in range(1722):
                t = [(max(q[v + c.up(d, 50)] - v0, 0), n) for d, n in c.GRID]
                curve.append(
                    c.DENSITY * F(sum(y * n for y, n in t), c.UNIT * 16**4)
                    + c.TV * F(t[-1][0], c.UNIT)
                )
        else:
            curve = [F(max(q[v] - v0, 0), c.UNIT) for v in range(1722)]
        rows.append(curve)
    return [ceil(10**12 * max(z)) for z in zip(*rows)]


if __name__ == "__main__":
    Path("wide.txt").write_text("".join(str(v) + "\n" for v in prices()))

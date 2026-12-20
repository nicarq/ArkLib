import sys
from fractions import Fraction as F
from pathlib import Path

import factor

root = Path.cwd().parents[1]
sys.path.insert(0, str(root / "residualrank"))
import response

assert (factor.P, factor.C, factor.H) == (response.P, response.C, response.H)
assert factor.SQUARE == response.grid.SQUARE
assert factor.ERROR == response.grid.ERROR
weights = response.ref.weights()
assert len(weights) == 191 and sum(weights.values()) == 1
assert sum(g.kind == "residual" for g in weights) == 160
for i, (a, b, k, w) in enumerate(factor.bands):
    assert response.grid.polynomials(i) == (a, b, F(k, factor.den), 6980)
    assert w == min(
        wt for g, wt in weights.items() if g.kind == "residual" and (i,) in g.options
    )
    print("verified band", i, "weight floor", w)
print("all four polynomials, the charge parameters and all weight floors agree")

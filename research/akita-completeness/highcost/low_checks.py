import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "lowcost"))
from binary_low import loss
from singlelow import Q, bias, radical
from tailsingle import absolute, cost, reference

for h in [-1, 8]:
    for n, b in [(1, F(21, 10**8)), (2, F(12, 1000)), (4, F(26000))]:
        eps = radical(bias(h)) if h >= 0 else 0
        rho = radical(F(2**32, Q) ** 1024) if h < 0 else 1
        result = sum(
            x * (loss(v, k) + eps)
            for v, row in enumerate(absolute(n))
            for k, x in enumerate(row)
            if k and x
        )
        assert rho * result <= b
        print(
            "branch, order, moment, raw error upward at 1e-10, bound",
            h,
            n,
            reference()[n],
            ceil(rho * result * 10**10),
            b,
        )
    for t in [8000, 9000, 10000, 12000, 14000, 15000, 18000]:
        print("branch, clip, ppb for degree 5,8", h, t, cost(5, t, h), cost(8, t, h))

import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path.cwd().parents[1]))
from bounds import Q

from faces.price import base_costs
from frequencies import prices


def price():
    offers = []
    values = prices.levels()
    for part, w in prices.cost.ref.weights().items():
        if part.block != 29:
            continue
        assert part.kind == "residual" and part.options == ((0,),)
        offers.append((part.index, w * prices.bound(0, w, values)))
    assert sorted(i for i, _ in offers) == list(range(10))
    weight = sum(x for _, x in offers)
    transfer = F(251, 250)
    forward = transfer * 10 * 2**450 * 2 * F(1, 2**528)
    assert F(2**32, Q) ** 7674 < 2
    backward = transfer * weight * F(16, 2**128)
    total = forward + backward + F(1, 2**160)
    assert total < F(1, 2**54)
    assert ceil(weight) == 608910809276541719309
    print("weighted Fourier ceiling", ceil(weight))
    print("combined new fee below 2^-54, quadrillionth ceiling", ceil(total * 10**15))
    base, _ = base_costs()
    ceiling = ceil((base + F(139788128, 10**15) + total) * 10**9)
    print("including earlier comparisons in ppb", ceiling)
    assert ceiling == 3899826


if __name__ == "__main__":
    price()

from fractions import Fraction as F
from math import ceil

from allowance import norms
from expanded import width, worst
from groups import CELLS, SUM, physical
from hinge import earlier, ev
from pricing import allowance
from schedule import LIMIT, PPB, polynomials
from separation import survival


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    blocks = (*range(12), 14, 15, 29)
    k = SUM + worst({i: width(i) for i in range(5)}, blocks)
    assert physical(29) == (0,) * 10
    print("prior and new weight denominators", SUM, k)
    print(
        "u, a, price before 29 errors, bits, extra ppb, total image ppb, total fee ppb, joint ppb"
    )
    costs = []
    for u, a, p in polynomials():
        if u != 1 or a < F(3, 5):
            continue
        budget, _, _, _ = allowance(blocks, u, a, p)
        w = F(width(0), k)
        g, _, _, _, full = norms(0)
        d = 512 * CELLS[0]
        spectral = w * ev(p, g * 20 / (w * d)) + F(LIMIT, d) * full
        bits = next(s for s in range(100) if spectral <= 2**s)
        added = ceil(
            PPB
            * 10
            * earlier
            * (spectral * F(1, 2**90) + F(1, 2**20) + F(1, 2**190) + F(1, 2**120))
        )
        images = budget + added
        fees = 1060207 + images
        joint = ceil(PPB * survival(F(fees, PPB)))
        costs.append(joint)
        print(1000 * u, 1000 * a, budget, bits, added, images, fees, joint)
    assert min(costs) == 3386435
    print("best ceiling ppb", min(costs))


if __name__ == "__main__":
    main()

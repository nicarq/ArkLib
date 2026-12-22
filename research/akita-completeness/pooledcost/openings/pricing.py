from fractions import Fraction as F
from math import ceil

from allowance import cap, norms, price
from expanded import profile, width, worst
from groups import CELLS, SUM, physical
from hinge import earlier, ev
from schedule import LIMIT, PPB, polynomials
from separation import ceiling, survival


def allowance(blocks, u, a, p):
    cost, _, ratio = profile(blocks, u, a, p)
    k = SUM + worst({i: width(i) for i in range(5)}, blocks)
    assert physical(14) == physical(15) == (3,) * 10
    i = 3
    w = u * F(width(i), k)
    g, _, _, _, full = norms(i)
    d = 512 * CELLS[i]
    spectral = w * ev(p, g * 20 / (w * d)) + LIMIT * F(1, d) * full
    x = 10 * earlier * spectral * (F(1, 2**107) + F(1, 2**92)) + 10 * earlier * F(
        1, 2**680
    )
    assert x > 0
    bits = next(s for s in range(110) if spectral <= 2**s)
    return cost + ceil(PPB * x), bits, ceil(PPB * x), ratio


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    blocks = (*range(12), 14, 15)
    add = worst({i: width(i) for i in range(5)}, blocks)
    print("prior and new weight denominators", SUM, SUM + add)
    print(
        "u, a, price ppb, bits, extra ppb, ratio, allowance ppb, cap millionths, joint ppb at reference"
    )
    for u, a, p in polynomials():
        value, bits, x, t = allowance(blocks, u, a, p)
        f = F(1060207 + value, PPB)
        budget = ceiling(f)
        if budget >= 0:
            print(
                int(1000 * u),
                int(1000 * a),
                value,
                bits,
                x,
                t,
                budget,
                cap(u, a, budget),
                ceil(PPB * survival(f + price(u, a, 0))),
            )


if __name__ == "__main__":
    main()

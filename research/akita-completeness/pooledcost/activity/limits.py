import os
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path

from choices import DELTA, EXCEPTION, RESERVE, RETRY, B
from cutoffs import CUBICS, polynomial
from direct import charges, lines
from schedule import LIMIT, PPB

DATA = Path(os.environ["SRC"]) / "pooledcost" / "activity" / "cert"
LOSS = EXCEPTION + F(1, PPB)
ROOM = RESERVE - LOSS - RETRY * DELTA
MICRO = 10**6


def output(m):
    response = RETRY * m / ROOM
    root, q, a, i, k, h = max(
        ((q - response) / a, q, a, i, k, h) for q, a, i, k, h in lines()
    )
    ceiling = floor(root * MICRO)
    denominator = q - a * F(ceiling, MICRO)
    assert denominator > 0
    used = ceil((LOSS + RETRY * (DELTA + m / denominator)) * PPB)
    assert F(used, PPB) <= RESERVE
    return ceiling, used, i, k, h, root, q, a


def covered(p, t, slope, m, q, a, r):
    d = q - a * (B + t + r)
    assert d > 0 and 0 < a / d <= LIMIT
    rate = a / (slope * d)
    fee = F(charges(tuple(z * rate for z in p)), PPB)
    left = (ROOM - fee) * d - RETRY * m
    return ceil((LOSS + RETRY * (DELTA + m / d) + fee) * PPB), floor(left / a * PPB)


def main():
    p, slope = polynomial(next(row for row in CUBICS if row[0] == 180))
    t = F(18, 100) - 1 / slope
    price = F(charges(p), PPB)
    print(
        "profile, m and scaled X ppb, A* millionths, joint ppb, row, scales, R millionths, joint ppb, excess over .150 ppb"
    )
    for line in (DATA / "summary.log").read_text().splitlines():
        _, label, mean, x, *_ = line.split()
        m = F(int(mean), PPB)
        scaled = 1 + ceil((int(x) - 1) * F(655, 1000))
        hi, joint, i, k, h, root, q, a = output(m)
        cut = floor((root - B - t - price / (ROOM * slope)) * 1000) - 1
        bound, slack = covered(p, t, slope, m, q, a, F(cut, 1000))
        assert slack >= 0 and F(bound, PPB) <= RESERVE
        tail = -1
        if cut >= 150:
            _, tail = covered(p, t, slope, m, q, a, F(150, 1000))
            assert tail > 0
        print(label, mean, scaled, hi, joint, i, k, h, cut * 1000, bound, tail)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

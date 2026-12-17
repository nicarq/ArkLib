from collections import Counter
from fractions import Fraction as F
from math import ceil

from budget_check import (CUTOFF, IMAGE, IMAGE_CURVE, LINEAR, LOW_CURVE, LOW_FEE,
                          LOW_LIMIT, MASS, NOISE, Q, SCALE, SIZES, UNIT, columns,
                          floor_price, low_risk, per_trillion, prices, rank_risk,
                          square_cdf, tilted_fee)

POWER = 13
LIMIT = 500000000
BETA = 152
TILT = {(2, 0): 22, (2, 2): 12, (3, 0): 20, (3, 3): 10,
        (7, 0): 16, (7, 6): 8, (8, 0): 16, (8, 4): 10, (8, 8): 8,
        (10, 0): 16, (10, 2): 10, (10, 4): 10, (10, 8): 8, (10, 10): 8}


def parts():
    for b in range(30):
        offered = SIZES.get(b, 0)
        for known, n in ((True, offered), (False, 10-offered)):
            if n:
                cells = sum(j < 80 for j in columns(b))
                assert cells%8 == 0
                w = min(n, cells//8)
                r = TILT[n, w]
                yield b, known, n, w, r, tilted_fee(n, w, r, POWER)


def excess_cost(z, t):
    return z*(LINEAR[t]+IMAGE_CURVE[t]*z)


def local_loss(peak, bill, budget, r, denominator):
    if peak > CUTOFF:
        return F(1)
    excess = F(1, r)+F(bill-budget, 2*UNIT)
    return min(F(1), max(F(0), excess/denominator))


def certify():
    rows = list(parts())
    assert len(rows) == 44 and len(set(b for b, *_ in rows)) == 30
    assert max(Counter(j for b in range(30) for j in columns(b)).values()) == 5
    weights = sum(F(1, r) for _, _, _, _, r, _ in rows)
    fixed = [floor_price(t, 5, BETA, LIMIT) for t in (0, 1)]
    print("type, price, worst step, last energy")
    for t, x in enumerate(fixed):
        print(t, *x)
    base = 432*fixed[0][0]+80*fixed[1][0]
    factor = F(Q, Q-99*1280)
    one = 1-F(square_cdf(1)[IMAGE+CUTOFF], MASS)
    transfer = F(1009, 1000)
    scores = []
    print("part, groups, images, weight, fee, grid comparison per trillion")
    for known in (True, False):
        group = [(n, r, cap) for _, key, n, _, r, cap in rows if known == key]
        count = sum(n for n, _, _ in group)
        assert (len(group), count) == ((23, 126) if known else (21, 174))
        fraction = sum(F(1, r) for _, r, _ in group)/weights
        allowance = sum(cap for _, _, cap in group)
        loss = transfer*factor*(8*count*one+fraction/2**POWER)
        scores.append(loss)
        print("known" if known else "remaining", len(group), count, fraction, allowance, per_trillion(loss))
    k = F(21, 10)
    assert 5 <= 2*(1+k)
    joint = (1+k)*LIMIT/5+(1+1/k)*NOISE
    assert joint == 961000000
    total = base+LOW_FEE+BETA*joint+sum(row[-1] for row in rows)
    p = total/SCALE
    assert p == F(507404433455, SCALE) and base == 172644886112
    print("fixed, combined, one rejection ppm", base, total, ceil(p*10**6))
    low = sum(low_risk(LINEAR, LOW_CURVE, LOW_FEE, LOW_LIMIT))
    error = transfer*(low+rank_risk())+sum(prices())+scores[0]+p**4096
    print("known costs per trillion", per_trillion(error))
    print("remaining grid comparison times 64 plus known costs per trillion",
          per_trillion(error+64*scores[1]))
    assert error+F(52840, 10**12) < F(61, 10**6)
    assert F(61, 10**6)+64*scores[1]+F(5, 1000) < F(92, 10000)
    assert error+64*scores[1] < F(45, 10000)
    for _, _, n, _, r, cap in rows:
        assert local_loss(CUTOFF+1, 0, cap, r, weights) == 1
        assert local_loss(CUTOFF, 0, cap, r, weights) == 0
        assert local_loss(CUTOFF, cap, cap, r, weights) == F(1, r)/weights
        assert local_loss(CUTOFF, 8*n*excess_cost(CUTOFF, 1), cap, r, weights) == 1
    assert sum(local_loss(0, cap, cap, r, weights) for _, _, _, _, r, cap in rows) == 1
    print("size, type-one ceiling, twice tilt, fee")
    for (n, w), r in sorted(TILT.items()):
        print(n, w, r, tilted_fee(n, w, r, POWER))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    certify()

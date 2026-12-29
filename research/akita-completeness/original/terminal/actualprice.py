from fractions import Fraction as F
from functools import partial

import maskpower as m
from maskpower import P, rp
from onebody import prices, public, settings

assert __debug__
central = (
    (
        (96, 0, 0, 17),
        (95, 3, 1, 19),
        (85, 3, 2, 20),
        (80, 4, 2, 19),
        (76, 4, 3, 20),
        (71, 4, 3, 19),
        (67, 4, 3, 20),
        (63, 5, 3, 19),
        (59, 5, 3, 19),
        (55, 5, 3, 19),
        (47, 5, 4, 20),
        (40, 5, 6, 20),
    ),
    (
        (86, 0, 0, 20),
        (80, 1, 1, 19),
        (72, 3, 1, 20),
        (66, 3, 2, 19),
        (62, 4, 2, 19),
        (58, 4, 3, 20),
        (53, 4, 3, 19),
        (48, 4, 3, 19),
        (44, 5, 3, 19),
        (40, 5, 3, 19),
        (40, 5, 4, 22),
        (40, 5, 6, 30),
    ),
)
aux = (
    (93, 84, 79, 76, 71, 66, 63, 60, 55, 48, 40),
    (79, 71, 66, 61, 58, 53, 48, 45, 40, 40, 40),
)


def scheduled(r, i, h, steps, old):
    total = F(0)

    def cost(key, amount):
        assert isinstance(amount, F) and amount > 0
        steps.add((r, i, h, j))
        old.add((r, i, h, j0))
        print(key, r, i, h, x, y, j0, j, m.logv(amount), flush=True)
        return amount

    x = F(0)
    for index, (y, j0, a, d) in enumerate(rp.central_steps(r, h, i)):
        c = 17
        if not h and i == 8 and r < 2:
            j, a, d, c = central[r][index]
        else:
            j, a, d = m.plan(r, h, i, y, j0, a, d)
            j = min(j, 82 if i in (6, 7, 8) else 75)
            if i != 8 and y >= 26:
                j = min(j, 45)
            if not h and r == 1 and not x:
                j = min(j, 69 if i in (6, 7) else 61)
        assert x < y and (x or a == d == 0)
        m.prices = partial(
            prices, width=y - (x if x else -7), lam=rp.free[d][0], c=F(c, 10), f=0
        )
        total += cost("c", m.central(i, h, r, j0, j, x, y, a, d))
        x = y
    assert x == (20 if h else rp.end)
    x = 7
    for y, j0, a, d in rp.negative_steps(r, h, i):
        j = min(j0, 72 if i != 8 else 91 if x == 7 else 70 if x < 20 else 58)
        if i != 8 and x >= 20 and not h:
            j = min(j, 48)
        if i == 7 and not h and r < 2:
            j = min(j0, 83)
        assert x < y
        m.prices = partial(
            prices, width=F(y), lam=rp.free[d][0], c=F("1.2"), f=F("1.4")
        )
        total += cost("n", m.negative(i, h, r, j0, j, x, y, a, d))
        x = y
    assert x == (20 if h else 37)
    x = rp.start
    for index, (y, j0) in enumerate(rp.aux_steps(r, h, i)):
        y = min(y, rp.last)
        j = min(j0, 72 if i != 8 else 92)
        if x >= 20:
            j = min(j, 40)
        if i == 8 and not h and r < 2:
            j = aux[r][index]
        if i == 7 and not h and r < 2:
            j = ((82, 72, 63, 50, 51, 48, 40), (63, 55, 45, 40, 40, 40, 40))[r][index]
        assert x < y
        m.prices = partial(prices, width=y, lam=F("4.8"), c=F("1.8"), f=0)
        total += cost("a", m.aux(i, h, r, j0, j, x, y))
        x = y
    assert x == (20 if h else rp.last)
    return total


def check():
    out = m.review() + sum(F(1, 2**b) for b in (149, 175, 162))
    state = m.public, m.prices
    m.base.cache_clear()
    m.public = public
    steps = set()
    old = set()
    totals = []
    try:
        with settings():
            for r in range(3):
                sums = [
                    scheduled(r, i, h, steps, old)
                    for i in (8, 7, 10, 1, 5, 9, 2, 3, 4, 6)
                    for h in range(1 + (i <= 8))
                ]
                totals.append(sum(sums))
                print("profile", r, m.logv(totals[-1]), flush=True)
    finally:
        m.public, m.prices = state
        m.base.cache_clear()
    print("steps", len(steps), len(old))
    assert max(len(steps), len(old)) <= 256
    for value, goal, bits in (
        (totals[0], F("90.88"), 130),
        (totals[1], F("75.60"), 108),
    ):
        total = (value + totals[2]) * P.upper(F(".001")) + out
        print(float(goal), float(total * P.upper(goal)), float(2 * total * 2**bits))
        assert (
            isinstance(total, F)
            and total * P.upper(goal) < 1
            and 2 * total * 2**bits < 1
        )


if __name__ == "__main__":
    check()

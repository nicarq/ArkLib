from fractions import Fraction as F
from itertools import product

from budget_check import (CUTOFF, IMAGE, MASS, LOW_CURVE, LOW_FEE, LOW_LIMIT, LINEAR,
                          Q, SCALE, SIZES, UNIT, columns, low_risk, per_trillion,
                          prices, rank_risk, square_cdf, tilted_fee)
from charges import rank_loss
from marginals import TILT, POWER, BETA, LIMIT, floor_price

SPLIT = {0, 1, 2, 3, 4, 5, 10, 11, 14}
OPEN = {6, 7, 8, 9, 15, 29}
RATES = {**TILT, (1, 0): 26, (1, 1): 12, (9, 0): 16, (9, 4): 10,
         (9, 6): 8, (9, 8): 8, (10, 6): 8}


def groups(mode):
    for b in range(30):
        if b in SPLIT and mode != "tail":
            sizes = [1, 9] if mode == "two" else [9]
        else:
            sizes = [10]
        for n in sizes:
            w = min(n, sum(j < 80 for j in columns(b))//8)
            r = RATES[n, w]
            yield b, n, w, r, tilted_fee(n, w, r, POWER)


def support_check():
    assert OPEN.isdisjoint(SPLIT)
    assert set(SIZES) | {14} == set(range(30))-OPEN
    assert set(SIZES)-SPLIT == {12, 13, *range(16, 29)}
    for occupied in range(1, 1 << 10):
        used = {a for a in range(10) if occupied & (1 << a)}
        singled = {min(used)}
        assert singled & used
        assert bool(used-singled) == (len(used) >= 2)
    vectors = list(product(range(3), repeat=2))
    pairs = 0
    for x, y in product(vectors, repeat=2):
        if x == (0, 0) or y == (0, 0):
            continue
        if (x[0]*y[1]-x[1]*y[0])%3 == 0:
            assert [v == 0 for v in x] == [v == 0 for v in y]
            pairs += 1
    assert pairs == 16
    print("1,023 band supports and 16 rank-one pairs over the three-element field")


def certify():
    support_check()
    base = sum(n*floor_price(t, 5, BETA, LIMIT)[0] for t, n in enumerate((432, 80)))
    transfer = F(1009, 1000)
    low = sum(low_risk(LINEAR, LOW_CURVE, LOW_FEE, LOW_LIMIT))
    one = 1-F(square_cdf(1)[IMAGE+CUTOFF], MASS)
    density = F(Q, Q-99*1280)
    rank = rank_risk()+6*rank_loss()
    assert transfer*rank < F(1, 2**90)
    print("mode, groups, covered, retained, open, fee, combined, joint error per trillion")
    for mode in ("tail", "two", "one"):
        terms = list(groups(mode))
        weights = sum(F(1, r) for _, _, _, r, _ in terms)
        share = sum(F(1, r) for b, _, _, r, _ in terms if b not in OPEN)/weights
        covered = sum(n for b, n, *_ in terms if b not in OPEN)
        retained = 9 if mode == "one" else 0
        assert covered+retained == 240
        assert sum(n for b, n, *_ in terms if b in OPEN) == 60
        fees = sum(v for *_, v in terms)
        assert fees <= 146687547343
        total = base+LOW_FEE+BETA*961000000+fees
        loss = density*(8*covered*one+share/2**POWER)
        risk = transfer*(low+rank+loss)+sum(prices())+F(total, SCALE)**4096
        assert risk < F(110, 10**6)
        print(mode, len(terms), covered, retained, 60, fees, total, per_trillion(risk))
    print("size, type-one ceiling, twice tilt, additional fee schedule")
    for (n, w), r in sorted(RATES.items()):
        if (n, w) not in TILT:
            print(n, w, r, tilted_fee(n, w, r, POWER))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    certify()

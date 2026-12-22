from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from math import ceil

from allowance import fees
from assignment import reduction
from capacities import margin
from choices import DELTA, EXCEPTION, RETRY, B
from coefficients import PALETTE
from edge_shift import strengthened
from expanded import extra, rows, width, worst
from groups import SUM, physical
from halves import error, labels, reserve_by_class
from hinge import earlier
from schedule import PPB, hinges, interval
from separation import response
from weights import LOSS, apply, integrate_response
from widths import INCREMENTS, RESERVE, special


@cache
def splits():
    counts = [[] for _ in range(12)]
    for block in range(12):
        for delta in range(9):
            needed = 0
            for index in range(1, 11):
                is_half = (
                    max(
                        test(block, delta, True, 14, index)[0]
                        for test in (margin, strengthened)
                    )
                    <= 0
                )
                special_price = block == 6 and delta == 8 and index <= 2
                assert (
                    strengthened(
                        block, delta, False, 85 if special_price else 143, index
                    )[0]
                    > 0
                )
                needed += int(is_half or special_price)
            counts[block].append(min(rows(block), needed))
        assert counts[block] == sorted(counts[block])
        print("counts", block, *counts[block])
    return counts


@cache
def configurations(cap):
    counts = splits()
    sets = [labels(k) for k in range(12)]
    hist = Counter(tuple(k for k, s in enumerate(sets) if j in s) for j in range(1024))
    pairs = {tuple(sorted([k, (k + 1) % 12])) for k in range(12)}
    assert set(hist) == pairs | {(j,) for j in range(12)}
    vectors = set()
    for edges in combinations_with_replacement(range(12), cap):
        t = Counter(edges)
        vectors.add(tuple(counts[j][t[j] + t[(j - 1) % 12]] for j in range(12)))
    print(
        "cap, profiles, largest number of split images",
        cap,
        len(vectors),
        max(map(sum, vectors)),
    )
    return vectors


@cache
def scaled(l):
    data = integrate_response((0, 0))
    return ceil(PPB * (LOSS + apply(data, lambda x: response(l * x))))


def charge(cap, a, l, p):
    assert (a * 1000, l * 1000) in PALETTE and cap in (7, 8)
    assert min(p) >= 0 and 0 < a <= 1 and B <= F(3, 5) and p[4] == p[5] == 0
    assert 20 * p[6] * (4 * p[2]) ** 3 >= p[3] * (9 * p[3]) ** 3 and p[6] > 0
    assert min(interval(p, a * s / 20, t + s * a * F(3, 5)) for s, t in hinges()) >= 0
    blocks = (*range(12), 14, 15, 29)
    assert SUM + worst({i: width(i) for i in range(5)}, blocks) == 779460356
    m = 2 if cap == 8 else 0
    profiles = configurations(cap)
    k = 779460356 + reserve_by_class(profiles, INCREMENTS) + m * RESERVE
    first = fees(F(SUM, k), p)
    prior = sum(first[:5])
    weights = [F(width(i), k) for i in range(5)]
    unit = [extra(i, weights[i], p) for i in range(5)]
    assert min(unit) >= 0
    base = F(k - SUM, k) * p[0] + worst(unit, blocks)
    split = [weights[i] + F(INCREMENTS[i], k) for i in range(5)]
    rise = [max(0, reduction(i, split[i], p) - unit[i]) for i in range(5)]
    ordinary = reserve_by_class(profiles, rise)
    assert set(physical(6)) == {1, 2, 3}
    increment = 0
    if m:
        increment = m * max(
            0,
            *(
                special(i, split[i] + F(RESERVE, k), p) - unit[i] - rise[i]
                for i in (1, 2, 3)
            ),
        )
    low = 72 * max(error(i, weights[i], 143, 14, p) for i in range(5))
    assert physical(14) == physical(15) == (3,) * 10 and physical(29) == (0,) * 10
    late = 10 * sum(
        error(i, weights[i], b, b, p) for i, b in [(3, 96), (3, 100), (0, 95)]
    )
    loss = earlier * (F(50, 2**160) + 10 * (F(1, 2**34) + F(2, 2**41) + F(1, 2**120)))
    charges = [prior, base, ordinary, increment, low, late, loss]
    total = ceil(PPB * sum(charges))
    x = scaled(l)
    joint = ceil(PPB * (EXCEPTION + RETRY * (DELTA + F(x + total, PPB))))
    print(
        "payment",
        cap,
        int(1000 * a),
        int(1000 * l),
        k,
        *(ceil(PPB * z) for z in charges),
        total,
        x,
        joint,
        flush=True,
    )
    assert joint <= {7: 882338, 8: 904799}[cap]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = tuple(
        F(i, 10**15)
        for i in (116243088259, 104826120066, 20953746057, 0, 0, 0, 228456397)
    )
    for cap in (7, 8):
        charge(cap, F(795, 1000), F(655, 1000), p)

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil

from allowance import fees
from choices import DELTA, EXCEPTION, RETRY
from expanded import extra, rows, width, worst
from group_ranks import comparison
from groups import SUM, physical
from halves import error, labels
from hinge import earlier
from payments import envelopes, split_price
from schedule import PPB
from tariff import scaled
from widths import INCREMENTS


def peak(table):
    size = len(table)
    cap = len(table[0]) - 1

    @cache
    def walk(first, prior, index, left):
        if index == size - 1:
            return table[index][prior + left] + table[0][first + left]
        return max(
            table[index][prior + t] + walk(first, t, index + 1, left - t)
            for t in range(left + 1)
        )

    return max(walk(t, t, 1, cap - t) for t in range(cap + 1))


def test_cycle():
    bags = [labels(i) for i in range(12)]
    hist = {tuple(j for j, s in enumerate(bags) if i in s) for i in range(1024)}
    assert hist == {(i,) for i in range(12)} | {
        tuple(sorted((i, (i + 1) % 12))) for i in range(12)
    }
    for n in range(3, 7):
        for d in range(5):
            table = [[((i + 5) * k) % 11 for k in range(d + 1)] for i in range(n)]
            assert peak(table) == max(
                sum(t[a[i - 1] + a[i]] for i, t in enumerate(table))
                for a in product(range(d + 1), repeat=n)
                if sum(a) == d
            )


@cache
def profile(block, delta):
    both = [comparison(block, delta, i, False) for i in range(1, 11)]
    one = [comparison(block, delta, i, True) for i in range(1, 11)]
    assert both == sorted(both) and one == sorted(one)
    count = sum(x < 143 or y < 14 for x, y in zip(both, one, strict=True))
    bound = min(rows(block), count)
    return (bound, tuple(min(85, x) for x in both[:bound] if x < 143))


def maximum(cap, ordinary, special):
    table = []
    for b in range(12):
        values = sorted((ordinary[i] for i in physical(b)), reverse=True)
        costs = []
        for d in range(cap + 1):
            count, bits = profile(b, d)
            val = sum(values[:count]) + sum(special(b, x) for x in bits)
            costs.append(max(val, costs[-1] if costs else 0))
        table.append(costs)
    return peak(table)


def payment(cap, top, medium, standard):
    ell, p, q = envelopes(0)
    assert top >= medium >= standard > 0

    def supplement(b, z):
        assert z >= 53
        return (top if z < 64 else medium if z < 80 else standard) * 10**6

    blocks = (*range(12), 14, 15, 29)
    assert SUM + worst({i: width(i) for i in range(5)}, blocks) == 779460356
    k = 779460356 + maximum(cap, INCREMENTS, supplement)
    prior = sum(fees(F(SUM, k), p)[:5])
    weights = [F(width(i), k) for i in range(5)]
    unit = [extra(i, weights[i], p) for i in range(5)]
    assert min(unit) >= 0
    base = F(k - SUM, k) * p[0] + worst(unit, blocks)
    split = [weights[i] + F(INCREMENTS[i], k) for i in range(5)]
    rise = [max(0, split_price(i, split[i], 143, p) - unit[i]) for i in range(5)]

    @cache
    def increment(b, z):
        def price(i):
            w = split[i] + F(supplement(b, z), k)
            return min(split_price(i, w, z, r) for r in (p, q))

        return max(0, *(price(i) - unit[i] - rise[i] for i in set(physical(b))))

    upgrades = maximum(cap, rise, increment)
    early = 72 * max(error(i, weights[i], 143, 14, p) for i in range(5))
    late = 10 * sum(
        error(i, weights[i], b, b, p) for i, b in [(3, 96), (3, 107), (0, 95)]
    )
    assert 9 <= cap <= 15
    point = 34 if cap <= 12 else 29
    loss = earlier * (
        F(50, 2**80) + 10 * (F(1, 2**40) + F(1, 2**point) + F(1, 2**41) + F(1, 2**120))
    )
    charges = [prior, base, upgrades, early, late, loss]
    total = ceil(PPB * sum(charges))
    x = scaled(ell)
    joint = ceil(PPB * (EXCEPTION + RETRY * (DELTA + F(x + total, PPB))))
    print(
        "costs in ppb",
        cap,
        k,
        *(ceil(PPB * z) for z in charges),
        total,
        x,
        joint,
        flush=True,
    )
    return joint


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    test_cycle()
    for i in range(12):
        print(
            "block, splits by deficit through fifteen",
            i,
            *(profile(i, d)[0] for d in range(16)),
        )
    for cap, bound in enumerate(
        (872356, 882998, 892442, 903960, 918079, 936767, 977248), 9
    ):
        assert payment(cap, 40, 20, 10) <= bound

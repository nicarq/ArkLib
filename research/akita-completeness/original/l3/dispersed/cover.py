from collections import defaultdict
from fractions import Fraction as F
from functools import reduce
from math import ceil, comb, floor
from operator import mul

from layout import ALIGNED, ISOL, LAST, LATE, NEAR, C, domain, no_top, pos, windows


def prod(xs):
    return reduce(mul, xs, F(1))


def block_failure(b, l, h, p):
    starts = [
        j for j in range(257 - l) if 3 * j >= 64 * b and 3 * (j + l - 1) < 64 * (b + 1)
    ]
    sets = windows(b, l)
    span = 12 - l
    indices = range(min(starts) - span + 1, max(starts) + 1)
    units = {
        j: {i for i in domain if pos(i)[1] == j and pos(i)[0] < 109} for j in indices
    }
    assert all(len(a) == 4 for a in units.values())
    assert all(
        set.union(*(units[j - x] for x in range(span))) == set(a)
        for j, a in zip(starts, sets)
    )
    N = p.denominator
    weights = [
        comb(4, x) * p.numerator**x * (N - p.numerator) ** (4 - x) for x in range(5)
    ]
    histories = {(): 1}
    for j in indices:
        following = defaultdict(int)
        for state, count in histories.items():
            for x, m in enumerate(weights):
                if j not in starts or sum(state) + x < h:
                    following[(state + (x,))[-(span - 1) :]] += count * m
        histories = following
    return F(sum(histories.values()), N ** (4 * len(indices)))


def heights(p, h):
    return sum(comb(44, x) * p**x * (1 - p) ** (44 - x) for x in range(h))


def coverage(p, h, win):
    q = 1 - p
    requirements = C + no_top + NEAR + LATE + ALIGNED
    good = prod(1 - q ** len(a) for a in requirements)
    vals = [q ** len(a) for a in LAST]
    assert len(set.union(*LAST)) == sum(map(len, LAST))
    good *= prod(1 - x for x in vals) * (1 + sum(x / (1 - x) for x in vals))
    good *= (1 - heights(p, h)) ** 256
    for b in range(6, 10):
        good *= 1 - block_failure(b, 7, win, p)
        good *= 1 - block_failure(b, 10 if b == 6 else 9, 4, p)
    loss = F()
    for row in ISOL:
        assert len({i for a in row for pair in a for i in pair}) == 2 * sum(
            map(len, row)
        )
        failures = [(1 - p * q) ** len(a) for a in row]
        loss += prod(failures) * (1 + sum((1 - x) / x for x in failures))
    return good, loss


if __name__ == "__main__":
    for p in [F(1, 2), F(3, 5), F(2, 3), F(3, 4), F(4, 5)]:
        for h, win in ((10, 10), (8, 9)):
            success, loss = coverage(p, h, win)
            print(
                p,
                h,
                win,
                floor(10**9 * success),
                ceil(10**9 * loss),
                floor(10**9 * (success - loss)),
            )

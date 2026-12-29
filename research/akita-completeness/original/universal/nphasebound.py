import sys
from fractions import Fraction as Q

from ngradetail import D, bits, cprice
from phasetable import run, schedule

assert __debug__
costs = {
    12: (12000, 13876),
    26: (11600, 13861),
    35: (11600, 13196),
    45: (11600, 12258),
    55: (11600, 11055),
    70: (11600, 9286),
    80: (11600, 8146),
    90: (11600, 7082),
    100: (11600, 6134),
    110: (11600, 5156),
    120: (11600, 4412),
    140: (11600, 3249),
    150: (12000, 2405),
}


def main():
    assert 15**100 < 2**391
    assert 2 * 9931**100 > 10000**100
    assert list(costs) == list(schedule)
    t = 1 - Q(17, 100) - 2 * Q(65, 900)
    q = Q(0)
    previous = 0
    for grade, (ceiling, minimum) in costs.items():
        cases = [(23, 10), (29, 5)] if previous else [(29, 1)]
        mass = sum(
            D(c) * cprice(k, previous, c)[11500] / 2 ** (192 + previous)
            for k, c in cases
        )
        j = bits(mass)
        scaled = int(minimum - t * j + (1 - t) * max(0, 100 * previous - 391))
        n, b = divmod(scaled, 100)
        assert n > 139
        increment = 5 * Q(9931, 10000) ** b / 2 ** (n - 139)
        q += increment
        print(grade, ceiling, j, scaled, float(increment), flush=True)
        previous = grade
    assert q < Q(117, 1000)
    total = Q(595, 1000) + q + Q(3, 512) + Q(2, 2**19)
    print("fraction", float(total), flush=True)
    assert total < Q(718, 1000)


def entry(grade):
    a, h, c, _ = schedule[grade]
    n, lower = costs[grade]
    assert run(grade, n, a, h, c) >= Q(lower, 100)


if __name__ == "__main__":
    if sys.argv[1:]:
        for grade in sys.argv[1:]:
            entry(int(grade))
    else:
        main()
        for grade in costs:
            entry(grade)

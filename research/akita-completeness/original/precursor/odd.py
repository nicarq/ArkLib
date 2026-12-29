"""Price the odd response columns using a lower tail on the other four-row groups."""

from fractions import Fraction as F
from math import comb

from shell import N, P, columns, exp_up, known, tangent

assert __debug__
INPUT = 776026197
OPTIONS = [
    (50000, [(18330, 50007), (20095, 61914)], 9),
    (100000, [(16561, 39709), (18330, 49774)], 90),
    (150000, [(15085, 32372), (16856, 40710)], 575),
    (290000, [(12422, 21049), (13902, 26126)], 22000),
]


def sharp(a, n, cap):
    b = F(a, 2048)
    d = 224 * n
    return cap > b + d and (cap - b - d) ** 2 > 4 * b * d


def check():
    tops = {(565 + 6 * i) % 128 for i in range(56)}
    assert not tops.intersection(range(5, 48, 6))
    assert tops.union(range(5, 48, 6)) == set(range(1, 128, 2))
    assert sharp(INPUT, 64, 541000)
    s = F(2, 10**6)
    d = 7936
    L = F(341, 4) * 3 * 2 * 170
    assert s * 2 * (L + d) < 1
    assert (
        F(2**32, 2**32 - 99) ** (96 * 128 + 768) * (1 + F(1, 4 * 32**3)) ** 128 * 40
        < 41
    )
    for n, minimum, cap in ((1, 220000000, 290000), (2, 210000000, 300000)):
        trace = F(341, 4) * (573 - 12 * n) * 6944
        assert 31 * 224 == 6944 and 31 * 4 * 64 == d
        h = s * (trace - minimum) - s * s * trace * L / (1 - 2 * s * d)
        assert exp_up(96 - h) * 2 * 41 * comb(64, n) < P
        assert sharp(INPUT - minimum, n, cap)


def main():
    check()
    for e, parameters, cap in OPTIONS:
        for l, (loss, s) in enumerate(parameters, 1):
            term = (
                columns(loss, 60)[l] * known(loss, 896) * known(loss, 229376) ** (2 - l)
            )
            term *= tangent(loss, s) ** 4 * F(exp_up(F(e * s, N)), P)
            print(e, l, float(term * 10**8), cap, flush=True)
            assert term * 10**8 <= cap
    assert sum(k * c for k, (_, _, c) in zip((64, 10, 5, 1), OPTIONS)) < 27000


if __name__ == "__main__":
    main()

from fractions import Fraction as F
from math import ceil, log

import coverage
import linear4
import phasegrid as pg

from terminal import Q, explow

assert __debug__


def costs(same=1):
    pg.check()
    coverage.checks()
    assert (1 + F(".246") / 3) ** 32 <= (1 + F(".257") / 3) ** 31
    external = F("1.004") * F("1.05") * F("1.01") * F("1.000000005")
    assert external * Q < explow(F("1.708") - F("1.641") - F(".003"))
    old = pg.b
    try:
        pg.b = F(31, 128)
        logs = {base: [0] * 14 for base in (168, 336)}
        for n in range(3, 14):
            for base, entries in logs.items():
                price = max(pg.price(n, 40, N, same) for N in (base, base * 22 // 21))
                k = ceil(1000 * log(float(price)))
                assert Q * price < explow(F(k, 1000))
                entries[n] = k
            print(n, logs[336][n], logs[168][n])
    finally:
        pg.b = old
    for strong in [False, True]:
        for split in [False, True]:
            ns = [
                sum((64 * r + j) % 3 == 0 for r in range(12) if strong or r != 6)
                + int(j < 12)
                + sum(not 60 <= coverage.cells(r, j)[0] < 65 for r in range(16, 24))
                for j in range(64)
            ]
            cost = F(1708, 1000) + F(
                sum(
                    logs[168 if split and (j < 4 or j >= 60) else 336][n]
                    for j, n in enumerate(ns)
                ),
                64000,
            )
            print(strong, split, float(cost), float(F("6.5") - cost))
    total = linear4.exp(-99) * (1 + F("1.01") ** 2 * linear4.exp(F("6.5")) + 268)
    total += linear4.exp(-94) + F(1, 2**145) + F(1, 2**167)
    assert total < 1 / linear4.exp(92)


if __name__ == "__main__":
    costs()

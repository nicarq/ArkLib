import json
import sys
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

from setscharge import MAX_PLANE, UNIT, price_table, price_tile
from sixlimits import groups
from threeactive import C, o
from weightedlow import check as low_cost

assert __debug__

FEE = 3 * UNIT // 5


def full(_, j):
    return o.U[min(j, len(o.U) - 1)]


def discount(k, j):
    return max(C[min(j, len(C) - 1)], full(k, j) - FEE)


def chosen(tile):
    return next(i for i in range(160, 230) if (i + 30) % 64 == tile)


@cache
def costs(weight, covered):
    return price_table(discount if covered else full, 0, 4, 2, Q(weight, UNIT), 4816)


def base(e, op, hs):
    total = 28 * FEE
    for z in range(64):
        image = range((z - 30) % 64, 300, 64)
        uncovered = MAX_PLANE * (z < 30 and z not in op)
        b = [
            224 * (80 <= j < 272)
            + uncovered
            + sum(e[3312 + 8 * i + j % 8] for i in image)
            for j in range(8 * z, 8 * z + 8)
        ]
        covered = any(e[3312 + 8 * chosen(z) + j] for j in range(8))
        caps = [(x + 49 * i.bit_count()) // 50 for i, x in enumerate(hs[z])]
        total += price_tile(b, op.get(z), caps, costs(60 if z < 30 else 25, covered))
    return Q(total, 512 * UNIT)


def verify():
    groups()
    for z in range(64):
        i = chosen(z)
        assert 16 <= i // 10 <= 22 and (30 + i) % 64 == z
    for j in range(len(C)):
        assert discount(0, j) >= C[j] and discount(0, j) + FEE >= full(0, j)
    for counts, bits, low, rms in [
        (None, 146, 308685, 1092),
        ((7, 5), 146, 326609, 1013),
        (None, 142, 291625, 1168),
    ]:
        actual, _ = low_cost(bits, counts)
        d = Q(low, 10**6)
        assert actual <= d
        m = Q(21200 * rms**2, 512 * UNIT)
        gap = Q(605, 1000) - d - m
        assert gap > 0 and gap**2 >= 4 * d * m
        assert Q(9 * 1001, 1000 * 2 ** (bits - 136)) + Q(60, 2**22) + Q(
            1, 2 ** (40000 - 136)
        ) < Q(9 if bits == 146 else 141, 1000)
    assert 370 + 605 == 975
    assert 755 + 400 + 900 + 97100 <= 99200
    assert 755 + 400 + 14100 + 83900 <= 99200


def replay(path):
    b = m = n = 0
    for row in path.read_text().splitlines():
        _, e, op, _, hs = json.loads(row)
        b = max(b, base(e, {int(k): v for k, v in op.items()}, hs))
        y = [sum(e[j] for j in range(i, 3072, 512) if j % 3 == 1) for i in range(512)]
        m = max(
            m,
            sum(
                (60 if j < 240 else 25) * max(0, v - 9632) ** 2 for j, v in enumerate(y)
            ),
        )
        n += 1
    print(n, float(b), (m / 21200) ** 0.5)
    assert b <= Q(370, 1000) and m <= 21200 * 1013**2


if __name__ == "__main__":
    verify()
    if len(sys.argv) > 1:
        replay(Path(sys.argv[1]))

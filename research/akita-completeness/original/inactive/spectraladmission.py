import sys
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "universal"))

import admission as bound
import cellcaps
from orderprice import U
from threeactive import C

assert __debug__
TARGET = 1152
EX = 10416
EZ = 15111
DUMMY = 4500
DELTA = Q(1, 20000)
DENSITY = Q(10001, 10000)


def grid():
    w = bound.counts(1, bound.PX + 1)
    assert sum(i * n for i, n in enumerate(w)) >= DUMMY * sum(w)
    p = Q(sum(w), 2**512)
    assert p**80 >= Q(999998, 10**6)
    assert (TARGET * DENSITY * Q(10**6, 999998)) ** bound.K <= 2**EX
    assert (TARGET * 24 * DENSITY) ** bound.K <= 2**EZ
    assert bound.FIELD**1280 <= DENSITY
    assert DUMMY % 50 == 0
    lim = (8 * cellcaps.M + 224 + 49) // 50
    diff = max(U[i] - C[i + DUMMY // 50] for i in range(lim + 1))
    assert diff == 49064 and diff <= 10**9 * DELTA


def readings():
    for g in combinations(range(1013, 1024), 2):
        cells = cellcaps.profile(g, TARGET)
        for h in range(10):
            for i, fees in enumerate(bound.fixed_lists(g, h)):
                rows = tuple(sorted((b, tuple(sorted(v))) for b, v in fees.items()))
                desc, blocks, openings = bound.layout(rows, h)
                assert sum(map(len, blocks)) <= 800
                assert max(map(len, blocks)) <= 80
                assert len(rows) <= 10
                inputs = []
                for j, (base, paid, op) in enumerate(desc):
                    if paid:
                        assert base + op * cellcaps.M <= 2 * cellcaps.M + 224
                    inputs.append(
                        (cells[j], cells[j - 1], cells[j - 2], base, paid, op)
                    )
                yield (g, h, i), inputs, blocks, openings


def tabulate():
    keys = set()
    for _, cols, _, _ in readings():
        keys.update(cols)
    result = {}
    for use_spectrum, table in ((False, U), (True, C)):
        column = bound.column_table(table)
        for x in keys:
            if bool(x[4]) == use_spectrum:
                result[x] = column(*x)
    assert set(result) == keys
    return result


def verify():
    grid()
    prices = tabulate()
    results = []
    for key, cols, images, opens in readings():
        entries = [prices[x] for x in cols]
        bill = sum(x[0] for x in entries)
        bill += sum(bound.block(entries, group, 1, EX) for group in images)
        bill += sum(bound.block(entries, group, 2, EZ) for group in opens)
        results.append((bill, key))
    assert len(results) == 2225
    raw, key = max(results)
    assert (raw, key) == (24729657236749, ((1016, 1022), 0, 1))
    price = Q(raw, bound.UNIT * 512) + DELTA
    assert price < Q(39, 40)
    mass = 256 * (bound.exclusions() + DENSITY * 800 / 2**34 + Q(1, TARGET))
    assert mass < Q(287, 1000)
    assert Q(1, 128) < mass
    raw_slots = 2 * 11 * 2048
    lift = bound.FIELD**2048
    one = lift * Q(comb(31, 27), 8**27)
    saving = raw_slots * (Q(1, 2**30) - one)
    assert mass / 256 - Q(1, TARGET) - saving < Q(21, 100000)
    assert mass - 256 * saving < Q(275517, 10**6) < Q(276, 1000)
    print(len(results), key, raw, float(price))
    print(
        "no early source",
        float(mass),
        "raw slot refinement",
        float(mass - 256 * saving),
    )


if __name__ == "__main__":
    verify()

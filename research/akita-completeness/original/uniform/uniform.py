import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("enable assertions")
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import json
from fractions import Fraction as Q
from itertools import pairwise
from math import comb

import tilted as t
from finalcheck import check


def bernstein(poly, l, r):
    v = [poly[-1]]
    for k, x in enumerate(reversed(poly[:-1]), 1):
        c = x * 10000**k
        v = [
            l * z + r * y + c * comb(k, i)
            for i, (z, y) in enumerate(zip(v + [0], [0] + v))
        ]
    return v


def run():
    nodes = (
        2,
        13,
        31,
        58,
        93,
        136,
        187,
        247,
        314,
        389,
        471,
        561,
        659,
        764,
        876,
        996,
        1122,
        1254,
        1393,
        1539,
        1847,
        2010,
        2178,
        2350,
        2528,
        2710,
        2896,
        3086,
        3279,
        3475,
        3675,
        3876,
        4080,
        4285,
        4492,
        4699,
        4907,
        5115,
        5323,
        5529,
        5735,
        5939,
        6141,
        6341,
        6537,
        6730,
        6920,
        7105,
        7286,
        7462,
        7632,
        7797,
        7955,
        8107,
        8253,
        8391,
        8523,
        8647,
        8763,
        8872,
        8973,
        9068,
    )
    poly, den = json.loads(Path(__file__).with_name("round.json").read_text())
    assert len(poly) == 125 and den == 2**1320 and all(type(x) == int for x in poly)
    cut = 1689999
    assert Q(cut, 10000) < (13 - Q(351, 2**48)) ** 2
    ends = sorted([0, cut, 9610000] + [n * 1000 for n in nodes])
    assert ends[0] == 0 and ends[-1] == 9610000
    for l, r in pairwise(ends):
        target = poly[:]
        if l >= cut:
            target[0] -= den
        assert min(bernstein(target, l, r)) >= 0
    t.progress("majorant checked")
    F = t.radial(124)
    assert F[31][0] == comb(128, 31)
    alpha = 1 - Q(64 * sum(a * b for a, b in zip(poly, F[31])), den * comb(128, 31))
    assert alpha >= Q(".7115")
    t.progress("alpha", float(alpha))
    for test, value in (([1], 1), ([0, 1], 31)):
        block, scale = t.gram(test, 1, F)
        assert all(
            x == value * scale * (i == j)
            for i, row in enumerate(block)
            for j, x in enumerate(row)
        )
    G, s = t.gram(poly, den, F)
    B = max(Q(64 * sum(map(abs, row)), s) for row in G)
    print("max row sum", float(B))
    assert B <= Q(".372")
    check(".7115", ".372", "16.5")


if __name__ == "__main__":
    run()

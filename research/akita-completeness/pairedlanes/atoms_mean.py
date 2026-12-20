from fractions import Fraction as F
from itertools import combinations
from math import ceil, comb
from os import environ
from pathlib import Path
from sys import path

HERE = Path(__file__).resolve().parent
SRC = Path(environ.get("SRC", HERE.parent)).resolve()
ONE = Path(environ.get("ONE", SRC / "oneextension")).resolve()
path[:0] = [str(ONE), str(SRC / "fewlanes")]

from incidence_one import CENTER, atoms, binomial_tail, maps, rank
from spectrum_one import Q, ceiling, lower

CAPS = (6100, 469000)
SMALL = F(27, 1000)
EXCEPTION = F(2, 1000)


def geometry():
    atoms()
    for order, k in enumerate((78, *CAPS), 1):
        finite = (CENTER / 2) ** order + binomial_tail(175, order)
        assert k * finite < 1
        assert k**2 * CENTER ** (2 * order) < 65 - order
        print("atom rank", order, "denominator", k)
    ratios = {F(a, b) for a in range(-8, 9) if a for b in range(1, 9)}
    all_ratios = {F(a, b) for a in range(-16, 17) if a for b in range(1, 17)}
    assert len(ratios) == 86 and len(all_ratios) == 318
    assert F(86, CAPS[0]) + F(1, 78) < SMALL
    assert F(87, CAPS[0]) < F(15, 1000)
    assert F(comb(4, 2), 16 * 14**2) < EXCEPTION
    for j, rows in enumerate(maps("both")):
        a, b, c, d = rows
        assert sum(map(abs, a)) <= 2
        assert all(sum(map(abs, row)) <= 4 for row in rows)
        if j % 2 == 0:
            assert sum(map(abs, c)) <= 2
            for sign in (-1, 1):
                v = [x + sign * y for x, y in zip(b, d, strict=True)]
                assert all(x % 2 == 0 for x in v) and sum(map(abs, v)) <= 4
    for side in (0, 1):
        source = maps(("even", "odd")[side])
        selected = []
        for j, (a, b, c, d) in enumerate(source):
            if (j + side) % 2:
                assert not any(a + c)
                selected.append((b, tuple(x + y for x, y in zip(b, d, strict=True))))
            else:
                assert not any(b + d)
                selected.append((a, c))
        for left, right in combinations(selected, 2):
            assert rank(left + right, Q) == 4
        assert rank([source[j][0] for j in range(side, 8, 2)], Q) == 4
    print("even rotation bound, both sources and 56 two-orientation ranks")
    print("unrestricted ratios", len(all_ratios))
    print("parallel ratios, common, extra quartic in thousandths", len(ratios), 27, 2)


def report():
    geometry()
    previous = {}
    for line in (ONE / "spectrum_one.log").read_text().splitlines():
        d, k, n, *values = map(int, line.split())
        if k == CAPS[0]:
            previous[d] = (n, *values)
    for d in range(8):
        a = lower(d)
        for k in CAPS:
            one = ceiling(a, k, False)
            two = ceiling(a, k, True)
            both = ceiling(a, 2 * k // 3, True)
            terms = (one**2, one * two, both**2)
            row = (len(a), *(ceil(1000 * x) for x in terms))
            if k == CAPS[0]:
                assert row == previous[d]
            print("spectrum", d, k, *row, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    report()

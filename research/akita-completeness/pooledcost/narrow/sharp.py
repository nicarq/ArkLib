import json
import sys
from fractions import Fraction as F
from math import ceil
from collections import Counter
from sharp_base import here, tariff_path, quote, curves, SELECT, SLOPE, S, DEBIT, GAP
from conditional import price
from narrow import profiles
from spancount import moments
from transfer import exceptions

SIZE = 10**9
N = 129


def certificates(table, y, mu, key, build):
    if build:
        table[key] = price(list(map(F, y)), mu)
    c = table[key]
    assert len(c) == 13 and all(type(q) == int for q in c) and min(c[1:]) >= 0
    assert len(y) == N
    for j, v in enumerate(y):
        assert (
            sum(a * (64 - j) ** k * 64 ** (12 - k) for k, a in enumerate(c))
            >= v * SIZE * 64**12
        )
    return ceil(sum(a * b for a, b in zip(c, mu)) / SIZE), min(y)


def classes(table, build):
    guide, cells = quote.tariffs(tariff_path)
    assert SLOPE == 8
    floors = [
        [(x - 1) * m * 8 * quote.STEP for x in row]
        for m, row in zip(curves.COPIES, cells)
    ]
    gg = list(curves.low_profiles(1))
    assert all(lo + 1 == hi for lo, hi, q in gg)
    mark = curves.centered(4820, 14336, 425)
    midd = curves.middle()
    mus = moments(12)
    high = {(1, *k): v for k, v in profiles(8, 3).items()}
    high.update({(2, *k): v for k, v in profiles(4, 4).items()})
    result = {}
    for (size, w, t), hi in high.items():
        for k, present in [(0, True), (1, True), (1, False), (2, False)]:
            vals = [[] for i in range(4)]
            for lo, h, shape in gg if present else [(0, 1, None)]:
                atoms = curves.combine(
                    midd, hi, *([mark] * k), *([shape] if present else [])
                )
                assert max(z for n, z in atoms) <= 3 * 28672
                for i, m in enumerate(curves.COPIES):
                    vals[i].append(
                        quote.peak(guide[i // 2], floors[i], atoms, i, 2 - k - present)
                    )
            for i, y in enumerate(vals):
                for kind in ([0, 2] if size == 1 else [0, 1, 2]) if present else [-1]:
                    key = (size, w, t, i, k, kind)
                    result[key] = (
                        certificates(table, y, mus[kind], str(key), build)
                        if present
                        else (y[0], y[0])
                    )
    return result


def geometry():
    for full, sz in [(False, 1), (False, 2), (True, 2)]:
        for r in range(8 if sz == 1 else 4):
            wy = {(28 + 8 * r + j + d * 32) % 64 for d in range(sz) for j in range(8)}
            for i in range(64):
                marks = wy | {(33 * i + 3 * u) % 64 for u in range(11)}
                for f in [153] if full else [152, 153]:
                    slots = {(3 * x) % 64 for x in range(f, f + 32)}
                    hist = Counter()
                    for j in range(512):
                        band = 0 if j < 80 else 1 if j < 240 else 2 if j < 272 else 3
                        p = 171 * (j - 2) % 512
                        w = (p + 64) // 128 % 4 == r % 4
                        t = p // 32 % (8 if sz == 1 else 4) == r
                        x = 171 * j % 512 // 16
                        pair = {x, x + 32}
                        n = len(marks & pair)
                        kind = (
                            -1
                            if marks & pair & slots
                            else 1
                            if full
                            else 2
                            if x == 8
                            else 0
                        )
                        assert len(slots & pair) == 1
                        hist[(sz, w, t, band, n, kind)] += 1
                    yield (full, sz, r, i, f), hist


def audit(table, build):
    assert __debug__
    rates = classes(table, build)
    maxima = {}
    floor = -7813954196
    for loc, entries in geometry():
        value = sum(rates[key][0] * n for key, n in entries.items())
        minima = sum(rates[key][1] * n for key, n in entries.items())
        maxima[loc[:2]] = max(maxima.get(loc[:2], (-(10**18),)), (value, *loc[2:]))
        floor = min(floor, minima)
    for key, value in maxima.items():
        print(key, value)
    top = max(153524357395, max(a[0] for a in maxima.values()))
    eta = exceptions()
    assert eta == F(123016351, 10**12)
    budget = ceil(SELECT * (top - floor) + (S - floor) * eta)
    charge = F(1000, 199) / GAP * (S - DEBIT * (S - floor - budget) / 8)
    print("price ceiling, floor, error", top, floor, budget)
    print("unrestricted charge ppb", ceil(charge * SIZE))
    print(
        "conditional charge ppb",
        ceil(
            F(200, 199)
            / GAP
            * ((S - DEBIT * (S - floor) / 8) * F(1052, 1000) + 5 * DEBIT * budget / 8)
            * SIZE
        ),
    )
    return rates


if __name__ == "__main__":
    build = "--build" in sys.argv
    name = here / "certificate.json"
    table = {} if build else json.loads(name.read_text())
    checked = audit(table, build)
    if build:
        name.write_text(json.dumps(table, indent=1))
        (here / "rates.json").write_text(json.dumps(list(checked.items())))
    else:
        assert json.loads((here / "rates.json").read_text()) == [
            [list(a), list(b)] for a, b in checked.items()
        ]

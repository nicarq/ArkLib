import subprocess
import sys
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate
from math import factorial, log2
from pathlib import Path

from drawrange import PAIRS, choices, counts, transitions
from open8 import GROUP
from ordinary174 import FIXED, HALF, MAX_PLANE, RESP
from rawface import CAPS, ROWS, eta, q
from replayspectral import run
from sorttile import tile
from spectralbill import ONE, TABLE, UNIT, C, log_upper, m, mode, power, product, scale

assert __debug__
params = [
    (16, 27, 1600, 85, 5),
    (20, 19, 1136, 102, 7),
    (24, 8, 981, 108, 9),
    (48, 4, 334, 112, 10),
]


def region(z):
    return 0 if 4 <= z < 8 else 1 if z < 10 else 2 if z < 30 else 3


grouped = {
    (30 + 10 * r + b) % 64: (r - 16 + b // 4) % 7
    for r in range(16, 23)
    for b in range(10)
}


def group(i):
    r, b = divmod(i, 10)
    if r in RESP:
        return 13 + RESP.index(r)
    if 23 <= r <= 28:
        assert b >= 4
        return 7 + r - 23
    assert r in (12, 13, *range(16, 23))
    return grouped[(30 + i) % 64]


def tilts():
    lists = [[] for _ in range(21)]
    for i in range(300):
        if i in FIXED or i // 10 in RESP:
            lists[group(i)].append(params[region((30 + i) % 64)][0])
    assert list(map(len, lists)) == [10, 10, 10, 18, 20, 12, 10] + [6] * 6 + [10] * 8
    return tuple(map(min, lists))


fee = 154 * sum(Q(1, t) for t in tilts())


@cache
def setup(zone):
    t, p, u, a, d = params[zone]
    pen = []
    for i, h in enumerate(m):
        x = Q(50 * i - 4816, 10000)
        z = (p * x + u * max(x, 0) ** 2) / 100
        if i > mode:
            z = max(z, Q(round((512 - log2(h) - a / 10) * 10**7), t * 10**7))
        pen.append(round(z * UNIT))
    assert pen == sorted(pen)
    Z = sum(h * power(Q(t * v, UNIT)) for h, v in zip(m, pen, strict=True))
    Z += ONE * (2 + (1 << (513 - d)))
    h = max(0, log_upper(Z, ONE << 512))
    assert h < scale
    off = -(-h * UNIT // (t * scale))
    pen = [p - off for p in pen]
    good = [[0]]
    bad = [[0]]
    for j in range(4):
        good.append(product(good[-1], pen))
        level = (45 - d if j else 34 - d) * UNIT // t - off
        bad.append(product(bad[-1], [max(v, level) for v in pen]))

    @cache
    def cost(n, y):
        if n == 0:
            return TABLE[min(y, len(TABLE) - 1)]
        return max(
            cost(n - 1, y),
            max(C[min(y + i, len(C) - 1)] - v for i, v in enumerate(good[n])),
            max(TABLE[min(y + i, len(TABLE) - 1)] - v for i, v in enumerate(bad[n])),
        )

    return h, cost


def amount(e, g, z, mask, openings):
    n = sum(i in FIXED or 0 <= a < 8 for i, a in zip(g, mask, strict=True))
    assert 1 <= n <= 4
    hidden = sum(a >= 8 for a in mask)
    retained = [i for i, a in zip(g, mask, strict=True) if a < 0 and i not in FIXED]
    caps = ([openings[z]] if z in openings else []) + [HALF] * hidden
    base = [
        sum(e[j:3072:512])
        + 224 * (80 <= j < 272)
        + MAX_PLANE * (j < 240 and z not in openings)
        + sum(e[3312 + 8 * i + j % 8] for i in retained)
        for j in range(8 * z, 8 * z + 8)
    ]
    return tile(setup(region(z))[1], n, base, caps)


def extrema(e, openings, pairs=PAIRS, price=amount):
    need = counts(pairs)
    dp = {(0,) * len(need): (0, 0)}
    for k, (g, options, changes) in enumerate(transitions(pairs)):
        z = (k + 30) % 64
        prices = [price(e, g, z, m, openings) for m in options]
        new = {}
        for a, b, j in changes:
            x, y = dp[a]
            lo = x + prices[j]
            hi = y + prices[j]
            if b in new:
                u, v = new[b]
                lo, hi = min(lo, u), max(hi, v)
            new[b] = (lo, hi)
        dp = new
    return tuple((fee + Q(x, UNIT)) / 512 for x in dp[need])


def selected(e, openings, triples, fourth, late, pairs=PAIRS, price=amount):
    need = counts(pairs)
    assert len(triples) == 24 and len(fourth) == len(pairs) and len(late) == 19
    assert triples.isdisjoint(fourth)
    total = 0
    state = (0,) * len(need)
    for k, (g, options, changes) in enumerate(transitions(pairs)):
        mask = tuple(
            choices(i, pairs)[1]
            if i in triples or i in late
            else choices(i, pairs)[2]
            if i in fourth
            else -1
            for i in g
        )
        index = options.index(mask)
        after = [b for a, b, j in changes if a == state and j == index]
        assert len(after) == 1
        state = after[0]
        total += price(e, g, (k + 30) % 64, mask, openings)
    assert state == need
    return (fee + Q(total, UNIT)) / 512


def verify():
    assert tilts() == (
        20,
        16,
        16,
        24,
        24,
        48,
        48,
        20,
        24,
        24,
        48,
        48,
        48,
        48,
        48,
        48,
        16,
        16,
        24,
        16,
        24,
    )
    assert [setup(z)[0] for z in range(4)] == [77298952, 48718064, 42816815, 26007703]
    assert fee / 512 < Q(2494, 10000)
    covered = (
        Q(59, 2**149)
        + Q(2, 2**319)
        + Q(3003, 1000) * (Q(1200, 2**160) + Q(1, 2**151) + Q(1, 2**154))
        + Q(1, 2**148)
    )
    assert covered < Q(1, 2**143)
    fourth = Q(48, 2**150) + 2 * 5 * 12 * 255 * eta**64 * Q(1, 2**166)
    openings = 120 * (Q(65**2, q**8) + Q(2 * 255 * factorial(8), 2**178) * eta**32)
    extra = Q(1, 2**150) + fourth + openings
    assert extra * 2**136 < Q(4, 1000)
    assert Q(967, 1000) + Q(4, 1000) + Q(1, 80) + Q(1, 128) < Q(992, 1000)
    print(
        "tilts",
        tilts(),
        "fee",
        float(fee / 512),
        "covered",
        float(covered * 2**143),
        "extra",
        float(extra * 2**136),
    )
    a = {10 * r + b for r in RESP for b in range(3)}
    b = {10 * r + 3 for r in (0, 1, 3, 4, 10)}
    c = {10 * r + i for r in range(23, 29) for i in range(3 + int(r == 23))}
    e = [(k * 331 + 112) % 4400 + 2197 if k < 5712 else 224 for k in range(5904)]
    caps = {r: CAPS for r in ROWS}
    lo, hi = extrema(e, caps)
    v = selected(e, caps, a, b, c)
    assert lo <= v <= hi
    for i in FIXED | a | b | c:
        e[3312 + 8 * i : 3320 + 8 * i] = [0] * 8
    e[3072:3312] = [0] * 240
    assert v == selected(e, caps, a, b, c)


def replay(exe, folders):
    paths = sorted(
        p.resolve()
        for folder in folders
        for p in folder.glob("*/L2_n0_input.i8")
        if (p.parent / "L3_n0_input.i8").is_file()
    )
    assert paths
    data = subprocess.check_output([exe, *paths], text=True).splitlines()
    out = []
    for path, line in zip(paths, data, strict=True):
        s, p = line.split(" ", 1)
        assert p == str(path) and len(s) == 30 and set(s) <= set("012")
        e = run(path.parent)
        op = {r: CAPS for r in ROWS}
        op.update(
            {i: GROUP if f == "1" else [0] * 8 for i, f in enumerate(s) if f in "12"}
        )
        for r, t in op.items():
            energies = sorted(e[3072 + 8 * r : 3080 + 8 * r], reverse=True)
            assert all(x <= y for x, y in zip(accumulate(energies), t, strict=True))
        out.append(extrema(e, op))
    for col in zip(*out, strict=True):
        print("max", float(max(col)), sum(v <= Q(39, 40) for v in col), len(col))


if __name__ == "__main__":
    verify()
    if len(sys.argv) > 1:
        replay(Path(sys.argv[1]).resolve(), map(Path, sys.argv[2:]))
